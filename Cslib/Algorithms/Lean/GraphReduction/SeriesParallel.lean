/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ashish Bora
-/

module

public import Cslib.Init
public import Cslib.Algorithms.Lean.GraphReduction.YDelta
public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Algebra.Group.Nat.Defs

/-!
# Verified Executable Series-Parallel Reducer using `TimeM`

Implements an executable greedy series-parallel reducer on decidable finite active graphs
(`DecActiveGraph V`) using CSLib's `TimeM ℕ` time-complexity monad.

## Cost Model

- Each atomic reduction step (`isolated`, `deadEnd`, or `series`) charges `1` tick (`✓`).
- Terminating when no vertex of degree `≤ 2` remains charges `0` ticks.

## Main results

- `DecActiveGraph.spReduce_sound`: The output is reachable from the input via valid `YDeltaStep`
  moves.
- `DecActiveGraph.spReduce_time_le`: `(spReduce G).time ≤ G.verts.length` ($O(n)$ reduction steps).
- `DecActiveGraph.spReduce_irreducible`: Every remaining vertex in `⟪spReduce G⟫` has degree `≥ 3`.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.GraphReduction

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.TimeM
open Cslib.Algorithms.Lean.GraphReduction.ActiveGraph

/-- Decidable finite active graph representation for executable reduction algorithms. -/
structure DecActiveGraph (V : Type*) extends ActiveGraph V where
  /-- Decidable adjacency relation. -/
  decAdj : ∀ u v, Decidable (adj u v)

attribute [instance] DecActiveGraph.decAdj

namespace DecActiveGraph

variable {V : Type*}

/-- The duplicate-free list of active neighbors of `v` in `G`. -/
def neighbors (G : DecActiveGraph V) (v : V) : List V :=
  G.verts.filter (fun u => decide (G.adj v u))

/-- Membership in `G.neighbors v` is equivalent to adjacency to `v`. -/
theorem mem_neighbors_iff (G : DecActiveGraph V) (v u : V) :
    u ∈ G.neighbors v ↔ G.adj v u := by
  simp only [neighbors, List.mem_filter, decide_eq_true_eq]
  constructor
  · intro ⟨_, h⟩; exact h
  · intro h; exact ⟨(G.supported h).2, h⟩

/-- The neighbor list `G.neighbors v` has no duplicates. -/
theorem nodup_neighbors (G : DecActiveGraph V) (v : V) :
    (G.neighbors v).Nodup :=
  G.nodup.filter _

/-- `G.neighbors v` is the exact neighborhood of `v` in `G.toActiveGraph`. -/
theorem hasExactNeighbors_neighbors (G : DecActiveGraph V) (v : V) :
    G.toActiveGraph.HasExactNeighbors v (G.neighbors v) :=
  fun u => (G.mem_neighbors_iff v u).symm

variable [DecidableEq V]

/-- Decidable wrapper for `ActiveGraph.deleteVertex`. -/
def delVertex (G : DecActiveGraph V) (v : V) : DecActiveGraph V where
  toActiveGraph := G.toActiveGraph.deleteVertex v
  decAdj _ _ := by
    dsimp only [ActiveGraph.deleteVertex]
    infer_instance

/-- Decidable wrapper for `ActiveGraph.deleteVertexAndConnect`. -/
def delVertexConnect (G : DecActiveGraph V) (v : V) (S : List V)
    (hS : ∀ u ∈ S, u ∈ G.verts.erase v) : DecActiveGraph V where
  toActiveGraph := G.toActiveGraph.deleteVertexAndConnect v S hS
  decAdj _ _ := by
    dsimp only [ActiveGraph.deleteVertexAndConnect]
    infer_instance

/-- Attempt to reduce a specific vertex `v ∈ G.verts` if its degree is `≤ 2`. -/
def tryReduceVertex (G : DecActiveGraph V) (v : V) (hv : v ∈ G.verts) :
    Option { G' : DecActiveGraph V //
      YDeltaStep G.toActiveGraph G'.toActiveGraph ∧ G'.verts.length < G.verts.length } :=
  have hN : G.toActiveGraph.HasExactNeighbors v (G.neighbors v) := G.hasExactNeighbors_neighbors v
  have hNodup : (G.neighbors v).Nodup := G.nodup_neighbors v
  match hL : G.neighbors v with
  | [] =>
    some ⟨G.delVertex v,
      ⟨YDeltaStep.isolated G.toActiveGraph v hv (hL ▸ hN),
       by
         have hlen : (G.delVertex v).verts.length = G.verts.length - 1 := deleteVertex_length hv
         have hpos : 0 < G.verts.length := List.length_pos_of_mem hv
         omega⟩⟩
  | [a] =>
    some ⟨G.delVertex v,
      ⟨YDeltaStep.deadEnd G.toActiveGraph v a hv (hL ▸ hN),
       by
         have hlen : (G.delVertex v).verts.length = G.verts.length - 1 := deleteVertex_length hv
         have hpos : 0 < G.verts.length := List.length_pos_of_mem hv
         omega⟩⟩
  | [a, b] =>
    have hNodup2 : ([a, b] : List V).Nodup := hL ▸ hNodup
    have hab : a ≠ b := by
      simp only [List.nodup_cons, List.mem_singleton, List.nodup_nil, and_true] at hNodup2
      exact hNodup2.1
    have hN' : G.toActiveGraph.HasExactNeighbors v [a, b] := hL ▸ hN
    some ⟨G.delVertexConnect v [a, b] (hasExactNeighbors_subset_erase hN'),
      ⟨YDeltaStep.series G.toActiveGraph v a b hv hab hN',
       by
         have hlen :
             (G.delVertexConnect v [a, b] (hasExactNeighbors_subset_erase hN')).verts.length =
               G.verts.length - 1 :=
           deleteVertexAndConnect_length hv (hasExactNeighbors_subset_erase hN')
         have hpos : 0 < G.verts.length := List.length_pos_of_mem hv
         omega⟩⟩
  | _ :: _ :: _ :: _ => none

/-- `tryReduceVertex` returns `none` iff the vertex has degree `≥ 3`. -/
theorem tryReduceVertex_none_iff (G : DecActiveGraph V) (v : V) (hv : v ∈ G.verts) :
    G.tryReduceVertex v hv = none ↔ 3 ≤ (G.neighbors v).length := by
  unfold tryReduceVertex
  split <;> rename_i hL <;> simp [hL]

/-- Scan a candidate list `vs ⊆ G.verts` for the first reducible vertex of degree `≤ 2`. -/
def spStepAux (G : DecActiveGraph V) :
    (vs : List V) → (∀ v ∈ vs, v ∈ G.verts) →
    Option { G' : DecActiveGraph V //
      YDeltaStep G.toActiveGraph G'.toActiveGraph ∧ G'.verts.length < G.verts.length }
  | [], _ => none
  | v :: rest, hsub =>
    match G.tryReduceVertex v (hsub v (by simp)) with
    | some res => some res
    | none => G.spStepAux rest (fun u hu => hsub u (List.mem_cons_of_mem v hu))

/-- If `spStepAux` returns `none`, every vertex in `vs` has degree `≥ 3`. -/
theorem spStepAux_none_imp (G : DecActiveGraph V) (vs : List V) (hsub : ∀ v ∈ vs, v ∈ G.verts)
    (hnone : G.spStepAux vs hsub = none) :
    ∀ v ∈ vs, 3 ≤ (G.neighbors v).length := by
  induction vs with
  | nil => intro _ h; cases h
  | cons v rest ih =>
    unfold spStepAux at hnone
    cases htry : G.tryReduceVertex v (hsub v (by simp)) with
    | some _ =>
      rw [htry] at hnone
      cases hnone
    | none =>
      rw [htry] at hnone
      intro u hu
      cases List.mem_cons.mp hu with
      | inl heq =>
        subst heq
        exact (G.tryReduceVertex_none_iff u _).mp htry
      | inr hmem =>
        exact ih (fun w hw => hsub w (List.mem_cons_of_mem v hw)) hnone u hmem

/-- Executable single series-parallel reduction step on `G`. -/
def spStep (G : DecActiveGraph V) :
    Option { G' : DecActiveGraph V //
      YDeltaStep G.toActiveGraph G'.toActiveGraph ∧ G'.verts.length < G.verts.length } :=
  G.spStepAux G.verts (fun _ h => h)

/-- Executable timed greedy Series-Parallel reducer using CSLib's `TimeM ℕ` monad.
Charges `1` tick (`✓`) per reduction step. -/
def spReduce (G : DecActiveGraph V) : TimeM ℕ (DecActiveGraph V) :=
  match G.spStep with
  | none => pure G
  | some ⟨G', _, _hlt⟩ => do ✓ spReduce G'
termination_by G.verts.length

/-- Soundness: the graph returned by `spReduce` is reachable via valid `YDeltaStep` moves. -/
theorem spReduce_sound (G : DecActiveGraph V) :
    YDeltaReachable G.toActiveGraph ⟪spReduce G⟫.toActiveGraph := by
  unfold spReduce
  split
  · exact .refl
  · rename_i G' hstep _hlt _
    simp only [TimeM.ret_bind]
    exact .head hstep (spReduce_sound G')
termination_by G.verts.length

/-- Linear step complexity: `spReduce` executes at most `G.verts.length` reduction ticks. -/
theorem spReduce_time_le (G : DecActiveGraph V) :
    (spReduce G).time ≤ G.verts.length := by
  unfold spReduce
  split
  · simp
  · rename_i G' _ hlt _
    simp only [TimeM.time_bind, TimeM.time_tick]
    have ih := spReduce_time_le G'
    omega
termination_by G.verts.length

/-- Maximality: when `spReduce` terminates, every remaining vertex has degree `≥ 3`. -/
theorem spReduce_irreducible (G : DecActiveGraph V) :
    ∀ v ∈ ⟪spReduce G⟫.verts, 3 ≤ (⟪spReduce G⟫.neighbors v).length := by
  unfold spReduce
  split
  · rename_i hnone
    exact G.spStepAux_none_imp G.verts (fun _ h => h) hnone
  · rename_i G' _ _hlt _
    simp only [TimeM.ret_bind]
    exact spReduce_irreducible G'
termination_by G.verts.length

end DecActiveGraph
end Cslib.Algorithms.Lean.GraphReduction
