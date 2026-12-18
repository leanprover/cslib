/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ashish Bora
-/

module

public import Cslib.Init

/-!
# Y-Δ / Δ-Y Graph Reducibility Semantics

This file defines finite active simple graphs (`ActiveGraph V`), the five atomic electrical
reduction moves (`isolated`, `deadEnd`, `series`, `wyeDelta`, `deltaWye`), reachability
(`YDeltaReachable`), and Y-Δ-Y reducibility (`IsYDeltaReducible`).

## Main definitions

- `ActiveGraph`: A finite simple graph supported on a duplicate-free list of active vertices.
- `ActiveGraph.YDeltaStep`: One atomic electrical reduction step (dead-end, series, wye-delta,
  delta-wye, or isolated-vertex removal; parallel edges are absorbed automatically).
- `ActiveGraph.IsYDeltaReducible`: Reachability of the empty graph under `YDeltaStep`.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.GraphReduction

/-- Reflexive-transitive closure of a binary relation. -/
inductive ReflTransGen {α : Type*} (R : α → α → Prop) : α → α → Prop where
  /-- Reflexivity: every element reaches itself in zero steps. -/
  | refl {a : α} : ReflTransGen R a a
  /-- Step: prepend a single `R`-step to a path. -/
  | head {a b c : α} : R a b → ReflTransGen R b c → ReflTransGen R a c

namespace ReflTransGen

/-- A single `R`-step induces a 1-step path in `ReflTransGen R`. -/
theorem single {α : Type*} {R : α → α → Prop} {a b : α} (h : R a b) :
    ReflTransGen R a b :=
  .head h .refl

/-- Transitivity of `ReflTransGen`. -/
theorem trans {α : Type*} {R : α → α → Prop} {a b c : α}
    (h1 : ReflTransGen R a b) (h2 : ReflTransGen R b c) : ReflTransGen R a c := by
  induction h1 with
  | refl => exact h2
  | head hab _ ih => exact .head hab (ih h2)

end ReflTransGen

/-- A finite simple graph supported on a duplicate-free list of active vertices `verts`. -/
structure ActiveGraph (V : Type*) where
  /-- Active vertices currently in the graph. -/
  verts : List V
  /-- Active vertex list has no duplicates. -/
  nodup : verts.Nodup
  /-- Symmetric, irreflexive adjacency relation. -/
  adj : V → V → Prop
  /-- Adjacency is symmetric. -/
  symm : ∀ {u v}, adj u v → adj v u
  /-- Adjacency has no self-loops. -/
  loopless : ∀ u, ¬ adj u u
  /-- Edges only connect active vertices. -/
  supported : ∀ {u v}, adj u v → u ∈ verts ∧ v ∈ verts

namespace ActiveGraph

variable {V : Type*} [DecidableEq V]

/-- The empty active graph with zero vertices and no edges. -/
def empty : ActiveGraph V where
  verts := []
  nodup := List.nodup_nil
  adj _ _ := False
  symm h := h
  loopless _ h := h
  supported h := False.elim h

/-- Delete a vertex `v` from an active graph, dropping all incident edges. -/
def deleteVertex (G : ActiveGraph V) (v : V) : ActiveGraph V where
  verts := G.verts.erase v
  nodup := G.nodup.erase v
  adj x y := x ≠ v ∧ y ≠ v ∧ G.adj x y
  symm := fun ⟨hx, hy, h⟩ => ⟨hy, hx, G.symm h⟩
  loopless _ := fun ⟨_, _, h⟩ => G.loopless _ h
  supported := fun ⟨hx, hy, h⟩ =>
    let ⟨hxm, hym⟩ := G.supported h
    ⟨(List.mem_erase_of_ne hx).mpr hxm, (List.mem_erase_of_ne hy).mpr hym⟩

/-- Delete vertex `v` and add all pairwise edges among the neighbor list `S`. -/
def deleteVertexAndConnect (G : ActiveGraph V) (v : V) (S : List V)
    (hS : ∀ u ∈ S, u ∈ G.verts.erase v) : ActiveGraph V where
  verts := G.verts.erase v
  nodup := G.nodup.erase v
  adj x y := (x ≠ v ∧ y ≠ v ∧ G.adj x y) ∨ (x ≠ y ∧ x ∈ S ∧ y ∈ S)
  symm := fun h => by
    rcases h with ⟨hx, hy, hadj⟩ | ⟨hne, hx, hy⟩
    · exact Or.inl ⟨hy, hx, G.symm hadj⟩
    · exact Or.inr ⟨hne.symm, hy, hx⟩
  loopless x h := by
    rcases h with ⟨_, _, hadj⟩ | ⟨hne, _, _⟩
    · exact G.loopless x hadj
    · exact hne rfl
  supported h := by
    rcases h with ⟨hx, hy, hadj⟩ | ⟨_, hx, hy⟩
    · have ⟨hxm, hym⟩ := G.supported hadj
      exact ⟨(List.mem_erase_of_ne hx).mpr hxm, (List.mem_erase_of_ne hy).mpr hym⟩
    · exact ⟨hS _ hx, hS _ hy⟩

/-- Exact neighborhood predicate: `S` is the exact list of neighbors of `v` in `G`. -/
def HasExactNeighbors (G : ActiveGraph V) (v : V) (S : List V) : Prop :=
  ∀ u, G.adj v u ↔ u ∈ S

/-- Every neighbor of `v` lies in `G.verts.erase v`. -/
theorem hasExactNeighbors_subset_erase {G : ActiveGraph V} {v : V} {S : List V}
    (hN : G.HasExactNeighbors v S) : ∀ u ∈ S, u ∈ G.verts.erase v := by
  intro u hu
  have hadj : G.adj v u := (hN u).mpr hu
  have hne : u ≠ v := fun heq => G.loopless v (heq ▸ hadj)
  have hum : u ∈ G.verts := (G.supported hadj).2
  exact (List.mem_erase_of_ne hne).mpr hum

/-- One atomic Y-Δ / Δ-Y reduction step on `ActiveGraph V`. -/
inductive YDeltaStep : ActiveGraph V → ActiveGraph V → Prop where
  /-- Remove an isolated vertex (degree 0). -/
  | isolated (G : ActiveGraph V) (v : V) (hv : v ∈ G.verts)
      (hN : G.HasExactNeighbors v []) :
      YDeltaStep G (G.deleteVertex v)
  /-- Remove a dead-end vertex (degree 1). -/
  | deadEnd (G : ActiveGraph V) (v a : V) (hv : v ∈ G.verts)
      (hN : G.HasExactNeighbors v [a]) :
      YDeltaStep G (G.deleteVertex v)
  /-- Series reduction: remove degree-2 vertex `v` and connect its neighbors `a, b`. -/
  | series (G : ActiveGraph V) (v a b : V) (hv : v ∈ G.verts) (hab : a ≠ b)
      (hN : G.HasExactNeighbors v [a, b]) :
      YDeltaStep G (G.deleteVertexAndConnect v [a, b] (hasExactNeighbors_subset_erase hN))
  /-- Wye-Delta reduction: remove degree-3 vertex `v` and add the triangle on `[a, b, c]`. -/
  | wyeDelta (G : ActiveGraph V) (v a b c : V) (hv : v ∈ G.verts)
      (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
      (hN : G.HasExactNeighbors v [a, b, c]) :
      YDeltaStep G (G.deleteVertexAndConnect v [a, b, c] (hasExactNeighbors_subset_erase hN))
  /-- Delta-Wye transformation: replace triangle `[a, b, c]` with a fresh degree-3 vertex `v`. -/
  | deltaWye (G G' : ActiveGraph V) (v a b c : V)
      (hv : v ∉ G.verts) (ha : a ∈ G.verts) (hb : b ∈ G.verts) (hc : c ∈ G.verts)
      (hab : G.adj a b) (hbc : G.adj b c) (hca : G.adj c a)
      (hverts : G'.verts = v :: G.verts)
      (hadj : ∀ x y, G'.adj x y ↔
        ((x = v ∧ y ∈ [a, b, c]) ∨
         (y = v ∧ x ∈ [a, b, c]) ∨
         (G.adj x y ∧ ¬(x ∈ [a, b, c] ∧ y ∈ [a, b, c])))) :
      YDeltaStep G G'

/-- Reflexive-transitive closure of atomic Y-Δ / Δ-Y steps. -/
abbrev YDeltaReachable : ActiveGraph V → ActiveGraph V → Prop :=
  ReflTransGen YDeltaStep

/-- A finite active graph is Y-Δ-Y-reducible if it can be reduced to `empty`. -/
def IsYDeltaReducible (G : ActiveGraph V) : Prop :=
  YDeltaReachable G empty

/-- The empty graph is trivially Y-Δ-Y-reducible. -/
theorem empty_reducible : IsYDeltaReducible (empty : ActiveGraph V) :=
  .refl

/-- Deleting an active vertex decreases `verts.length` by `1`. -/
theorem deleteVertex_length {G : ActiveGraph V} {v : V} (hv : v ∈ G.verts) :
    (G.deleteVertex v).verts.length = G.verts.length - 1 :=
  List.length_erase_of_mem hv

/-- Deleting an active vertex and connecting neighbors decreases `verts.length` by `1`. -/
theorem deleteVertexAndConnect_length {G : ActiveGraph V} {v : V} {S : List V}
    (hv : v ∈ G.verts) (hS : ∀ u ∈ S, u ∈ G.verts.erase v) :
    (G.deleteVertexAndConnect v S hS).verts.length = G.verts.length - 1 :=
  List.length_erase_of_mem hv

/-- Complete graph on any duplicate-free vertex list `vs`. -/
def completeGraph (vs : List V) (hnd : vs.Nodup) : ActiveGraph V where
  verts := vs
  nodup := hnd
  adj x y := x ≠ y ∧ x ∈ vs ∧ y ∈ vs
  symm := fun ⟨hne, hx, hy⟩ => ⟨hne.symm, hy, hx⟩
  loopless _ := fun ⟨hne, _, _⟩ => hne rfl
  supported := fun ⟨_, hx, hy⟩ => ⟨hx, hy⟩

/-- Every single-vertex graph ($K_1$) is Y-Δ-Y-reducible in 1 step. -/
theorem single_reducible (a : V) :
    IsYDeltaReducible (completeGraph [a] (by simp)) := by
  let G1 := completeGraph [a] (by simp)
  have hN : G1.HasExactNeighbors a [] := by
    intro u
    simp only [G1, completeGraph, List.mem_singleton, List.not_mem_nil, iff_false, not_and]
    intro hne _ heq
    exact hne heq.symm
  have hstep : YDeltaStep G1 (G1.deleteVertex a) :=
    YDeltaStep.isolated G1 a (by simp [G1, completeGraph]) hN
  have heq : G1.deleteVertex a = empty := by
    cases h : G1.deleteVertex a
    have hverts : (G1.deleteVertex a).verts = [] := by simp [G1, deleteVertex, completeGraph]
    have hadj : (G1.deleteVertex a).adj = empty.adj := by
      funext x y
      apply propext
      simp only [G1, deleteVertex, completeGraph, empty, List.mem_singleton, iff_false, not_and]
      intro hxa _ _ hx _
      exact hxa hx
    rw [h] at hverts hadj
    cases hverts
    dsimp only [empty] at hadj ⊢
    cases hadj
    rfl
  rw [heq] at hstep
  exact .single hstep

end ActiveGraph
end Cslib.Algorithms.Lean.GraphReduction
