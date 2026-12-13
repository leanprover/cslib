/-
Copyright (c) 2026 Franck Cassez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Franck Cassez
-/

module

public import Cslib.Init
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Logic.Relation
import Mathlib.Data.Set.Finite.Lattice

/-!
# König's lemma for directed graphs

König's lemma for finite branching directed graphs proves the following: if infinitely
many vertices are reachable from a given vertex, then there exists an infinite path
starting from that vertex (the path may revisit vertices).

## Proof outline

Every vertex reachable from `s` is either `s` itself or is reachable from some out-neighbour
of `s`. If each out-neighbour could reach only finitely many vertices, this would make the
set of vertices reachable from `s` finite. Thus some out-neighbour `s'` also has infinitely many
reachable vertices. We construct the path choosing `s'` as the next vertex. We can repeat this
process from `s'` to construct an infinite path.

- `Digraph.exists_adj_infinite_reachable`: if infinitely many vertices are reachable from `s`,
and `s` has finite out-degree, then some out-neighbour (immediate successor) of `s` also has
infinitely many reachable vertices.

## Main statements

- `Digraph.konig`: if infinitely many vertices are reachable from `s`, and each vertex has finite
out-degree, then there exists an infinite path starting at `s`.
-/

public section

namespace Digraph

open Relation

variable {V : Type*} (G : Digraph V)

/-- If infinitely many vertices are reachable from `s` and `s` has finite out-degree, then there
is an out-neighbour of `s` from which infinitely many vertices are also reachable. -/
private theorem exists_adj_infinite_reachable (s : V)
    (hAdjfinite : {t | G.Adj s t}.Finite)
    (hinfinite : {t | ReflTransGen G.Adj s t}.Infinite) :
    ∃ t, G.Adj s t ∧ {v | ReflTransGen G.Adj t v}.Infinite := by
  classical
  -- assume each out-neighbour can reach only finitely many vertices
  by_contra! h
  -- there are finitely many out-neighbours, each with finitely many reachable vertices,
  -- so the union of the reachable sets of the out-neighbours is finite.
  have hReachSuccFinite : (⋃ t ∈ {t | G.Adj s t}, {v | ReflTransGen G.Adj t v}).Finite :=
    hAdjfinite.biUnion h
  -- every vertex reachable from `s` is either `s` itself or is reachable from an out-neighbour
  have hreach : {v | ReflTransGen G.Adj s v} =
      {s} ∪ ⋃ t ∈ {t | G.Adj s t}, {v | ReflTransGen G.Adj t v} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion,
      exists_prop]
    rw [ReflTransGen.cases_head_iff, eq_comm (a := s)]
  -- the set of reachable vertices from `s` is a union of `{s}` and the finite union
  -- of the reachable sets of its out-neighbours, all finite, so their union is finite too
  have hfinite : {t | ReflTransGen G.Adj s t}.Finite := by
    rw [hreach]
    exact (Set.finite_singleton s).union hReachSuccFinite
  -- this contradicts the assumption that infinitely many vertices are reachable from `s`
  exact hinfinite hfinite

/-- If every vertex has finitely many out-neighbours and infinitely many vertices are
reachable from `s`, there is an infinite path starting at `s`.

Proof: At each step, choose an out-neighbour from which infinitely many vertices
are still reachable, this neighbour exists by `exists_adj_infinite_reachable`. -/
theorem konig (hAdjFinite : ∀ s, {t | G.Adj s t}.Finite) (s : V)
    (hinfinite : {t | ReflTransGen G.Adj s t}.Infinite) :
    ∃ path : ℕ → V, path 0 = s ∧ ∀ n, G.Adj (path n) (path (n + 1)) := by
  classical
  -- the set of vertices from which infinitely many vertices are reachable
  let InfiniteReach := {v : V // {t | ReflTransGen G.Adj v t}.Infinite}
  -- every vertex in `InfiniteReach` has an outgoing edge to another vertex in `InfiniteReach`
  have hexistsToInf: ∀ v : InfiniteReach, ∃ w : InfiniteReach, G.Adj v.val w.val := by
    intro v
    -- obtain `w` an out-neighbour of `v` with infinitely many reachable vertices
    obtain ⟨w, hAdjvw, hInfinitew⟩ :=
      G.exists_adj_infinite_reachable v.val (hAdjFinite v.val) v.property
    exact ⟨⟨w, hInfinitew⟩, hAdjvw⟩
  -- we can choose an out-neighbour in `InfiniteReach` for each vertex in `InfiniteReach`
  choose next hadj using hexistsToInf
  -- define a path in `InfiniteReach` starting at `s` and following the `next` function
  let pathInInfiniteReach : ℕ → InfiniteReach := Nat.rec ⟨s, hinfinite⟩ (fun _ v => next v)
  -- project each vertex in `pathInInfiniteReach` to the underlying vertex in `V`
  let path : ℕ → V := fun n => (pathInInfiniteReach n).val
  -- path is infinite and starts at `s`, and each step is an edge of the graph `G`
  use path
  exact ⟨rfl, fun n => hadj (pathInInfiniteReach n)⟩

end Digraph
