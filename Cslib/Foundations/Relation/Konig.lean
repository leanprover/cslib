/-
Copyright (c) 2026 Franck Cassez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Franck Cassez
-/

module

public import Cslib.Init
public import Mathlib.Logic.Relation

import Mathlib.Data.Set.Finite.Lattice

/-!
# König's lemma for relations

For a relation `r`, an immediate successor of `s` is a point `t` satisfying
`r s t`. Reachability in zero or more steps is expressed by `ReflTransGen r`.

A `path` is a sequence of points `p : ℕ → α` such that each point is related to
the next one by `r`, i.e., `r (p n) (p (n + 1))` for all `n`.

König's lemma for finitely branching relations proves the following: if infinitely many
points are reachable from a given point, then there exists an infinite path
starting from that point. The path may revisit points.

## Proof outline

Every point reachable from `s` is either `s` itself or is reachable from some
immediate successor of `s`. If each immediate successor could reach only
finitely many points, the set of points reachable from `s` would be finite.
Thus some immediate successor `s'` of `s` also has infinitely many reachable points.
We choose `s'` as the next point and repeat this process to construct an
infinite path.

- `Relation.exists_successor_infinite_reachable` is the private lemma for this step.
  If infinitely many points are reachable from `s` and `s` has finitely many
  immediate successors, then some immediate successor of `s` also has
  infinitely many reachable points.

## Main statements

König's lemma for finitely branching relations:

- `Relation.exists_infinite_path_of_infinite_reachable` : if infinitely
  many points are reachable from `s` and each point has finitely many immediate
  successors, then there exists an infinite path starting at `s`.
-/

public section

namespace Relation

variable {α : Type*} (r : α → α → Prop)

/-- If infinitely many points are reachable from `s` and `s` has finitely many immediate
successors, then there is an immediate successor of `s` from which infinitely many points
are also reachable. -/
private theorem exists_successor_infinite_reachable (s : α)
    (hfinite : {t | r s t}.Finite) (hinfinite : {t | ReflTransGen r s t}.Infinite) :
    ∃ t, r s t ∧ {v | ReflTransGen r t v}.Infinite := by
  classical
  -- assume each immediate successor can reach only finitely many points
  by_contra! h
  -- there are finitely many immediate successors and each has finitely many reachable points
  -- the set of points reachable from the immediate successors of `s` is finite
  have hReachImmSuccFinite : (⋃ t ∈ {t | r s t}, {v | ReflTransGen r t v}).Finite :=
    hfinite.biUnion h
  -- The set of points reachable from `s` is the union of `{s}` and the points
  -- reachable from its immediate successors.
  have hreach : {v | ReflTransGen r s v} =
      {s} ∪ ⋃ t ∈ {t | r s t}, {v | ReflTransGen r t v} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion,
      exists_prop]
    rw [ReflTransGen.cases_head_iff, eq_comm (a := s)]
  -- Therefore, the set of points reachable from `s` is finite
  have hFinite : {v | ReflTransGen r s v}.Finite := by
    rw [hreach]
    exact (Set.finite_singleton s).union hReachImmSuccFinite
  -- This contradicts the assumption that infinitely many points are reachable from `s`.
  exact hinfinite hFinite

/-- König's lemma for finitely branching relations. If infinitely many points are reachable
from `s`, there is an infinite path of related steps starting at `s`.
The path may revisit points.

Proof: At each step, choose an immediate successor from which infinitely many points
are reachable. Such a successor exists by `exists_successor_infinite_reachable`. -/
theorem exists_infinite_path_of_infinite_reachable
    (hfinite : ∀ s, {t | r s t}.Finite) (s : α)
    (hinfinite : {t | ReflTransGen r s t}.Infinite) :
    ∃ path : ℕ → α, path 0 = s ∧ ∀ n, r (path n) (path (n + 1)) := by
  classical
  -- the set of points from which infinitely many points are reachable
  let InfiniteReach := {v : α // {t | ReflTransGen r v t}.Infinite}
  -- every point in `InfiniteReach` has an immediate successor in `InfiniteReach`
  have hExistsNextInf (v : InfiniteReach) : ∃ w : InfiniteReach, r v.val w.val := by
    obtain ⟨w, hImmSucc, hw⟩ :=
      exists_successor_infinite_reachable r v.val (hfinite v.val) v.property
    exact ⟨⟨w, hw⟩, hImmSucc⟩
  -- we can choose a successor in `InfiniteReach` for every point in `InfiniteReach`
  choose next hImmSucc using hExistsNextInf
  -- define a path in `InfiniteReach` starting from `s` and following the chosen successors
  let pathInInfiniteReach : ℕ → InfiniteReach := Nat.rec ⟨s, hinfinite⟩ (fun _ v => next v)
  -- project each point of the path to its underlying point in `α`
  let path : ℕ → α := fun n => (pathInInfiniteReach n).val
  -- the path obtained is an infinite path starting at `s` with each step related by `r`
  use path
  exact ⟨rfl, fun n => hImmSucc (pathInInfiniteReach n)⟩

end Relation
