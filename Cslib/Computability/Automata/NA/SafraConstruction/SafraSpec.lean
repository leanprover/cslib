/-
Copyright (c) 2026 Ching-Tsun Chou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ching-Tsun Chou
-/

module

public import Cslib.Computability.Automata.DA.Basic
public import Cslib.Computability.Automata.NA.Basic
public import Cslib.Computability.Automata.NA.SafraConstruction.LowerBoundedTree
public import Cslib.Foundations.Semantics.LTS.SetImage

/-! # Specification of the Safra construction

The Safra construction converts a *nondeterministic* Büchi automaton `na` into a *deterministic*
Rabin automaton `mda` (where "m" means "macro") accepting the same ω-language.  In order to have
a modular correctness proof for the Safra construction, this file defines a relation
`SafraSpec na mda` with the following properties:
(1) for any `na`, the Safra construction produces an `mda` satisfying `SafraSepc na mda`
(see the file `Implementation.lean`);
(2) any `na` and `mda` satisfying `SafraSepc na mda` accept the same ω-language
(see the files `Completeness.lean` and `Soundness.lean`).

In addition to `SafraSpec`, this file defines the state type, `MacroState`, of the
deterministic Rabin automaton and a well-formedness condition on `MacroState`, and proves
some consequences of the well-formedness condition.  A key difference between our version
of the macro-states and those in [Safra1988] and [Schewe2009] is that instead of assigning
states (of the Büchi automaton) to the nodes of the Safra tree, we assign paths in the
Safra tree to states and then construct the Safra tree out of those paths.  These two
representations of the Safra tree are equivalent, though we believe that our representation
is easier to work with in a formal treatment.
-/

@[expose] public section

namespace Cslib.SafraConstruction

variable {State Symbol : Type*}

open Descriptive List Set Automata

/-- The state type of the deterministic Rabin automaton produced by the Safra construction
on a nondeterministic Büchi automaton with the state type `State`. -/
structure MacroState (State : Type*) where
  /-- The set of possible states as in the subset construction. -/
  states : Set State
  /-- Each possible state is assigned a path in the Safra tree. -/
  host : states → List ℕ
  /-- The set of accepting paths in the Safra tree. -/
  accept : Set (List ℕ)
  /-- The maximum lower subtree of the Safra tree. -/
  stableTree : tree ℕ

namespace MacroState

/-- The Safra tree is the tree formed by the `host`s of `ms.states`. -/
def safraTree (ms : MacroState State) : tree ℕ :=
  Tree.ofPaths (range ms.host)

/-- The well-formedness condition on macro-states. -/
structure WellFormed (ms : MacroState State) : Prop where
  /-- The Safra tree is a lower tree. -/
  safraTree_isLower : Tree.IsLower ms.safraTree
  /-- Every path in the Safra tree is the host of at least one state in `ms.states`. -/
  host_surjOn_safraTree : SurjOn ms.host univ ms.safraTree.val
  /-- The accepting paths are leaves in the Safra tree. -/
  accept_leaves : ms.accept ⊆ Tree.leaves ms.safraTree
  /-- The stable tree is a subtree of the Safra tree. -/
  stableTree_le_safraTree : ms.stableTree ≤ ms.safraTree

/-- The host of every state in `ms.states` is a path in the Safra tree. -/
theorem host_mem_safraTree (ms : MacroState State) (s : ms.states) : ms.host s ∈ ms.safraTree :=
  ⟨ms.host s, ⟨s, rfl⟩, prefix_refl _⟩

/-- If the host of a state in `ms.states` is an extension of a leaf of the Safra tree,
then that host is that leaf. -/
theorem leaf_prefix_eq_self (ms : MacroState State) {x : List ℕ} {s : State}
    (hs : s ∈ ms.states) (hl : x ∈ Tree.leaves ms.safraTree) (hp : x <+: ms.host ⟨s, hs⟩) :
    ms.host ⟨s, hs⟩ = x :=
  Tree.leaf_prefix_eq_self _ (ms.host_mem_safraTree ⟨s, hs⟩) hl hp

/-- If the state type (of the Büchi automaton) is finite, then the Safra tree is finite
in any well-formed macro-state. -/
theorem safraTree_finite [Finite State] (ms : MacroState State) (hwf : ms.WellFormed) :
    Tree.Finite ms.safraTree :=
  finite_univ.of_surjOn ms.host hwf.host_surjOn_safraTree

/-- In fact, the size of the Safra tree is bounded by the size of the state type
in any well-formed macro-state. -/
theorem safraTree_size_bound [Finite State] (ms : MacroState State) (hwf : ms.WellFormed) :
    ms.safraTree.val.ncard ≤ Nat.card State :=
  calc ms.safraTree.val.ncard
    _ ≤ (ms.host '' univ).ncard :=
      ncard_le_ncard hwf.host_surjOn_safraTree (toFinite _)
    _ ≤ (univ : Set ms.states).ncard := ncard_image_le (toFinite _)
    _ = Nat.card ms.states := ncard_univ _
    _ ≤ Nat.card State := Nat.card_mono (toFinite _) (subset_univ _) |>.trans_eq Nat.card_univ

/-- The Safra tree is a lower bounded tree in any well-formed macro-state. -/
theorem safraTree_isLowerBounded [Finite State] (ms : MacroState State) (hwf : ms.WellFormed) :
    Tree.IsLowerBounded ms.safraTree (Nat.card State + 1) :=
  ⟨hwf.safraTree_isLower, ms.safraTree_finite hwf, Nat.lt_succ_of_le (ms.safraTree_size_bound hwf)⟩

/-- If the state type (of the Büchi automaton) is finite, then there is a bound on the lengths
of paths in the Safra tree and a bound on the nodes in the paths. -/
theorem mem_boundedLists [Finite State] (ms : MacroState State) (hwf : ms.WellFormed)
    {x : List ℕ} (hx : x ∈ ms.safraTree) :
    x ∈ boundedLists (Nat.card State + 1) (Nat.card State + 1) :=
  (ms.safraTree_isLowerBounded hwf).mem_boundedLists hx

/-- If the state type (of the Büchi automaton) is finite, then there are only finitely many
well-formed macro states. -/
theorem wellFormed_macroState_finite [Finite State] :
    { ms : MacroState State | ms.WellFormed}.Finite := by
  classical
  let B := boundedLists (Nat.card State + 1) (Nat.card State + 1)
  have hB : B.Finite := boundedLists_finite _ _
  let f : MacroState State →
      Set State × (State → Option (List ℕ)) × Set (List ℕ) × tree ℕ :=
    fun ms => (ms.states, fun s => if h : s ∈ ms.states then some (ms.host ⟨s, h⟩) else none,
      ms.accept, ms.stableTree)
  refine Set.Finite.of_finite_image (f := f) ?_ ?_
  · refine (finite_univ.prod ((Set.Finite.pi (t := fun _ => insert none (some '' B))
      fun _ => (hB.image _).insert none).prod
      (hB.finite_subsets.prod (Tree.finite_setOf_coe_subset hB)))).subset ?_
    rintro _ ⟨ms, hwf, rfl⟩
    have hsub := (ms.safraTree_isLowerBounded hwf).subset_boundedLists
    refine ⟨trivial, fun s _ ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · simp only [f]
      split_ifs with h
      · exact Or.inr ⟨_, hsub (ms.host_mem_safraTree ⟨s, h⟩), rfl⟩
      · exact Or.inl rfl
    · exact hsub (Tree.leaves_subset _ (hwf.accept_leaves hx))
    · exact hsub (hwf.stableTree_le_safraTree hx)
  · rintro ⟨st1, h1, a1, t1⟩ - ⟨st2, h2, a2, t2⟩ - heq
    simp only [f, Prod.mk.injEq] at heq
    obtain ⟨rfl, hh, rfl, rfl⟩ := heq
    obtain rfl : h1 = h2 := funext fun ⟨s, hs⟩ ↦ by
      simpa [hs] using congrFun hh s
    rfl

end MacroState

/-- Given an `mda` step from `ms` to `ms'` and a forward `na` step from `s ∈ ms.states` to
`s' ∈ ms'.states`, this predicate expresses how the hosts of `s` and `s'` are related to
each other and the accepting states. -/
def ForwardStep (na : NA.Buchi State Symbol) (mda : DA.Rabin (MacroState State) Symbol)
    (ms : MacroState State) (a : Symbol) : Prop :=
  let ms' := mda.tr ms a
  ∀ {s s'} (h : s ∈ ms.states) (h' : s' ∈ ms'.states), na.Tr s a s' →
    let (x, x') := (ms.host ⟨s, h⟩, ms'.host ⟨s', h'⟩)
    ((DeepLeft x' x ∧ (s' ∈ na.accept → x' ≠ x)) ∨ (x' <+: x ∧ x' ∈ ms'.accept)) ∧
    (∀ y, y <+: x → y <+: x' → y ∈ ms'.stableTree)

/-- Given an `mda` step from a well-formed `ms` to `ms'` and a state `s' ∈ ms'.states`,
the predicate expresses the condition under which there exists a backward `na` step to
`s ∈ ms.states` and how the hosts of `s` and `s'` are lated to each other and the accepting
states. -/
def BackwardStep (na : NA.Buchi State Symbol) (mda : DA.Rabin (MacroState State) Symbol)
    (ms : MacroState State) (a : Symbol) : Prop :=
  let ms' := mda.tr ms a
  ms.WellFormed → ∀ {s'} (h' : s' ∈ ms'.states),
  ∀ x, x ∈ ms.safraTree → x ∈ ms'.stableTree → x <+: ms'.host ⟨s', h'⟩ →
    ∃ s, ∃ h : s ∈ ms.states, na.Tr s a s' ∧ x <+: ms.host ⟨s, h⟩ ∧
      (x = ms.host ⟨s, h⟩ → ¬ s' ∈ na.accept → x = ms'.host ⟨s', h'⟩ ∧ ¬ x ∈ ms'.accept)

/-- For a nondeterministic Büchi automaton `na` and a deterministic Rabin automaton `mda`,
`SafraSpec` is a necessary condition if `mda` is obtained from `na` via the Safra construction,
and a sufficient condition for `na` and `mda` to accept the same ω-language. -/
structure SafraSpec (na : NA.Buchi State Symbol) (mda : DA.Rabin (MacroState State) Symbol) :
    Prop where
  /-- `mda` starts from the set of starting states of `na`. -/
  start_states : mda.start.states = na.start
  /-- The start state of `mda` is well-formed. -/
  start_wellFormed : mda.start.WellFormed
  /-- Each step of `mda` tracks the set of `na` states as in the subset construction. -/
  tr_states : ∀ ms a, (mda.tr ms a).states = na.setImage ms.states a
  /-- Each step of `mda` preserves well-formedness. -/
  tr_wellFormed : ∀ ms a, (mda.tr ms a).WellFormed
  /-- Consistency condition between a step of `mda` and a forward step of `na`. -/
  tr_forward : ∀ ms a, ForwardStep na mda ms a
  /-- Consistency condition between a step of `mda` and a backward step of `na`. -/
  tr_backward : ∀ ms a, BackwardStep na mda ms a
  /-- An infinite execution of `mda` is accepting iff there is a path that is almost always
  in the stable tree and is accepting infinitely often. -/
  pairs : mda.pairs = range fun x : List ℕ => ({ms | x ∈ ms.accept}, {ms | x ∉ ms.stableTree})

namespace SafraSpec

variable {na : NA.Buchi State Symbol} {mda : DA.Rabin (MacroState State) Symbol}

/-- Finite execution of `mda` tracks the set of `na` states as in the subset construction. -/
theorem macro_mtr_states (hs : SafraSpec na mda) (ms : MacroState State) (as : List Symbol) :
    (mda.mtr ms as).states = foldl na.setImage ms.states as := by
  induction as generalizing ms with
  | nil => rfl
  | cons a as ih =>
    rw [foldl_cons, ← hs.tr_states]
    exact ih (ms := mda.tr ms a)

/-- Finite execution of `mda` preserves well-formedness. -/
theorem macro_mtr_wellFormed (hs : SafraSpec na mda) (ms : MacroState State) (as : List Symbol)
    (h : ms.WellFormed) : (mda.mtr ms as).WellFormed := by
  induction as generalizing ms with
  | nil => exact h
  | cons a as ih => exact ih (mda.tr ms a) (hs.tr_wellFormed ms a)

end SafraSpec

end Cslib.SafraConstruction
