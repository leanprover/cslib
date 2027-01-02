/-
Copyright (c) 2026 Coleman Maher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Coleman Maher
-/

module

public import Cslib.Computability.Automata.DA.Reachable
public import Cslib.Computability.Automata.DA.ToNA
public import Cslib.Computability.Automata.NA.Reverse
public import Cslib.Computability.Automata.NA.ToDA
public import Cslib.Computability.Languages.MyhillNerode
public import Mathlib.Data.Fintype.Card

import Cslib.Computability.Languages.RegularLanguage
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum

/-! # Minimization of Deterministic Finite Automata

This file develops the theory of deterministic finite automaton (DFA) minimization on top of
`DA.FinAcc` and `MyhillNerode`:

1. **Reachability and observability** (`DA.FinAcc.StateEquiv`, `DA.FinAcc.IsObservable`):
   Two states are equivalent if they accept the same suffixes. A finite DFA is minimal in the
   Myhill–Nerode sense (`DA.FinAcc.IsMinimalAutomaton`) if and only if it is both reachable and
   observable (`isMinimalAutomaton_iff_isReachable_and_isObservable`).

2. **Quotient minimization** (`DA.FinAcc.quotient`, `DA.FinAcc.minimize`):
   Restricting a DFA to its reachable states and quotienting by `StateEquiv` yields a language-
   equivalent minimal DFA (`minimize_isMinimalAutomaton`).

3. **Brzozowski's minimization algorithm** (`NA.FinAcc.brzozowski`, `DA.FinAcc.brzozowski`):
   Reversing, determinizing via the subset construction, and restricting to reachable states twice
   turns any finite NFA (or DFA) into a minimal DFA for the same language
   (`NA.FinAcc.brzozowski_isMinimalAutomaton`, `DA.FinAcc.brzozowski_isMinimalAutomaton`),
   following [Brzozowski1962].

4. **Moore's partition refinement theorem and decidable equivalence** (`DA.FinAcc.StateEquivUpTo`,
   `stateEquivUpTo_card_sub_two_eq`, `language_eq_iff_agree_le`, `decidableStateEquiv`,
   `decidableLanguageEq`):
   In any finite `n`-state DFA, `k`-equivalence stabilizes by step `n - 2`, so any two
   inequivalent states are distinguished by a word of length at most `n - 2` [Moore1956].
   Applying this to the disjoint union of two DFAs of sizes `n₁` and `n₂` shows they recognize the
   same language iff they agree on all words of length at most `n₁ + n₂ - 2`, and yields computable
   decidability of state equivalence and DFA language equivalence.

## References

* [J. A. Brzozowski, *Canonical regular expressions and minimal state graphs for definite
  events*][Brzozowski1962]
* [E. F. Moore, *Gedanken-experiments on sequential machines*][Moore1956]
* [J. E. Hopcroft, R. Motwani, J. D. Ullman,
  *Introduction to Automata Theory, Languages, and Computation*][Hopcroft2006]
-/

@[expose] public section

namespace Cslib.Automata

open Acceptor

/-! ## State equivalence and observability -/

namespace DA.FinAcc

variable {State State₁ State₂ Symbol : Type*}

/-- Two states of a DFA are equivalent if they accept the same suffix words. -/
def StateEquiv (da : DA.FinAcc State Symbol) (s₁ s₂ : State) : Prop :=
  ∀ xs : List Symbol, da.mtr s₁ xs ∈ da.accept ↔ da.mtr s₂ xs ∈ da.accept

/-- `StateEquiv` is an equivalence relation on states. -/
theorem stateEquiv_equivalence (da : DA.FinAcc State Symbol) :
    Equivalence da.StateEquiv where
  refl _ _ := Iff.rfl
  symm h xs := (h xs).symm
  trans h₁₂ h₂₃ xs := (h₁₂ xs).trans (h₂₃ xs)

/-- The setoid on `State` induced by `StateEquiv`. -/
@[implicit_reducible]
def stateEquivSetoid (da : DA.FinAcc State Symbol) : Setoid State where
  r := da.StateEquiv
  iseqv := da.stateEquiv_equivalence

/-- Equivalent states agree on acceptance. -/
theorem StateEquiv.accept_iff {da : DA.FinAcc State Symbol} {s₁ s₂ : State}
    (h : da.StateEquiv s₁ s₂) : s₁ ∈ da.accept ↔ s₂ ∈ da.accept :=
  h []

/-- `StateEquiv` is preserved by single transitions. -/
theorem StateEquiv.tr {da : DA.FinAcc State Symbol} {s₁ s₂ : State}
    (h : da.StateEquiv s₁ s₂) (a : Symbol) : da.StateEquiv (da.tr s₁ a) (da.tr s₂ a) :=
  fun xs => h (a :: xs)

/-- `StateEquiv` is preserved by multistep transitions. -/
theorem StateEquiv.mtr {da : DA.FinAcc State Symbol} {s₁ s₂ : State}
    (h : da.StateEquiv s₁ s₂) (ys : List Symbol) :
    da.StateEquiv (da.mtr s₁ ys) (da.mtr s₂ ys) := fun xs => by
  simpa only [FLTS.mtr_append_eq] using h (ys ++ xs)

/-- A DFA is observable (or reduced) if equivalent states are equal, i.e. any two distinct states
can be distinguished by some suffix word. -/
def IsObservable (da : DA.FinAcc State Symbol) : Prop :=
  ∀ ⦃s₁ s₂ : State⦄, da.StateEquiv s₁ s₂ → s₁ = s₂

/-- Observability is preserved when restricting to reachable states. -/
theorem IsObservable.toReachableDA {da : DA.FinAcc State Symbol} (h : da.IsObservable) :
    da.toReachableDA.IsObservable := by
  intro s₁ s₂ heq
  apply Subtype.ext
  apply h
  intro xs
  have hxs := heq xs
  change (da.toDA.toReachableDA.mtr s₁ xs : State) ∈ da.accept ↔
    (da.toDA.toReachableDA.mtr s₂ xs : State) ∈ da.accept at hxs
  rwa [DA.toReachableDA_mtr, DA.toReachableDA_mtr] at hxs

/-! ## Structural characterization of minimal DFAs -/

section MinimalChar

variable {α : Type}

/-- Two words are Nerode-equivalent for `language da` iff the states they reach in `da` are
`StateEquiv`. -/
theorem nerodeCongruence_iff_stateEquiv (da : DA.FinAcc State α) (x y : List α) :
    (language da).NerodeCongruence.r x y ↔
      da.StateEquiv (da.mtr da.start x) (da.mtr da.start y) :=
  _root_.Language.da_nerodeCongruence_iff da x y

/-- A reachable and observable DFA is in canonical bijection with the Nerode quotient of its
language. -/
noncomputable def equivNerodeQuotient (da : DA.FinAcc State α)
    (hreach : da.IsReachable) (hobs : da.IsObservable) :
    (language da).NerodeQuotient ≃ State := by
  refine Equiv.ofBijective
    (Quotient.lift (fun x => da.mtr da.start x) fun x y hxy =>
      hobs ((nerodeCongruence_iff_stateEquiv da x y).mp hxy))
    ⟨?_, ?_⟩
  · intro q₁ q₂ hq
    induction q₁ using Quotient.inductionOn with
    | h x =>
      induction q₂ using Quotient.inductionOn with
      | h y =>
        apply Quotient.sound
        change (language da).NerodeCongruence.r x y
        rw [nerodeCongruence_iff_stateEquiv]
        intro z
        simp only [Quotient.lift_mk] at hq
        rw [hq]
  · intro s
    obtain ⟨xs, hxs⟩ := hreach s
    exact ⟨⟦xs⟧, hxs⟩

private theorem isRegular_of_finite [Finite State] (da : DA.FinAcc State α) :
    (language da).IsRegular := by
  have : Fintype State := Fintype.ofFinite State
  let e : State ≃ Fin (Fintype.card State) := Fintype.equivFin State
  let da' : DA.FinAcc (Fin (Fintype.card State)) α :=
    { start := e da.start
      tr := fun q a => e (da.tr (e.symm q) a)
      accept := { q | e.symm q ∈ da.accept } }
  have hmtr : ∀ (s : State) (xs : List α), da'.mtr (e s) xs = e (da.mtr s xs) := by
    intro s xs
    induction xs generalizing s with
    | nil => rfl
    | cons a xs ih =>
      change da'.mtr (e (da.tr (e.symm (e s)) a)) xs = e (da.mtr (da.tr s a) xs)
      rw [e.symm_apply_apply]
      exact ih (da.tr s a)
  refine Cslib.Language.IsRegular.iff_dfa.mpr ⟨Fin (Fintype.card State), inferInstance, da', ?_⟩
  ext xs
  change e.symm (da'.mtr (e da.start) xs) ∈ da.accept ↔ da.mtr da.start xs ∈ da.accept
  rw [hmtr, e.symm_apply_apply]

/-- A finite DFA is minimal in the Myhill–Nerode sense if and only if it is both reachable and
observable. -/
theorem isMinimalAutomaton_iff_isReachable_and_isObservable [Finite State]
    (da : DA.FinAcc State α) :
    da.IsMinimalAutomaton (language da) ↔ da.IsReachable ∧ da.IsObservable := by
  constructor
  · intro hmin
    have hreg : (language da).IsRegular := isRegular_of_finite da
    obtain ⟨φ, hφ, _⟩ := unique_minimal (language da) hreg hmin
    have hreach : da.IsReachable := by
      intro s
      obtain ⟨xs, hxs⟩ := Quotient.exists_rep (φ s)
      refine ⟨xs, φ.injective ?_⟩
      rw [hφ xs, hxs]
    refine ⟨hreach, ?_⟩
    intro s₁ s₂ hEq
    obtain ⟨x₁, rfl⟩ := hreach s₁
    obtain ⟨x₂, rfl⟩ := hreach s₂
    apply φ.injective
    rw [hφ x₁, hφ x₂]
    exact Quotient.sound ((nerodeCongruence_iff_stateEquiv da x₁ x₂).mpr hEq)
  · rintro ⟨hreach, hobs⟩
    exact ⟨rfl, (Nat.card_congr (da.equivNerodeQuotient hreach hobs)).symm⟩

end MinimalChar

/-! ## Quotient minimization -/

/-- The quotient of a DFA by `StateEquiv`. -/
def quotient (da : DA.FinAcc State Symbol) :
    DA.FinAcc (Quotient da.stateEquivSetoid) Symbol where
  start := Quotient.mk da.stateEquivSetoid da.start
  tr q a := Quotient.liftOn q (fun s => Quotient.mk da.stateEquivSetoid (da.tr s a))
    fun _ _ h => Quotient.sound (h.tr a)
  accept := { q | Quotient.liftOn q (fun s => s ∈ da.accept)
    fun _ _ h => propext h.accept_iff }

/-- Multistep transitions in `da.quotient` commute with the quotient projection. -/
@[simp]
theorem quotient_mtr (da : DA.FinAcc State Symbol) (s : State) (xs : List Symbol) :
    da.quotient.mtr (Quotient.mk da.stateEquivSetoid s) xs =
      Quotient.mk da.stateEquivSetoid (da.mtr s xs) := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih => exact ih (da.tr s a)

/-- Quotienting by `StateEquiv` preserves the language of a DFA. -/
@[simp]
theorem quotient_language_eq (da : DA.FinAcc State Symbol) :
    language da.quotient = language da := by
  ext xs
  change da.quotient.mtr (Quotient.mk da.stateEquivSetoid da.start) xs ∈ da.quotient.accept ↔
    da.mtr da.start xs ∈ da.accept
  rw [quotient_mtr]
  rfl

/-- The quotient DFA is always observable. -/
theorem quotient_isObservable (da : DA.FinAcc State Symbol) :
    da.quotient.IsObservable := by
  intro q₁ q₂ hq
  induction q₁ using Quotient.inductionOn with
  | h s₁ =>
    induction q₂ using Quotient.inductionOn with
    | h s₂ =>
      apply Quotient.sound
      intro xs
      have hxs := hq xs
      rw [quotient_mtr, quotient_mtr] at hxs
      exact hxs

/-- Quotienting preserves reachability. -/
theorem quotient_isReachable {da : DA.FinAcc State Symbol} (hreach : da.IsReachable) :
    da.quotient.IsReachable := by
  intro q
  induction q using Quotient.inductionOn with
  | h s =>
    obtain ⟨xs, rfl⟩ := hreach s
    exact ⟨xs, da.quotient_mtr da.start xs⟩

/-- The canonical quotient minimization of a DFA: restrict to reachable states and quotient by
`StateEquiv`. -/
def minimize (da : DA.FinAcc State Symbol) :
    DA.FinAcc (Quotient da.toReachableDA.stateEquivSetoid) Symbol :=
  da.toReachableDA.quotient

/-- Quotient minimization preserves the language of a DFA. -/
@[simp]
theorem minimize_language_eq (da : DA.FinAcc State Symbol) :
    language da.minimize = language da := by
  rw [minimize, quotient_language_eq, toReachableDA_language_eq]

/-- The quotient-minimized DFA is reachable. -/
theorem minimize_isReachable (da : DA.FinAcc State Symbol) :
    da.minimize.IsReachable :=
  quotient_isReachable da.toReachableDA_isReachable

/-- The quotient-minimized DFA is observable. -/
theorem minimize_isObservable (da : DA.FinAcc State Symbol) :
    da.minimize.IsObservable :=
  quotient_isObservable da.toReachableDA

/-- Quotient minimization of a finite DFA produces a minimal DFA for the same language. -/
theorem minimize_isMinimalAutomaton {α : Type} [Finite State] (da : DA.FinAcc State α) :
    da.minimize.IsMinimalAutomaton (language da) := by
  rw [← da.minimize_language_eq]
  exact (isMinimalAutomaton_iff_isReachable_and_isObservable da.minimize).mpr
    ⟨da.minimize_isReachable, da.minimize_isObservable⟩

end DA.FinAcc

/-! ## Brzozowski's minimization algorithm -/

namespace NA.FinAcc

variable {State Symbol : Type*}

/-- Reverses an NFA, determinizes it via the subset construction, and restricts to reachable
states. -/
def revDetReach (na : NA.FinAcc State Symbol) :
    DA.FinAcc na.reverse.toDAFinAcc.reachable Symbol :=
  na.reverse.toDAFinAcc.toReachableDA

/-- `revDetReach` recognizes the reversed language. -/
@[simp]
theorem revDetReach_language_eq (na : NA.FinAcc State Symbol) :
    language na.revDetReach = (language na).reverse := by
  rw [revDetReach, DA.FinAcc.toReachableDA_language_eq, toDAFinAcc_language_eq,
    reverse_language_eq]

/-- `revDetReach` is always reachable. -/
theorem revDetReach_isReachable (na : NA.FinAcc State Symbol) :
    na.revDetReach.IsReachable :=
  na.reverse.toDAFinAcc.toReachableDA_isReachable

/-- For a DFA `da`, running the determinized reversal `(da.toNAFinAcc.reverse).toDAFinAcc` from a
state subset `S` on a word `xs` reaches an accepting subset iff `da.mtr da.start xs.reverse ∈ S`. -/
theorem revDet_mtr_mem_accept_iff (da : DA.FinAcc State Symbol) (S : Set State)
    (xs : List Symbol) :
    da.toNAFinAcc.reverse.toDAFinAcc.mtr S xs ∈ da.toNAFinAcc.reverse.toDAFinAcc.accept ↔
      da.mtr da.start xs.reverse ∈ S := by
  change (∃ s ∈ da.toNAFinAcc.reverse.toSubsetFLTS.mtr S xs,
    s ∈ da.toNAFinAcc.reverse.accept) ↔ da.mtr da.start xs.reverse ∈ S
  simp only [LTS.toSubsetFLTS_mem_mtr, reverse_accept, DA.FinAcc.toNAFinAcc, DA.toNA,
    Set.mem_singleton_iff, exists_eq_right, reverse_mTr, FLTS.toLTS_mtr]
  constructor
  · rintro ⟨q, hqS, rfl⟩
    exact hqS
  · intro hmem
    exact ⟨da.mtr da.start xs.reverse, hmem, rfl⟩

/-- Key Brzozowski invariant: reversing and determinizing a reachable DFA produces an observable
DFA. -/
theorem revDet_isObservable_of_isReachable {da : DA.FinAcc State Symbol}
    (hreach : da.IsReachable) :
    da.toNAFinAcc.reverse.toDAFinAcc.IsObservable := by
  intro S₁ S₂ hEq
  ext q
  obtain ⟨xs, hxs⟩ := hreach q
  have h := hEq xs.reverse
  rw [revDet_mtr_mem_accept_iff, revDet_mtr_mem_accept_iff, List.reverse_reverse, hxs] at h
  exact h

/-- Reversing, determinizing, and trimming a reachable DFA produces an observable DFA. -/
theorem revDetReach_isObservable_of_isReachable {da : DA.FinAcc State Symbol}
    (hreach : da.IsReachable) :
    da.toNAFinAcc.revDetReach.IsObservable :=
  (revDet_isObservable_of_isReachable hreach).toReachableDA

/-- Brzozowski's minimization algorithm for an NFA: reverse, determinize, and restrict to reachable
states twice. -/
def brzozowski (na : NA.FinAcc State Symbol) :
    DA.FinAcc na.revDetReach.toNAFinAcc.reverse.toDAFinAcc.reachable Symbol :=
  na.revDetReach.toNAFinAcc.revDetReach

/-- Brzozowski's algorithm preserves the recognized language. -/
@[simp]
theorem brzozowski_language_eq (na : NA.FinAcc State Symbol) :
    language na.brzozowski = language na := by
  rw [brzozowski, revDetReach_language_eq, DA.FinAcc.toNAFinAcc_language_eq,
    revDetReach_language_eq, _root_.Language.reverse_reverse]

/-- The automaton produced by Brzozowski's algorithm is reachable. -/
theorem brzozowski_isReachable (na : NA.FinAcc State Symbol) :
    na.brzozowski.IsReachable :=
  revDetReach_isReachable na.revDetReach.toNAFinAcc

/-- The automaton produced by Brzozowski's algorithm is observable. -/
theorem brzozowski_isObservable (na : NA.FinAcc State Symbol) :
    na.brzozowski.IsObservable :=
  revDetReach_isObservable_of_isReachable na.revDetReach_isReachable

/-- Brzozowski's theorem: applying reverse-determinize-trim twice to any finite NFA produces a
minimal DFA for the same language. -/
theorem brzozowski_isMinimalAutomaton {α : Type} [Finite State] (na : NA.FinAcc State α) :
    na.brzozowski.IsMinimalAutomaton (language na) := by
  rw [← na.brzozowski_language_eq]
  exact (DA.FinAcc.isMinimalAutomaton_iff_isReachable_and_isObservable na.brzozowski).mpr
    ⟨na.brzozowski_isReachable, na.brzozowski_isObservable⟩

end NA.FinAcc

namespace DA.FinAcc

variable {State Symbol : Type*}

/-- Brzozowski's minimization algorithm for a DFA. -/
def brzozowski (da : DA.FinAcc State Symbol) :
    DA.FinAcc da.toNAFinAcc.revDetReach.toNAFinAcc.reverse.toDAFinAcc.reachable Symbol :=
  da.toNAFinAcc.brzozowski

/-- Brzozowski's algorithm for a DFA preserves the recognized language. -/
@[simp]
theorem brzozowski_language_eq (da : DA.FinAcc State Symbol) :
    language da.brzozowski = language da := by
  rw [brzozowski, NA.FinAcc.brzozowski_language_eq, toNAFinAcc_language_eq]

/-- Brzozowski's theorem for a finite DFA: `da.brzozowski` is a minimal DFA for `language da`. -/
theorem brzozowski_isMinimalAutomaton {α : Type} [Finite State] (da : DA.FinAcc State α) :
    da.brzozowski.IsMinimalAutomaton (language da) := by
  rw [← toNAFinAcc_language_eq]
  exact da.toNAFinAcc.brzozowski_isMinimalAutomaton

/-! ## Moore's partition refinement theorem and decidable equivalence -/

/-- Two states are `k`-equivalent if they agree on all suffix words of length at most `k`. -/
def StateEquivUpTo (da : DA.FinAcc State Symbol) (k : ℕ) (s₁ s₂ : State) : Prop :=
  ∀ xs : List Symbol, xs.length ≤ k → (da.mtr s₁ xs ∈ da.accept ↔ da.mtr s₂ xs ∈ da.accept)

/-- `StateEquivUpTo da k` is an equivalence relation on states. -/
theorem stateEquivUpTo_equivalence (da : DA.FinAcc State Symbol) (k : ℕ) :
    Equivalence (da.StateEquivUpTo k) where
  refl _ _ _ := Iff.rfl
  symm h xs hlen := (h xs hlen).symm
  trans h₁₂ h₂₃ xs hlen := (h₁₂ xs hlen).trans (h₂₃ xs hlen)

/-- The setoid on `State` induced by `k`-equivalence. -/
@[implicit_reducible]
def stateEquivUpToSetoid (da : DA.FinAcc State Symbol) (k : ℕ) : Setoid State where
  r := da.StateEquivUpTo k
  iseqv := da.stateEquivUpTo_equivalence k

/-- `0`-equivalence holds iff two states agree on acceptance. -/
theorem stateEquivUpTo_zero_iff (da : DA.FinAcc State Symbol) {s₁ s₂ : State} :
    da.StateEquivUpTo 0 s₁ s₂ ↔ (s₁ ∈ da.accept ↔ s₂ ∈ da.accept) := by
  constructor
  · intro h
    exact h [] (Nat.le_refl 0)
  · intro h xs hlen
    obtain rfl : xs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    exact h

/-- One-step refinement recurrence: `(k + 1)`-equivalence holds iff two states are `k`-equivalent
and all their single-symbol successors are `k`-equivalent. -/
theorem stateEquivUpTo_succ_iff (da : DA.FinAcc State Symbol) (k : ℕ) {s₁ s₂ : State} :
    da.StateEquivUpTo (k + 1) s₁ s₂ ↔
      da.StateEquivUpTo k s₁ s₂ ∧ ∀ a : Symbol, da.StateEquivUpTo k (da.tr s₁ a) (da.tr s₂ a) := by
  constructor
  · intro h
    refine ⟨fun xs hlen => h xs (Nat.le_succ_of_le hlen), fun a xs hlen => ?_⟩
    exact h (a :: xs) (Nat.succ_le_succ hlen)
  · rintro ⟨h₀, hstep⟩ xs hlen
    cases xs with
    | nil => exact h₀ [] (Nat.zero_le k)
    | cons a xs => exact hstep a xs (Nat.le_of_succ_le_succ hlen)

/-- `StateEquivUpTo` is antitone in the length bound `k`. -/
theorem StateEquivUpTo.antitone {da : DA.FinAcc State Symbol} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {s₁ s₂ : State} (h : da.StateEquivUpTo k₂ s₁ s₂) : da.StateEquivUpTo k₁ s₁ s₂ :=
  fun xs hlen => h xs (le_trans hlen hk)

/-- Full state equivalence implies `k`-equivalence for every `k`. -/
theorem StateEquiv.toUpTo {da : DA.FinAcc State Symbol} {s₁ s₂ : State}
    (h : da.StateEquiv s₁ s₂) (k : ℕ) : da.StateEquivUpTo k s₁ s₂ :=
  fun xs _ => h xs

/-- Stabilization lemma: if `(k + 1)`-equivalence coincides with `k`-equivalence, then
`(k + d)`-equivalence coincides with `k`-equivalence for all `d`. -/
theorem stateEquivUpTo_add_eq_of_step {da : DA.FinAcc State Symbol} {k : ℕ}
    (hstep : da.StateEquivUpTo (k + 1) = da.StateEquivUpTo k) (d : ℕ) :
    da.StateEquivUpTo (k + d) = da.StateEquivUpTo k := by
  induction d with
  | zero => rfl
  | succ d ih =>
    funext s₁ s₂
    apply propext
    rw [show k + (d + 1) = (k + d) + 1 by omega, stateEquivUpTo_succ_iff, ih,
      ← stateEquivUpTo_succ_iff, hstep]

/-- If `(k + 1)`-equivalence coincides with `k`-equivalence, then `k`-equivalence is full
`StateEquiv`. -/
theorem stateEquivUpTo_eq_stateEquiv_of_step {da : DA.FinAcc State Symbol} {k : ℕ}
    (hstep : da.StateEquivUpTo (k + 1) = da.StateEquivUpTo k) :
    da.StateEquivUpTo k = da.StateEquiv := by
  funext s₁ s₂
  apply propext
  refine ⟨fun h xs => ?_, fun h => h.toUpTo k⟩
  have hm : da.StateEquivUpTo (k + xs.length) s₁ s₂ := by
    rwa [stateEquivUpTo_add_eq_of_step hstep xs.length]
  exact hm xs (Nat.le_add_left xs.length k)

private theorem card_quotient_upTo_lt_of_ne [Finite State] (da : DA.FinAcc State Symbol) {k : ℕ}
    (hne : da.StateEquivUpTo (k + 1) ≠ da.StateEquivUpTo k) :
    Nat.card (Quotient (da.stateEquivUpToSetoid k)) <
      Nat.card (Quotient (da.stateEquivUpToSetoid (k + 1))) := by
  have : Fintype State := Fintype.ofFinite State
  have : Fintype (Quotient (da.stateEquivUpToSetoid k)) := Fintype.ofFinite _
  have : Fintype (Quotient (da.stateEquivUpToSetoid (k + 1))) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  let proj : Quotient (da.stateEquivUpToSetoid (k + 1)) →
      Quotient (da.stateEquivUpToSetoid k) :=
    Quotient.map' id fun _ _ h => h.antitone (Nat.le_succ k)
  have hsurj : Function.Surjective proj := by
    intro q
    induction q using Quotient.inductionOn with
    | h s => exact ⟨Quotient.mk (da.stateEquivUpToSetoid (k + 1)) s, rfl⟩
  refine lt_of_le_of_ne (Fintype.card_le_of_surjective proj hsurj) ?_
  intro hcard
  have hinj : Function.Injective proj :=
    ((Fintype.bijective_iff_surjective_and_card proj).mpr ⟨hsurj, hcard.symm⟩).1
  apply hne
  funext s₁ s₂
  apply propext
  refine ⟨fun h => h.antitone (Nat.le_succ k), fun h => ?_⟩
  have hq : proj (Quotient.mk (da.stateEquivUpToSetoid (k + 1)) s₁) =
      proj (Quotient.mk (da.stateEquivUpToSetoid (k + 1)) s₂) :=
    Quotient.sound h
  exact Quotient.exact (hinj hq)

private theorem card_quotient_upTo_le_card [Finite State] (da : DA.FinAcc State Symbol) (k : ℕ) :
    Nat.card (Quotient (da.stateEquivUpToSetoid k)) ≤ Nat.card State := by
  have : Fintype State := Fintype.ofFinite State
  have : Fintype (Quotient (da.stateEquivUpToSetoid k)) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_surjective (Quotient.mk (da.stateEquivUpToSetoid k))
    Quotient.mk_surjective

/-- Moore's theorem (1956): in any finite `n`-state DFA, `(n - 2)`-equivalence coincides with
full `StateEquiv`. -/
theorem stateEquivUpTo_card_sub_two_eq [Finite State] (da : DA.FinAcc State Symbol) :
    da.StateEquivUpTo (Nat.card State - 2) = da.StateEquiv := by
  by_contra hne
  have hstep_ne : ∀ j ≤ Nat.card State - 2,
      da.StateEquivUpTo (j + 1) ≠ da.StateEquivUpTo j := by
    intro j hj heq
    apply hne
    funext s₁ s₂
    apply propext
    refine ⟨fun h => ?_, fun h => h.toUpTo (Nat.card State - 2)⟩
    have hEq := stateEquivUpTo_eq_stateEquiv_of_step heq
    exact (congrFun (congrFun hEq s₁) s₂).mp (h.antitone hj)
  by_cases h0 : Nat.card (Quotient (da.stateEquivUpToSetoid 0)) ≤ 1
  · have hall : ∀ s₁ s₂ : State, da.StateEquivUpTo 0 s₁ s₂ := by
      intro s₁ s₂
      have : Fintype (Quotient (da.stateEquivUpToSetoid 0)) := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card] at h0
      have : Subsingleton (Quotient (da.stateEquivUpToSetoid 0)) :=
        Fintype.card_le_one_iff_subsingleton.mp h0
      exact Quotient.exact (Subsingleton.elim
        (Quotient.mk (da.stateEquivUpToSetoid 0) s₁)
        (Quotient.mk (da.stateEquivUpToSetoid 0) s₂))
    apply hne
    funext s₁ s₂
    apply propext
    refine ⟨fun _ xs => ?_, fun h => h.toUpTo _⟩
    exact (da.stateEquivUpTo_zero_iff).mp (hall (da.mtr s₁ xs) (da.mtr s₂ xs))
  · have h0_ge : 2 ≤ Nat.card (Quotient (da.stateEquivUpToSetoid 0)) := by omega
    have hcard_ge : 2 ≤ Nat.card State :=
      le_trans h0_ge (da.card_quotient_upTo_le_card 0)
    have hgrow : ∀ j ≤ Nat.card State - 1,
        Nat.card (Quotient (da.stateEquivUpToSetoid 0)) + j ≤
          Nat.card (Quotient (da.stateEquivUpToSetoid j)) := by
      intro j hj
      induction j with
      | zero => simp
      | succ j ih =>
        have hlt := da.card_quotient_upTo_lt_of_ne (hstep_ne j (by omega))
        have hprev := ih (by omega)
        omega
    have hbound := hgrow (Nat.card State - 1) (le_refl _)
    have hle := da.card_quotient_upTo_le_card (Nat.card State - 1)
    omega

/-- Any two inequivalent states of a finite `n`-state DFA are distinguished by a word of length at
most `n - 2`. -/
theorem exists_distinguishing_word_length_le [Finite State] (da : DA.FinAcc State Symbol)
    {s₁ s₂ : State} (h : ¬ da.StateEquiv s₁ s₂) :
    ∃ xs : List Symbol, xs.length ≤ Nat.card State - 2 ∧
      ¬ (da.mtr s₁ xs ∈ da.accept ↔ da.mtr s₂ xs ∈ da.accept) := by
  rw [← da.stateEquivUpTo_card_sub_two_eq] at h
  by_contra hall
  exact h fun xs hlen => by_contra fun hneq => hall ⟨xs, hlen, hneq⟩

/-- Disjoint union of two DFAs over the same alphabet (used to compare states across two DFAs). -/
def sum (da₁ : DA.FinAcc State₁ Symbol) (da₂ : DA.FinAcc State₂ Symbol) :
    DA.FinAcc (State₁ ⊕ State₂) Symbol where
  start := Sum.inl da₁.start
  tr s a := match s with
    | .inl s₁ => .inl (da₁.tr s₁ a)
    | .inr s₂ => .inr (da₂.tr s₂ a)
  accept := { s | match s with
    | .inl s₁ => s₁ ∈ da₁.accept
    | .inr s₂ => s₂ ∈ da₂.accept }

@[simp]
theorem sum_mtr_inl (da₁ : DA.FinAcc State₁ Symbol) (da₂ : DA.FinAcc State₂ Symbol)
    (s₁ : State₁) (xs : List Symbol) :
    (da₁.sum da₂).mtr (Sum.inl s₁) xs = Sum.inl (da₁.mtr s₁ xs) := by
  induction xs generalizing s₁ with
  | nil => rfl
  | cons a xs ih => exact ih (da₁.tr s₁ a)

@[simp]
theorem sum_mtr_inr (da₁ : DA.FinAcc State₁ Symbol) (da₂ : DA.FinAcc State₂ Symbol)
    (s₂ : State₂) (xs : List Symbol) :
    (da₁.sum da₂).mtr (Sum.inr s₂) xs = Sum.inr (da₂.mtr s₂ xs) := by
  induction xs generalizing s₂ with
  | nil => rfl
  | cons a xs ih => exact ih (da₂.tr s₂ a)

/-- Two DFAs recognize the same language iff their start states are `StateEquiv` in their disjoint
union. -/
theorem language_eq_iff_sum_stateEquiv (da₁ : DA.FinAcc State₁ Symbol)
    (da₂ : DA.FinAcc State₂ Symbol) :
    language da₁ = language da₂ ↔
      (da₁.sum da₂).StateEquiv (Sum.inl da₁.start) (Sum.inr da₂.start) := by
  constructor
  · intro h xs
    rw [sum_mtr_inl, sum_mtr_inr]
    exact Set.ext_iff.mp h xs
  · intro h
    ext xs
    have hxs := h xs
    rw [sum_mtr_inl, sum_mtr_inr] at hxs
    exact hxs

/-- Moore's equivalence bound: two finite DFAs with `n₁` and `n₂` states recognize the same
language if and only if they agree on all words of length at most `n₁ + n₂ - 2`. -/
theorem language_eq_iff_agree_le [Finite State₁] [Finite State₂]
    (da₁ : DA.FinAcc State₁ Symbol) (da₂ : DA.FinAcc State₂ Symbol) :
    language da₁ = language da₂ ↔
      ∀ xs : List Symbol, xs.length ≤ Nat.card State₁ + Nat.card State₂ - 2 →
        (xs ∈ language da₁ ↔ xs ∈ language da₂) := by
  have : Fintype State₁ := Fintype.ofFinite State₁
  have : Fintype State₂ := Fintype.ofFinite State₂
  have hcard : Nat.card (State₁ ⊕ State₂) = Nat.card State₁ + Nat.card State₂ := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum]
  rw [language_eq_iff_sum_stateEquiv, ← (da₁.sum da₂).stateEquivUpTo_card_sub_two_eq, hcard]
  constructor
  · intro h xs hlen
    have hxs := h xs hlen
    rw [sum_mtr_inl, sum_mtr_inr] at hxs
    exact hxs
  · intro h xs hlen
    rw [sum_mtr_inl, sum_mtr_inr]
    exact h xs hlen

/-- Computable decidability of `k`-equivalence on a DFA with a finite alphabet and decidable
acceptance predicate. -/
@[instance_reducible]
def decidableStateEquivUpTo (da : DA.FinAcc State Symbol) [Fintype Symbol]
    [DecidablePred (· ∈ da.accept)] : ∀ k, DecidableRel (da.StateEquivUpTo k)
  | 0 => fun s₁ s₂ =>
    decidable_of_iff (s₁ ∈ da.accept ↔ s₂ ∈ da.accept) (da.stateEquivUpTo_zero_iff).symm
  | k + 1 =>
    letI := da.decidableStateEquivUpTo k
    fun s₁ s₂ =>
      decidable_of_iff
        (da.StateEquivUpTo k s₁ s₂ ∧ ∀ a : Symbol, da.StateEquivUpTo k (da.tr s₁ a) (da.tr s₂ a))
        (da.stateEquivUpTo_succ_iff k).symm

/-- Computable decidability of full `StateEquiv` on a finite DFA via Moore's bound. -/
@[instance_reducible]
def decidableStateEquiv (da : DA.FinAcc State Symbol) [Fintype State] [Fintype Symbol]
    [DecidablePred (· ∈ da.accept)] : DecidableRel da.StateEquiv := fun s₁ s₂ =>
  letI := da.decidableStateEquivUpTo (Fintype.card State - 2)
  decidable_of_iff (da.StateEquivUpTo (Fintype.card State - 2) s₁ s₂)
    (by rw [← Nat.card_eq_fintype_card, da.stateEquivUpTo_card_sub_two_eq])

/-- Computable decidability of language equality between two finite DFAs via Moore's bound. -/
@[instance_reducible]
def decidableLanguageEq (da₁ : DA.FinAcc State₁ Symbol) (da₂ : DA.FinAcc State₂ Symbol)
    [Fintype State₁] [Fintype State₂] [Fintype Symbol]
    [DecidablePred (· ∈ da₁.accept)] [DecidablePred (· ∈ da₂.accept)] :
    Decidable (language da₁ = language da₂) :=
  letI : DecidablePred (· ∈ (da₁.sum da₂).accept) := fun s =>
    match s with
    | .inl s₁ => inferInstanceAs (Decidable (s₁ ∈ da₁.accept))
    | .inr s₂ => inferInstanceAs (Decidable (s₂ ∈ da₂.accept))
  letI := (da₁.sum da₂).decidableStateEquiv
  decidable_of_iff ((da₁.sum da₂).StateEquiv (Sum.inl da₁.start) (Sum.inr da₂.start))
    (language_eq_iff_sum_stateEquiv da₁ da₂).symm

end DA.FinAcc

end Cslib.Automata
