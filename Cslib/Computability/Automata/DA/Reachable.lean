/-
Copyright (c) 2026 Ching-Tsun Chou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ching-Tsun Chou, Coleman Maher
-/

module

public import Cslib.Computability.Automata.DA.Basic

/-! # Restricting a deterministic automaton to its reachable states

This file defines a construction on `Automata.DA` that restricts its state type to
the subtype of its reachable states and proves that this construction preserves
finite multistep transitions, infinite runs, and the languages of finite-word
(`DA.FinAcc`) and Rabin (`DA.Rabin`) automata.
-/

@[expose] public section

namespace Cslib.Automata.DA

variable {State : Type*} {Symbol : Type*}

/-- The set of reachable states of a deterministic automaton. -/
def reachable (da : DA State Symbol) : Set State :=
  { s | ∃ as, da.mtr da.start as = s }

/-- A deterministic automaton is reachable if every state is reachable from its start state. -/
def IsReachable (da : DA State Symbol) : Prop :=
  ∀ s, s ∈ da.reachable

/-- Every state in every infinite run is a reachable state. -/
theorem run_reachable (da : DA State Symbol) (as : ωSequence Symbol) (n : ℕ) :
    da.run as n ∈ da.reachable :=
  ⟨as.extract 0 n, mtr_extract_eq_run⟩

lemma reachable_tr {da : DA State Symbol} {s : State} (h : s ∈ da.reachable) (a : Symbol) :
    da.tr s a ∈ da.reachable := by
  obtain ⟨as, rfl⟩ := h
  use as ++ [a]
  simp

/-- Restricting the state space of a deterministic automaton to the subtype of
its reachable states. -/
def toReachableDA (da : DA State Symbol) : DA (da.reachable) Symbol where
  start := ⟨da.start, [], rfl⟩
  tr s a := ⟨da.tr s.val a, reachable_tr s.prop a⟩

/-- Multistep transitions of `da.toReachableDA` agree with those of `da` on underlying states. -/
@[simp]
theorem toReachableDA_mtr (da : DA State Symbol) (s : da.reachable) (xs : List Symbol) :
    (da.toReachableDA.mtr s xs : State) = da.mtr s.val xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih => exact ih ⟨da.tr s.val a, reachable_tr s.prop a⟩

/-- Every state of `da.toReachableDA` is reachable. -/
theorem toReachableDA_isReachable (da : DA State Symbol) : da.toReachableDA.IsReachable := by
  rintro ⟨s, xs, hxs⟩
  refine ⟨xs, Subtype.ext ?_⟩
  rw [toReachableDA_mtr]
  exact hxs

/-- Every state in every infinite run of the restricted automaton is essentially
the same state in a run of the original automaton. -/
theorem toReachableDA_run (da : DA State Symbol) (as : ωSequence Symbol) (n : ℕ) :
    (da.toReachableDA.run as n : State) = da.run as n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run_succ, run_succ, ← ih]
    rfl

namespace FinAcc

open Acceptor

/-- Restricting the state space of a finite-word deterministic automaton to the subtype of
its reachable states. -/
def toReachableDA (da : DA.FinAcc State Symbol) : DA.FinAcc da.reachable Symbol where
  toDA := da.toDA.toReachableDA
  accept := { s | s.val ∈ da.accept }

/-- Restricting to the subtype of reachable states does not change the language
accepted by a finite-word deterministic automaton. -/
@[simp]
theorem toReachableDA_language_eq (da : DA.FinAcc State Symbol) :
    language da.toReachableDA = language da := by
  ext xs
  change (da.toDA.toReachableDA.mtr da.toDA.toReachableDA.start xs : State) ∈ da.accept ↔
    da.mtr da.start xs ∈ da.accept
  rw [DA.toReachableDA_mtr]
  rfl

/-- Every state of `da.toReachableDA` is reachable. -/
theorem toReachableDA_isReachable (da : DA.FinAcc State Symbol) :
    da.toReachableDA.IsReachable :=
  da.toDA.toReachableDA_isReachable

end FinAcc

namespace Rabin

open ωAcceptor

/-- Restricting the state space of a deterministic Rabin automaton to the subtype of
its reachable states. -/
def toReachableDA (da : DA.Rabin State Symbol) : DA.Rabin (da.reachable) Symbol where
  toDA := da.toDA.toReachableDA
  pairs := { p | ∃ acc rej, ⟨acc, rej⟩ ∈ da.pairs ∧ p = ⟨{s | s.val ∈ acc}, {s | s.val ∈ rej}⟩ }

/-- Restricting to the subtype of reachable states does not change the language
accepted by a deterministic Rabin automaton. -/
theorem toReachableDA_language_eq (da : DA.Rabin State Symbol) :
    language da.toReachableDA = language da := by
  ext xs
  constructor
  · rintro ⟨_, ⟨acc, rej, hp, rfl⟩, h1, h2⟩
    refine ⟨⟨acc, rej⟩, hp, h1.mono fun k hk => ?_, h2.mono fun k hk => ?_⟩
    all_goals rwa [← da.toDA.toReachableDA_run]
  · rintro ⟨⟨acc, rej⟩, hp, h1, h2⟩
    refine ⟨_, ⟨acc, rej, hp, rfl⟩, h1.mono fun k hk => ?_, h2.mono fun k hk => ?_⟩
    · change ↑(da.toDA.toReachableDA.run xs k) ∈ acc
      rwa [da.toDA.toReachableDA_run]
    · change ↑(da.toDA.toReachableDA.run xs k) ∉ rej
      rwa [da.toDA.toReachableDA_run]

end Rabin

end Cslib.Automata.DA
