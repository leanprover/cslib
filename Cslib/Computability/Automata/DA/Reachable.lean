/-
Copyright (c) 2026 Ching-Tsun Chou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ching-Tsun Chou
-/

module

public import Cslib.Computability.Automata.DA.Basic

/-! # Restricting a deterministic automaton to its reachable states

This file defines a construction on `Automata.DA` that restricts its state type to
the subtype of its reachable states and proves that this construction preserves
the notion of infinite runs and the language of a Rabin automaton.  Similar results
for other automata types are of course possible, but are left to future work.  Here
we limit ourselves to the results needed for the Safra construction.
-/

@[expose] public section

namespace Cslib.Automata.DA

open ωAcceptor

variable {State : Type} {Symbol : Type*}

/-- The set of reachable states of a deterministic automaton. -/
def reachable (da : DA State Symbol) : Set State :=
  { s | ∃ as, da.mtr da.start as = s }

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

/-- Every state in every infinite run of the restricted automaton is essentially
the same state in a run of the original automaton. -/
theorem toReachableDA_run (da : DA State Symbol) (as : ωSequence Symbol) (n : ℕ) :
    (da.toReachableDA.run as n : State) = da.run as n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run_succ, run_succ, ← ih]
    rfl

namespace Rabin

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
