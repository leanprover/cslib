/-
Copyright (c) 2025 Fabrizio Montesi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Montesi, Ching-Tsun Chou
-/

module

public import Cslib.Computability.Automata.Acceptors.Acceptor
public import Cslib.Computability.Automata.Acceptors.OmegaAcceptor
public import Cslib.Foundations.Data.OmegaSequence.InfOcc
public import Cslib.Foundations.Semantics.FLTS.Basic

import Cslib.Foundations.Data.OmegaSequence.Init

/-! # Deterministic Automata

A Deterministic Automaton (`DA`) is an automaton defined by a transition function equipped with an
initial state.

Automata with different accepting conditions are then defined as extensions of `DA`.
These include, for example, a generalised version of DFA as found in the literature (without
finiteness assumptions), deterministic Buchi automata, deterministic Muller automata, and
deterministic Rabin automata.

## References

* [Hopcroft2006] J. E. Hopcroft, R. Motwani, J. D. Ullman,
  *Introduction to Automata Theory, Languages, and Computation*

* [Thomas1990] W. Thomas, Automata on Infinite Objects
-/

@[expose] public section

open List Filter Cslib.ωSequence
open scoped Cslib.FLTS

namespace Cslib.Automata

/-- A deterministic automaton extends a `FLTS` with a unique initial state. -/
structure DA (State Symbol : Type*) extends FLTS State Symbol where
  /-- The initial state of the automaton. -/
  start : State

namespace DA

variable {State Symbol : Type*}

/-- Helper function for defining `run` below. -/
@[scoped grind =]
def run' (da : DA State Symbol) (xs : ωSequence Symbol) : ℕ → State
  | 0 => da.start
  | n + 1 => da.tr (run' da xs n) (xs n)

/-- Infinite run. -/
@[scoped grind =]
def run (da : DA State Symbol) (xs : ωSequence Symbol) : ωSequence State := da.run' xs

@[simp, scoped grind =]
theorem run_zero {da : DA State Symbol} {xs : ωSequence Symbol} :
    da.run xs 0 = da.start :=
  rfl

@[simp, scoped grind =]
theorem run_succ {da : DA State Symbol} {xs : ωSequence Symbol} {n : ℕ} :
    da.run xs (n + 1) = da.tr (da.run xs n) (xs n) := by
  rfl

@[simp, scoped grind =]
theorem mtr_extract_eq_run {da : DA State Symbol} {xs : ωSequence Symbol} {n : ℕ} :
    da.mtr da.start (xs.extract 0 n) = da.run xs n := by
  induction n
  case zero => rfl
  case succ n h_ind => grind

theorem mtr_run_extract_eq_run {da : DA State Symbol} {xs : ωSequence Symbol} {m n : ℕ}
    (h : m ≤ n) : da.mtr (da.run xs m) (xs.extract m n) = da.run xs n := by
  rw [← mtr_extract_eq_run, ← FLTS.mtr_append_eq,
    append_extract_extract (Nat.zero_le m) h, mtr_extract_eq_run]

/-- A deterministic automaton that accepts finite strings (lists of symbols). -/
structure FinAcc (State Symbol : Type*) extends DA State Symbol where
  /-- The set of accepting states. -/
  accept : Set State

namespace FinAcc

/-- A `DA.FinAcc` accepts a string if its multistep transition function maps the start state and
the string to an accept state.

This is the standard string recognition performed by DFAs in the literature. -/
@[simp, scoped grind =]
instance : Acceptor (DA.FinAcc State Symbol) Symbol where
  Accepts (a : DA.FinAcc State Symbol) (xs : List Symbol) :=
    a.mtr a.start xs ∈ a.accept

end FinAcc

/-- Deterministic Buchi automaton. -/
structure Buchi (State Symbol : Type*) extends DA State Symbol where
  /-- The set of accepting states. -/
  accept : Set State

namespace Buchi

/-- An infinite run is accepting iff accepting states occur infinitely many times. -/
@[simp, scoped grind =]
instance : ωAcceptor (Buchi State Symbol) Symbol where
  Accepts (a : Buchi State Symbol) (xs : ωSequence Symbol) :=
    ∃ᶠ k in atTop, a.run xs k ∈ a.accept

end Buchi

/-- Deterministic Muller automaton. -/
structure Muller (State Symbol : Type*) extends DA State Symbol where
  /-- The set of sets of accepting states. -/
  accept : Set (Set State)

namespace Muller

/-- An infinite run is accepting iff the set of states that occur infinitely many times
is one of the sets in `accept`. -/
@[simp, scoped grind =]
instance : ωAcceptor (Muller State Symbol) Symbol where
  Accepts (a : Muller State Symbol) (xs : ωSequence Symbol) :=
    (a.run xs).infOcc ∈ a.accept

end Muller

/-- Deterministic Rabin automaton. -/
structure Rabin (State Symbol : Type*) extends DA State Symbol where
  /-- The set of (accepting states, rejecting states) pairs. -/
  pairs : Set (Set State × Set State)

namespace Rabin

/-- An infinite run is accepting iff there exists an (`accept`, `reject`) pair such that
the states in `accept` appear infinitely often and the states in `reject` cease to appear
from some point onward. -/
@[simp, scoped grind =]
instance : ωAcceptor (Rabin State Symbol) Symbol where
  Accepts (a : Rabin State Symbol) (xs : ωSequence Symbol) :=
    ∃ p ∈ a.pairs, let ⟨accept, reject⟩ := p
      (∃ᶠ k in atTop, a.run xs k ∈ accept) ∧
      (∀ᶠ k in atTop, a.run xs k ∉ reject)

end Rabin

end DA

end Cslib.Automata
