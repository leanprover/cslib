/-
Copyright (c) 2026 Ido Ram & Roi Tiefenbrunn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ido Ram & Roi Tiefenbrunn
-/

module

public import Cslib.Init
public import Mathlib.Basic.Sign.Basic
public import Cslib.Foundations.Semantics.FLTS.Basic

/-! # One Counter Functional Labelled Transition System (OneCounterFLTS)

A One Counter Functional Labelled Transition System is an extension of `FLTS` where
the transition function also provides updates to a counter.

This is a generalisation of Deterministic One Counter Nets (DOCN).

## Motivation
One Counter Nets is a model extending upon finite automata where configurations are
objects within State × Nat, where that natural number is the `counter` of the run.
Along the run, the counter is updated according to the update value provided by
the transition function. A run is killed when a counter becomes negative.

## References

* [Keya Prakash, K. S. Thejaswini
  *On History-Deterministic One-Counter Nets*][Prakash2022]
-/

@[expose] public section

namespace Cslib

/--
A One Counter Functional Labelled Transition System (OneCounterFLTS) for a type of states (`State`)
and a type of transition labels (`Label`) consists of a labelled transition function (`tr`).
Update values can either increment (+1), decrement (-1) or leave the counter unchanged (0).
-/
structure OneCounterFLTS (State Label : Type*) where
  /-- The transition function. -/
  tr : State → Label → State × SignType

namespace OneCounterFLTS

variable {State Label : Type*} {ocflts : OneCounterFLTS State Label}

/-- One Counter configuration transition function.
Implementation note: The motivation to use Option (State × Nat) is that we can safely represent
a valid configuration as some (s,c) where c ≥ 0, so that after a step,
we either reach a new valid configuration or an invalid configuration which kills the run (none).
-/
@[scoped grind =]
def toFLTS (ocflts : OneCounterFLTS State Label) : FLTS (Option (State × Nat)) Label where
  tr
  | none, _ => none
  | some (q,c), μ => 
    let (p, u) := ocflts.tr q μ
    let c' := (c : ℤ) + (u : ℤ)
    if 0 ≤ c' then some (p, c'.toNat) else none

/-The `effect` of a list of labels is the overall change in the counter as
a result of these labels on the initial state. This change can be negative.
-/
@[scoped grind =]
def effect (q : State) (μs : List Label) : ℤ :=
  (μs.foldl (fun (q,c) s => ((ocflts.tr q s).1, c + (ocflts.tr q s).2)) (q,0)).2

/- Planned to be proved
theorem mtr_valid_effect {μs : List Label} :
  ocflts.toFLTS.mtr (some (q, c)) μs = some (q', c') → c' = c + (ocflts.effect q μs) := by
  sorry

theorem effect_bound {μs : List Label} :
  ocflts.toFLTS.mtr (some (q, c)) μs = some (q', c') → (ocflts.effect q μs) ≥ -c := by
  sorry

theorem monotonicity {μs : List Label} :
  ocflts.toFLTS.mtr (some (q, c)) μs = some (q', c') →
  ∀ C ≥ c, ocflts.toFLTS.mtr (some (q, C)) μs = some (q', c' + (C - c)) := by
  sorry
-/

end OneCounterFLTS
end Cslib
