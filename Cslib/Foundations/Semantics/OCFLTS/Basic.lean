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

variable {State Label : Type*}

/-- One counter configuration transition function.
Implementation note: The motivation to use Option (State × Nat) is that we can safely represent
a valid configuration as some (s,c) where c ≥ 0, so that after a step,
we either reach a new valid configuration or an invalid configuration which kills the run (none).
-/
def configurationTr (ocflts : OneCounterFLTS State Label) : FLTS (Option (State × Nat)) Label := 
  {
    tr := 
    fun o μ =>
        match o with
        | none => none
        | some (q, c) =>
          let (p, u) := ocflts.tr q μ
          if u ≥ 0 then some (p, c + (u : ℤ).toNat)
          /- In case of decrease, we have to check c ≥ 1-/
          else if c ≥ 1 then some (p, c - 1)
          else none
  }

end OneCounterFLTS
end Cslib
