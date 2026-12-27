/-
Copyright (c) 2026 Ido Ram & Roi Tiefenbrunn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ido Ram & Roi Tiefenbrunn
-/

module

public import Cslib.Init
public import Mathlib.Basic.Sign.Defs
public import Mathlib.Algebra.Ring.Int.Defs
public import Cslib.Foundations.Semantics.FLTS.Basic

/-!
# One Counter Functional Labelled Transition System (OneCounterFLTS)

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
/--
One Counter configuration transition function.
Implementation note: The motivation to use Option (State × Nat) is that we can safely represent
a valid configuration as some (s,c) where c ≥ 0, so that after a step,
we either reach a new valid configuration or an invalid configuration which kills the run (none).
-/
@[scoped grind =]
def toNatFLTS (ocflts : OneCounterFLTS State Label) : FLTS (Option (State × Nat)) Label where
  tr
    | none, _ => none
    | some (q, c), μ =>
      let (p, u) := ocflts.tr q μ
      let c' := (c : ℤ) + (u : ℤ)
      if 0 ≤ c' then some (p, c'.toNat) else none

/--
One Counter configuration transition function on integer count.
This 'allows' for invalid runs.
-/
@[scoped grind =]
def toIntFLTS (ocflts : OneCounterFLTS State Label) : FLTS (State × ℤ) Label where
  tr := fun (q, c) μ =>
    let (p, u) := ocflts.tr q μ
    let c' := c + u
    (p, c')

/--
The `reaching` of a list of labels is the resultant state reached as
a result of these labels on the initial state.
Note that this is equivalent to the FLTS.mtr of the ocflts.tr function,
if we ignore the `update` fields.
-/
@[scoped grind =]
def reaching (ocflts : OneCounterFLTS State Label) (q : State) (μs : List Label) : State :=
  (ocflts.toIntFLTS.mtr (q, 0) μs).1

/--
The `effect` of a list of labels is the overall change in the counter as
a result of these labels on the initial state. This change can be negative.
-/
@[scoped grind =]
def effect (ocflts : OneCounterFLTS State Label) (q : State) (μs : List Label) : ℤ :=
  (ocflts.toIntFLTS.mtr (q, 0) μs).2

variable {ocflts : OneCounterFLTS State Label}

@[scoped grind =]
theorem generalized_reaching_effect (c : ℤ) (q : State) (μs : List Label)
    : ocflts.toIntFLTS.mtr (q, c) μs = (ocflts.reaching q μs, ocflts.effect q μs + c) := by
  simp only [reaching, effect]
  induction μs using List.reverseRecOn with
  | nil => simp [FLTS.mtr_nil_eq]
  | append_singleton head tail ih => simp at *; grind

/--
If the run ends with a valid configuration,
then at no point in the run an invalid configuration was met.
-/
@[scoped grind .]
theorem out_some_in_some
    {ocq : Option (State × Nat)} {μs : List Label} (h : (ocflts.toNatFLTS.mtr ocq μs).isSome)
    : ocq.isSome := by
  have singlestep : ∀ ocq μ, (ocflts.toNatFLTS.tr ocq μ).isSome → ocq.isSome := by
    cases ocq <;> grind
  induction μs using List.reverseRecOn
    <;> grind [Option.isSome_iff_exists, FLTS.mtr_nil_eq, FLTS.mtr_concat_eq]

/-- For an invalid configuration, no run can recover into a valid configuration. -/
@[simp]
theorem in_none_out_none {μs : List Label} : ocflts.toNatFLTS.mtr none μs = none := by
  induction μs using List.reverseRecOn with
  | nil => simp only [FLTS.mtr_nil_eq]
  | append_singleton head tail ih =>
    simp only [FLTS.mtr_concat_eq, ih]
    grind

@[scoped grind =]
theorem concat_reaching (q : State) (μs1 μs2 : List Label)
    : ocflts.reaching q (μs1 ++ μs2) = ocflts.reaching (ocflts.reaching q μs1) μs2 := by
  simp only [reaching, FLTS.mtr_append_eq] at *
  grind

/-- Effect on the concatenation is the addition of the effects -/
@[scoped grind =]
theorem concat_effect (q : State) (μs1 μs2 : List Label)
    : ocflts.effect q (μs1 ++ μs2)
      = ocflts.effect q μs1 + ocflts.effect (ocflts.reaching q μs1) μs2 := by
  simp only [effect, FLTS.mtr_append_eq] at *
  grind

/-- Valid OneCounterFLTS.mtr resulting configuration includes `reaching` -/
@[scoped grind .]
theorem mtr_valid_reaching
    (q q' : State) (c c' : Nat) (μs : List Label)
    (h : ocflts.toNatFLTS.mtr (some (q, c)) μs = some (q', c'))
    : ocflts.reaching q μs = q' := by
  simp only [reaching]
  induction μs using List.reverseRecOn generalizing q' c' with
  | nil => simp only [FLTS.mtr_nil_eq] at *; grind
  | append_singleton head tail ih =>
    simp only [FLTS.mtr_concat_eq] at *
    grind

/-- Valid OneCounterFLTS.mtr resulting configuration includes `effect` -/
@[scoped grind .]
theorem mtr_valid_effect
    (q q' : State) (c c' : Nat) (μs : List Label)
    (h : ocflts.toNatFLTS.mtr (some (q, c)) μs = some (q', c'))
    : c' = c + (ocflts.effect q μs) := by
  simp only [effect]
  induction μs using List.reverseRecOn generalizing q' c' with
  | nil => simp at *; grind
  | append_singleton head tail ih =>
    simp only [FLTS.mtr_concat_eq] at *
    grind

/-- In a valid run, the overall effect cannot be lower than the initial counter value -/
@[scoped grind .]
theorem effect_bound
    (q : State) (c : Nat) (μs : List Label) (h : (ocflts.toNatFLTS.mtr (some (q, c)) μs).isSome)
    : -c ≤ (ocflts.effect q μs) := by
  simp [Option.isSome_iff_exists] at h
  have := ocflts.mtr_valid_effect
  grind

/-- A greater initial counter value cannot limit the validity of runs -/
@[scoped grind .]
theorem monotonicity
    (q q' : State) (c c' : Nat) (μs : List Label)
    (h : ocflts.toNatFLTS.mtr (some (q, c)) μs = some (q', c'))
    (d : Nat)
    : ocflts.toNatFLTS.mtr (some (q, c + d)) μs = some (q', c' + d) := by
  induction μs generalizing q c d with
  | nil => simp at *; grind
  | cons head tail ih =>
    have cons_run_c
        : ∀ c,
          ocflts.toNatFLTS.mtr (some (q, c)) (head :: tail)
            = ocflts.toNatFLTS.mtr (ocflts.toNatFLTS.tr (some (q, c)) head) tail := by
      intro _; rfl
    have validhead : ∃ q1 c1, ocflts.toNatFLTS.tr (some (q, c)) head = some (q1, c1) := by
      grind [cons_run_c c, ocflts.out_some_in_some, ocflts.in_none_out_none]
    choose q1 c1 validhead using validhead
    specialize ih q1 c1
    grind

end OneCounterFLTS
end Cslib
