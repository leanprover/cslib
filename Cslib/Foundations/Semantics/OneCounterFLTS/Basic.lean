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

/-- If the run ends with a valid configuration,
then at no point in the run an invalid configuration was met.
-/
@[scoped grind .]
theorem out_some_in_some {ocq : Option (State × Nat)} {μs : List Label} :
  ocflts.toFLTS.mtr ocq μs = some (q', c') → ∃ q c, ocq = Option.some (q,c) := by
    have singlestep :
      ∀ ocq q' c' μ, ocflts.toFLTS.tr ocq μ = some (q', c') → ∃ q c, ocq = Option.some (q,c) := by
        cases ocq <;> grind
    induction μs using List.reverseRecOn generalizing q' c' with
    | nil => intro out ; simp only [FLTS.mtr_nil_eq] at out ; use q', c'
    | append_singleton head tail ih =>
      intro out
      simp only [FLTS.mtr_concat_eq] at out
      grind

/-- For an invalid configuration, no run can recover into a valid configuration. -/
@[simp]
theorem in_none_out_none {μs : List Label} : ocflts.toFLTS.mtr none μs = none := by
  induction μs using List.reverseRecOn with
  | nil => simp only [FLTS.mtr_nil_eq]
  | append_singleton head tail ih =>
    simp only [FLTS.mtr_concat_eq, ih]
    grind

/-- Helper definition for definining reaching & effect.
It is a generalization of tr given a initial counter value `n`
-/
@[scoped grind =]
def ReachingEffectN (q : State) (n : ℤ) (μs : List Label) : (State × ℤ) := 
  (μs.foldl (fun (q,c) s => ((ocflts.tr q s).1, c + (ocflts.tr q s).2)) (q,n))

/-- Helper definition for definining Reaching and Effect.
It is an instantiation of the general case when `n=0`.
-/
@[scoped grind =]
def ReachingEffect (q : State) (μs : List Label) : (State × ℤ) := ocflts.ReachingEffectN q 0 μs

/-- The `reaching` of a list of labels is the resultant state reached as
a result of these labels on the initial state.
Note that this is equivalent to the FLTS.mtr of the ocflts.tr function,
if we ignore the `update` fields.
-/
@[scoped grind =]
def reaching (q : State) (μs : List Label) : State := (ocflts.ReachingEffect q μs).1

@[scoped grind =]
theorem concat_reaching (q : State) (μs1 μs2 : List Label) :
  ocflts.reaching q (μs1 ++ μs2) = ocflts.reaching (ocflts.reaching q μs1) μs2 := by
  induction μs2 using List.reverseRecOn <;> grind

/-- The `effect` of a list of labels is the overall change in the counter as
a result of these labels on the initial state. This change can be negative.
-/
@[scoped grind =]
def effect (q : State) (μs : List Label) : ℤ := (ocflts.ReachingEffect q μs).2

/-- Generalizing the effect from an initial counter value `n`, shifts it by `n` -/
@[scoped grind =]
theorem effect_shift (q : State) (μs : List Label) (n : ℤ) :
  (ocflts.ReachingEffectN q n μs).2 = (ocflts.ReachingEffect q μs).2 + n := by
    induction μs generalizing q n with
    | nil => grind
    | cons head tail ih =>
      simp only [ReachingEffect, ReachingEffectN] at *
      grind

/-- Effect on the concatenation is the addition of the effects -/
@[scoped grind =]
theorem concat_effect (q : State) (μs1 μs2 : List Label) :
  ocflts.effect q (μs1 ++ μs2) = ocflts.effect q μs1 + ocflts.effect (ocflts.reaching q μs1) μs2 :=
  have cons_effect :
    ∀ q μ μs, ocflts.effect q (μ :: μs) =
    ocflts.effect q [μ] + ocflts.effect (ocflts.reaching q [μ]) μs := by
      intro q μ μs
      have := ocflts.effect_shift (ocflts.tr q μ).1 μs (ocflts.tr q μ).2
      grind
  by induction μs1 generalizing q <;> grind

/-- Valid OneCounterFLTS.mtr resulting configuration includes `reaching` -/
@[scoped grind .]
theorem mtr_valid_reaching (q q' : State) (c c' : Nat) (μs : List Label) :
  ocflts.toFLTS.mtr (some (q, c)) μs = some (q', c') → ocflts.reaching q μs = q' := by
  intro some
  induction μs using List.reverseRecOn generalizing q' c' with
  | nil => simp only [FLTS.mtr_nil_eq] at some ; grind
  | append_singleton head tail ih =>
    simp only [FLTS.mtr_concat_eq] at some
    grind

/-- Valid OneCounterFLTS.mtr resulting configuration includes `effect` -/
@[scoped grind .]
theorem mtr_valid_effect (q q' : State) (c c' : Nat) (μs : List Label) :
  ocflts.toFLTS.mtr (some (q, c)) μs = some (q', c') → c' = c + (ocflts.effect q μs) := by
  intro validrun
  induction μs using List.reverseRecOn generalizing q' c' with
  | nil => simp at * ; grind
  | append_singleton head tail ih =>
    simp only [FLTS.mtr_concat_eq] at validrun
    grind

/-- In a valid run, the overall effect cannot be lower than the initial counter value -/
@[scoped grind .]
theorem effect_bound (q q' : State) (c c' : Nat) (μs : List Label) :
  ocflts.toFLTS.mtr (some (q, c)) μs = some (q', c') → (ocflts.effect q μs) ≥ -c := by
  have := ocflts.mtr_valid_effect
  grind

/-- A greater initial counter value cannot limit the validity of runs -/
@[scoped grind .]
theorem monotonicity (q q' : State) (c c' : Nat) (μs : List Label) :
  ocflts.toFLTS.mtr (some (q, c)) μs = some (q', c') →
  ∀ C ≥ c, ocflts.toFLTS.mtr (some (q, C)) μs = some (q', c' + (C - c)) := by
    intro validrun C Cq
    induction μs generalizing q c C with
    | nil => simp only [FLTS.mtr_nil_eq, Option.some.injEq, Prod.mk.injEq, ge_iff_le] at * ; grind
    | cons head tail ih =>
      have cons_run_c :
        ∀ c, ocflts.toFLTS.mtr (some (q, c)) (head :: tail) =
        ocflts.toFLTS.mtr (ocflts.toFLTS.tr (some (q, c)) head) tail := by intro _ ; rfl
      have validhead : ∃ q1 c1, ocflts.toFLTS.tr (some (q, c)) head = some (q1, c1) := by
        grind [cons_run_c c, ocflts.out_some_in_some validrun, ocflts.in_none_out_none]
      choose q1 c1 validhead using validhead
      specialize ih q1 c1
      grind

end OneCounterFLTS
end Cslib
