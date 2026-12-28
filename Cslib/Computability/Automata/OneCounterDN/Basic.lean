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
public import Cslib.Computability.Automata.Acceptors.Acceptor

/-!
# One Counter Deterministic Net (OneCounterDN)

A One Counter Deterministic Net is an extension of `DA` where
the transition function also provides updates to a counter.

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
open Cslib.Automata

/--
A One Counter Deterministic Net (OneCounterDN) for a type of states (`State`)
and a type of transition Symbols (`Symbol`) consists of a labeled transition function (`tr`).
Update values can either increment (+1), decrement (-1) or leave the counter unchanged (0).
-/
structure OneCounterDN (State Symbol : Type*) where
  /-- The transition function. -/
  tr : State → Symbol → State × SignType
  /-- The initial state of the automaton. -/
  start : State

namespace OneCounterDN

variable {State Symbol : Type*}
/--
One Counter configuration transition function.
Implementation note: The motivation to use Option (State × Nat) is that we can safely represent
a valid configuration as some (s,c) where c ≥ 0, so that after a step,
we either reach a new valid configuration or an invalid configuration which kills the run (none).
-/
@[scoped grind =]
def toNatFLTS (ocdn : OneCounterDN State Symbol) : FLTS (Option (State × Nat)) Symbol where
  tr
    | none, _ => none
    | some (q, c), μ =>
      let (p, u) := ocdn.tr q μ
      let c' := (c : ℤ) + (u : ℤ)
      if 0 ≤ c' then some (p, c'.toNat) else none

/--
One Counter configuration transition function on integer count.
This 'allows' for invalid runs.
-/
@[scoped grind =]
def toIntFLTS (ocdn : OneCounterDN State Symbol) : FLTS (State × ℤ) Symbol where
  tr := fun (q, c) μ =>
    let (p, u) := ocdn.tr q μ
    let c' := c + u
    (p, c')

/--
The `reaching` of a list of Symbols is the resultant state reached as
a result of these Symbols on the initial state.
-/
@[scoped grind =]
def reaching (ocdn : OneCounterDN State Symbol) (q : State) (μs : List Symbol) : State :=
  (ocdn.toIntFLTS.mtr (q, 0) μs).1

/--
The `effect` of a list of Symbols is the overall change in the counter as
a result of these Symbols on the initial state. This change can be negative.
-/
@[scoped grind =]
def effect (ocdn : OneCounterDN State Symbol) (q : State) (μs : List Symbol) : ℤ :=
  (ocdn.toIntFLTS.mtr (q, 0) μs).2

variable {ocdn : OneCounterDN State Symbol}

@[scoped grind =]
theorem generalized_reaching_effect (c : ℤ) (q : State) (μs : List Symbol)
    : ocdn.toIntFLTS.mtr (q, c) μs = (ocdn.reaching q μs, ocdn.effect q μs + c) := by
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
    {ocq : Option (State × Nat)} {μs : List Symbol} (h : (ocdn.toNatFLTS.mtr ocq μs).isSome)
    : ocq.isSome := by
  have singlestep : ∀ ocq μ, (ocdn.toNatFLTS.tr ocq μ).isSome → ocq.isSome := by cases ocq <;> grind
  induction μs using List.reverseRecOn
    <;> grind [Option.isSome_iff_exists, FLTS.mtr_nil_eq, FLTS.mtr_concat_eq]

/-- For an invalid configuration, no run can recover into a valid configuration. -/
@[simp]
theorem in_none_out_none {μs : List Symbol} : ocdn.toNatFLTS.mtr none μs = none := by
  induction μs using List.reverseRecOn with
  | nil => simp only [FLTS.mtr_nil_eq]
  | append_singleton head tail ih =>
    simp only [FLTS.mtr_concat_eq, ih]
    grind

@[scoped grind =]
theorem concat_reaching (q : State) (μs1 μs2 : List Symbol)
    : ocdn.reaching q (μs1 ++ μs2) = ocdn.reaching (ocdn.reaching q μs1) μs2 := by
  simp only [reaching, FLTS.mtr_append_eq] at *
  grind

/-- Effect on the concatenation is the addition of the effects -/
@[scoped grind =]
theorem concat_effect (q : State) (μs1 μs2 : List Symbol)
    : ocdn.effect q (μs1 ++ μs2) = ocdn.effect q μs1 + ocdn.effect (ocdn.reaching q μs1) μs2 := by
  simp only [effect, FLTS.mtr_append_eq] at *
  grind

/-- Valid OneCounterDN.mtr resulting configuration includes `reaching` -/
@[scoped grind .]
theorem mtr_valid_reaching
    {q q' : State} {c c' : Nat} {μs : List Symbol}
    (h : ocdn.toNatFLTS.mtr (some (q, c)) μs = some (q', c'))
    : ocdn.reaching q μs = q' := by
  simp only [reaching]
  induction μs using List.reverseRecOn generalizing q' c' with
  | nil => simp only [FLTS.mtr_nil_eq] at *; grind
  | append_singleton head tail ih =>
    simp only [FLTS.mtr_concat_eq] at *
    grind

/-- Valid OneCounterDN.mtr resulting configuration includes `effect` -/
@[scoped grind .]
theorem mtr_valid_effect
    {q q' : State} {c c' : Nat} {μs : List Symbol}
    (h : ocdn.toNatFLTS.mtr (some (q, c)) μs = some (q', c'))
    : c' = c + (ocdn.effect q μs) := by
  simp only [effect]
  induction μs using List.reverseRecOn generalizing q' c' with
  | nil => simp at *; grind
  | append_singleton head tail ih =>
    simp only [FLTS.mtr_concat_eq] at *
    grind

/-- In a valid run, the overall effect cannot be lower than the initial counter value -/
@[scoped grind .]
theorem effect_bound
    {q : State} {c : Nat} {μs : List Symbol} (h : (ocdn.toNatFLTS.mtr (some (q, c)) μs).isSome)
    : -c ≤ (ocdn.effect q μs) := by
  obtain ⟨⟨q', c'⟩, h⟩ := Option.isSome_iff_exists.mp h
  have := mtr_valid_effect h
  omega

/-- A greater initial counter value cannot limit the validity of runs -/
@[scoped grind .]
theorem monotonicity
    {q q' : State} {c c' : Nat} {μs : List Symbol}
    (h : ocdn.toNatFLTS.mtr (some (q, c)) μs = some (q', c'))
    (d : Nat)
    : ocdn.toNatFLTS.mtr (some (q, c + d)) μs = some (q', c' + d) := by
  induction μs generalizing q c d with
  | nil => simp at *; grind
  | cons head tail ih =>
    have cons_run_c
        : ∀ c,
          ocdn.toNatFLTS.mtr (some (q, c)) (head :: tail)
            = ocdn.toNatFLTS.mtr (ocdn.toNatFLTS.tr (some (q, c)) head) tail := by
      intro _; rfl
    have validhead : ∃ q1 c1, ocdn.toNatFLTS.tr (some (q, c)) head = some (q1, c1) := by
      grind [cons_run_c c, ocdn.out_some_in_some, ocdn.in_none_out_none]
    choose q1 c1 validhead using validhead
    specialize @ih q1 c1
    grind

/-- A deterministic one counter net that accepts finite strings (lists of symbols). -/
structure FinAcc (State Symbol : Type*) extends OneCounterDN State Symbol where
  /-- The set of accepting states. -/
  accept : Set State

namespace FinAcc

/--
A `OneCounterDN.FinAcc` accepts a string if its
multistep transition function maps the configuration
of the start state and a counter of 0 and the string
to a valid configuration with an accepting state.
-/
@[simp, scoped grind =]
instance : Acceptor (OneCounterDN.FinAcc State Symbol) Symbol where
  Accepts (a : OneCounterDN.FinAcc State Symbol) (xs : List Symbol) :=
    let result := a.toNatFLTS.mtr (Option.some (a.start, 0)) xs
    match result with
    | none => False
    | some (q, _) => q ∈ a.accept

@[scoped grind .]
theorem accepts_valid
    (docn : OneCounterDN.FinAcc State Symbol) (w : List Symbol) (wacc : Acceptor.Accepts docn w)
    : (docn.toNatFLTS.mtr (some (docn.start, 0)) w).isSome := by
  simp only [Acceptor.Accepts] at wacc
  cases wrun : docn.toNatFLTS.mtr (some (docn.start, 0)) w with
  | none => simp [wrun] at wacc
  | some qc => trivial

end FinAcc
end OneCounterDN

end Cslib
