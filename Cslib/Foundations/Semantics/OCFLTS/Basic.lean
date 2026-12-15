/-
Copyright (c) 2026 Ido Ram & Roi Tiefenbrunn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ido Ram & Roi Tiefenbrunn
-/

module

public import Cslib.Init

/-! # One Counter Functional Labelled Transition System (OCFLTS)

A One Counter Functional Labelled Transition System is an extension of `FLTS` where the transition function also provides updates to a counter.

This is a generalisation of Deterministic One Counter Nets (DOCN).

## Motivation
One Counter Nets is a model extending upon finite automata where configurations are objects within State × Nat, where that natural number is the `counter` of the run.
Along the run, the counter is updated according to the update value provided by the transition function. A run is killed when a counter becomes negative.
-/

@[expose] public section

namespace Cslib

/--
A One Counter Functional Labelled Transition System (`OCFLTS`) for a type of states (`State`) and a type of
transition labels (`Label`) consists of a labelled transition function (`tr`). Update values can either increment (+1), decrement (-1) or leave the counter unchanged (0).
-/

structure OCFLTS (State Label : Type*) where
  /-- The transition function. -/
  tr : State → Label → State × ({-1, 0, 1} : Set ℤ)

namespace OCFLTS

variable {State Label : Type*} {ocflts : OCFLTS State Label}

/-- One counter configuration transition function.

Implementation note: The motivation to use Option (State × ℤ) is that we can safely represent a valid configuration as some (s,c) where c ≥ 0, so that after a step, we either reach a new valid configuration or an invalid configuration which kills the run (none).
-/

@[scoped grind =]
def octr (oqc : Option (State × ℤ)) (μ : Label) : Option (State×ℤ) :=
    match oqc with
    | none => none
    | some (q, c) =>
      let (p, u) := ocflts.tr q μ
      let c' := c + u
      if c' < 0 then none
      else some (p, c')

/-- Extended configuration transition function. -/

@[scoped grind =]
def mtr (oqc : Option (State × ℤ)) (μs : List Label) : Option (State×ℤ) :=
  μs.foldl ocflts.octr (
    match oqc with
    | none => none
    | some qc => if qc.2 < 0 then none else some qc
  )

@[simp, scoped grind =]
theorem mtr_nil_eq {s : State} : ∀ c ≥ (0 : ℤ) , ocflts.mtr (some (s, c)) [] = some (s, c) := by intro _ _ ; grind

@[simp, scoped grind =]
theorem mtr_concat_eq {oqc : Option (State×ℤ)} {μs : List Label} {μ : Label} :
    ocflts.mtr oqc (μs ++ [μ]) = ocflts.octr (ocflts.mtr oqc μs) μ := by cases oqc <;> grind

@[simp, scoped grind =]
theorem mtr_none_is_none {μs : List Label} :
    ocflts.mtr none μs = none := by
      induction μs using List.reverseRecOn with
      | nil => trivial
      | append_singleton head tail ih => grind

@[simp, scoped grind .]
theorem mtr_some_is_nonneg {μs : List Label} :
    ocflts.mtr (some (q, c)) μs = some (q', c') → c' ≥ 0 ∧ c ≥ 0 := by
      induction μs using List.reverseRecOn generalizing q' c' with
      | nil => intro ; grind
      | append_singleton head tail ih =>
        intro h 
        have conc := @mtr_concat_eq _ _ ocflts (some (q,c)) head tail
        rw [h] at conc
        cases htr : mtr (some (q, c)) head with
        | none => rw [htr] at conc ; grind
        | some qc => grind

theorem mtr_append_eq {oqc : Option (State×ℤ)} {μs1 μs2 : List Label} :
    ocflts.mtr oqc (μs1 ++ μs2) = ocflts.mtr (ocflts.mtr oqc μs1) μs2 := by
    cases oqc with
    | none => grind
    | some qc =>
      cases h : mtr (some qc) μs1 with
      | none => grind
      | some val =>
        simp [mtr] 
        have : val.2 ≥ 0 := (@mtr_some_is_nonneg _ _ _ qc.1 qc.2 val.1 val.2 μs1 h).1
        grind

end OCFLTS
end Cslib
