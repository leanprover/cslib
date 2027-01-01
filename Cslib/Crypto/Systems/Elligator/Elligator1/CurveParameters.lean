/-
Copyright (c) 2026 Chris Anto Fröschl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Anto Fröschl
-/
module

public import Cslib.Init
public import Mathlib.Algebra.Field.Defs
public import Mathlib.FieldTheory.Finite.Basic
public import Cslib.Crypto.Systems.Elligator.FiniteFieldBasic

/-!
# Curve parameters

The Elligator 1 parameter `s`, the parameters `c`, `r`, `d` derived from it, and the facts about
them stated in Theorem 1 of [Bernstein2013a].

The parameter `s` is bundled into the structure `ParamData`, so that `c`, `r`, `d` and their lemmas
are available by dot notation, such as `D.c` and `D.c_ne_zero`. The hypotheses on `s` and on the
field are classes, so a statement lists only the ones it needs.

## Main results

* `ParamData`: the curve parameter `s`, bundled.
* `c`, `r`, `d`: the curve parameters of [Bernstein2013a], Section 3.2, Theorem 1.
* `c_mul_sub_one_mul_add_one_ne_zero`: `c(c - 1)(c + 1) ≠ 0`.
* `r_ne_zero`: `r ≠ 0`.
* `not_isSquare_d`: `d` is not a square.

## References

See [Bernstein2013a], Section 3.2, Theorem 1.
-/

@[expose] public section

namespace Cslib.Crypto.Systems.Elligator.Elligator1

open Cslib.Crypto.Systems.Elligator.FiniteFieldBasic

/-- The curve parameter `s` satisfies `s ^ 2 ≠ ± 2`. -/
class IsRegularParam {F : Type*} [Field F] (s : F) : Prop where
  /-- The parameter `s` satisfies `(s ^ 2 - 2) * (s ^ 2 + 2) ≠ 0`. -/
  s_sq_ne_pm_two : (s ^ 2 - 2) * (s ^ 2 + 2) ≠ 0

export IsRegularParam (s_sq_ne_pm_two)

/-- The curve parameter `s` of Theorem 1, bundled.

No hypotheses: the quantities `c`, `r`, `d` are defined for every `s`. -/
structure ParamData (F : Type*) [Field F] where
  /-- The Elligator 1 curve parameter. -/
  s : F

namespace ParamData

variable {F : Type*} [Field F] (D : ParamData F)

section s

/-- `s ^ 2 ≠ 2` for a regular parameter `s`. -/
lemma s_sq_ne_two [IsRegularParam D.s] :
    D.s ^ 2 ≠ 2 :=
  sub_ne_zero.mp (left_ne_zero_of_mul s_sq_ne_pm_two)

/-- `s ^ 2 ≠ -2` for a regular parameter `s`. -/
lemma s_sq_ne_neg_two [IsRegularParam D.s] :
    D.s ^ 2 ≠ -2 :=
  fun h => right_ne_zero_of_mul s_sq_ne_pm_two (add_eq_zero_iff_eq_neg.mpr h)

end s

section c

/-- The parameter `c = 2 / s ^ 2` of [Bernstein2013a], Theorem 1. -/
def c : F := 2 / D.s ^ 2

/-- `c ≠ 0` for a nonzero parameter `s`. -/
lemma c_ne_zero [NeZero (2 : F)] [NeZero D.s] : D.c ≠ 0 := by
  unfold c
  exact div_ne_zero two_ne_zero (pow_ne_zero 2 (NeZero.ne D.s))

/-- `c ≠ 1`, since `s ^ 2 ≠ 2`. -/
lemma c_ne_one [IsRegularParam D.s] : D.c ≠ 1 := by
  unfold c
  exact div_ne_one_of_ne D.s_sq_ne_two.symm

/-- `c - 1 ≠ 0`, since `c ≠ 1`. -/
lemma c_sub_one_ne_zero [IsRegularParam D.s] : D.c - 1 ≠ 0 :=
  sub_ne_zero.mpr D.c_ne_one

/-- `c ≠ -1`, since `s ^ 2 ≠ -2`. -/
lemma c_ne_neg_one [IsRegularParam D.s] : D.c ≠ -1 := by
  intro h
  have hs : D.s ^ 2 = -2 := by
    unfold c at h
    grind
  exact D.s_sq_ne_neg_two hs

/-- `c + 1 ≠ 0`, since `c ≠ -1`. -/
lemma c_add_one_ne_zero [IsRegularParam D.s] : D.c + 1 ≠ 0 :=
  fun h => D.c_ne_neg_one (add_eq_zero_iff_eq_neg.mp h)

/-- `c (c - 1) (c + 1) ≠ 0`, as required in [Bernstein2013a], Theorem 1. -/
lemma c_mul_sub_one_mul_add_one_ne_zero [NeZero (2 : F)] [NeZero D.s] [IsRegularParam D.s] :
    D.c * (D.c - 1) * (D.c + 1) ≠ 0 :=
  mul_ne_zero (mul_ne_zero D.c_ne_zero D.c_sub_one_ne_zero) D.c_add_one_ne_zero

end c

variable [Fintype F]

section r

/-- The parameter `r = c + 1 / c` of [Bernstein2013a], Theorem 1. -/
def r : F := D.c + 1 / D.c

/-- `r ≠ 0`: otherwise `c ^ 2 = -1`, but `-1` is not a square. -/
lemma r_ne_zero [NeZero D.s] [IsCardThreeModFour F] :
    D.r ≠ 0 := by
  intro h
  have hcneg : D.c = -1 / D.c := by
    unfold r at h
    rw [neg_div]
    exact eq_neg_of_add_eq_zero_left h
  have hcsq : D.c ^ 2 = -1 :=
    calc D.c ^ 2 = -1 / D.c * D.c := by rw [← hcneg, sq]
      _ = -1 := div_mul_cancel₀ _ D.c_ne_zero
  exact not_isSquare_neg_one ⟨D.c, by rw [← hcsq, sq]⟩

end r

section d

/-- The Edwards curve coefficient `d = -(c + 1) ^ 2 / (c - 1) ^ 2` of [Bernstein2013a],
Theorem 1. -/
def d : F := -(D.c + 1) ^ 2 / (D.c - 1) ^ 2

/-- `d` is not a square, as required in [Bernstein2013a], Theorem 1. -/
lemma not_isSquare_d [IsRegularParam D.s] [IsCardThreeModFour F] : ¬IsSquare D.d := by
  intro hd
  have hneg : (-1 : F) = D.d * ((D.c - 1) / (D.c + 1)) ^ 2 := by
    unfold d
    field_simp [D.c_sub_one_ne_zero, D.c_add_one_ne_zero]
  exact not_isSquare_neg_one (by rw [hneg]; exact hd.mul (IsSquare.sq _))

end d

end ParamData

end Cslib.Crypto.Systems.Elligator.Elligator1
