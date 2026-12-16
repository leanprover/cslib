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
public import Cslib.Crypto.Systems.Elligator.Context

/-!
# Curve parameters

The parameters `c`, `r`, `d` derived from the Elligator 1 parameter `s`, and the facts about them
stated in Theorem 1 of [Bernstein2013a].

## Main results

* `c`, `r`, `d`: the curve parameters of [Bernstein2013a], Section 3.2, Theorem 1.
* `c_mul_sub_one_mul_add_one_ne_zero`: `c(c - 1)(c + 1) ≠ 0`.
* `r_ne_zero`: `r ≠ 0`.
* `not_isSquare_d`: `d` is not a square.

## References

See [Bernstein2013a], Section 3.2, Theorem 1.
-/

@[expose] public section

namespace Cslib.Crypto.Systems.Elligator.Elligator1.CurveParameters

variable {F : Type*} [Field F]

open Cslib.Crypto.Systems.Elligator.FiniteFieldBasic

variable (D : ParamData F)

section s

/-- `s ^ 2 ≠ 2` for a regular parameter `s`. -/
lemma s_sq_ne_two [IsRegularParam D.s] :
    D.s ^ 2 ≠ 2 :=
  sub_ne_zero.mp (left_ne_zero_of_mul s_sq_ne_pm_two)

/-- `s ^ 2 ≠ -2` for a regular parameter `s`. -/
lemma s_sq_ne_neg_two [IsRegularParam D.s] :
    D.s ^ 2 ≠ -2 := by
  have hright_ne_zero_of_mul : D.s ^ 2 + 2 ≠ 0 := right_ne_zero_of_mul s_sq_ne_pm_two
  rwa [ne_eq, add_eq_zero_iff_eq_neg] at hright_ne_zero_of_mul

end s

section c

/-- The parameter `c = 2 / s ^ 2` of [Bernstein2013a], Theorem 1. -/
def c (s : F) : F := 2 / s ^ 2

/-- `c` of the bundled parameter `D.s`. -/
def _root_.Cslib.Crypto.Systems.Elligator.ParamData.c (D : ParamData F) : F := CurveParameters.c D.s

/-- `c ≠ 0` for a nonzero parameter `s`. -/
lemma c_ne_zero [Fintype F] [IsNonzeroParam D.s] [IsCardThreeModFour F] :
    D.c ≠ 0 := by
  unfold ParamData.c c
  exact div_ne_zero two_ne_zero (pow_ne_zero 2 s_ne_zero)

/-- `c ≠ 1`, since `s ^ 2 ≠ 2`. -/
lemma c_ne_one [IsRegularParam D.s] : D.c ≠ 1 := by
  unfold ParamData.c c
  exact div_ne_one_of_ne (s_sq_ne_two D).symm

/-- `c - 1 ≠ 0`, since `c ≠ 1`. -/
lemma c_sub_one_ne_zero [IsRegularParam D.s] : D.c - 1 ≠ 0 :=
  sub_ne_zero.2 (c_ne_one D)

/-- `c ≠ -1`, since `s ^ 2 ≠ -2`. -/
lemma c_ne_neg_one [IsRegularParam D.s] : D.c ≠ -1 := by
  intro h
  have hs : D.s ^ 2 = -2 := by
    unfold ParamData.c c at h
    grind
  exact s_sq_ne_neg_two D hs

/-- `c + 1 ≠ 0`, since `c ≠ -1`. -/
lemma c_add_one_ne_zero [IsRegularParam D.s] : D.c + 1 ≠ 0 :=
  fun h => c_ne_neg_one D (add_eq_zero_iff_eq_neg.mp h)

/-- `c (c - 1) (c + 1) ≠ 0`, as required in [Bernstein2013a], Theorem 1. -/
lemma c_mul_sub_one_mul_add_one_ne_zero [Fintype F]
    [IsNonzeroParam D.s] [IsRegularParam D.s] [IsCardThreeModFour F] :
    D.c * (D.c - 1) * (D.c + 1) ≠ 0 :=
  mul_ne_zero (mul_ne_zero (c_ne_zero D) (c_sub_one_ne_zero D)) (c_add_one_ne_zero D)

end c

variable [Fintype F]

section r

/-- The parameter `r = c + 1 / c` of [Bernstein2013a], Theorem 1. -/
def r (s : F) : F :=
  let c := c s
  c + 1 / c

/-- `r` of the bundled parameter `D.s`. -/
def _root_.Cslib.Crypto.Systems.Elligator.ParamData.r (D : ParamData F) : F := CurveParameters.r D.s

/-- `r ≠ 0`: otherwise `c ^ 2 = -1`, but `-1` is not a square. -/
lemma r_ne_zero [IsNonzeroParam D.s] [IsCardThreeModFour F] :
    D.r ≠ 0 := by
  intro h
  have hc := c_ne_zero D
  have hcneg : D.c = -1 / D.c := by
    change D.c + 1 / D.c = 0 at h
    rw [neg_div]
    exact eq_neg_of_add_eq_zero_left h
  have hcsq : D.c ^ 2 = -1 :=
    calc D.c ^ 2 = -1 / D.c * D.c := by rw [← hcneg, sq]
      _ = -1 := div_mul_cancel₀ _ hc
  exact not_isSquare_neg_one ⟨D.c, by rw [← hcsq, sq]⟩

end r

section d

/-- The Edwards curve coefficient `d = -(c + 1) ^ 2 / (c - 1) ^ 2` of [Bernstein2013a],
Theorem 1. -/
def d (s : F) : F :=
  let c := c s;
  -(c + 1) ^ 2 / (c - 1) ^ 2

/-- `d` of the bundled parameter `D.s`. -/
def _root_.Cslib.Crypto.Systems.Elligator.ParamData.d (D : ParamData F) : F := CurveParameters.d D.s

/-- `d` is not a square, as required in [Bernstein2013a], Theorem 1. -/
lemma not_isSquare_d [IsRegularParam D.s] [IsCardThreeModFour F] : ¬IsSquare D.d := by
  intro hd
  have hneg : (-1 : F) = D.d * ((D.c - 1) / (D.c + 1)) ^ 2 := by
    change (-1 : F) = -(D.c + 1) ^ 2 / (D.c - 1) ^ 2 * ((D.c - 1) / (D.c + 1)) ^ 2
    field_simp [c_sub_one_ne_zero D, c_add_one_ne_zero D]
  exact not_isSquare_neg_one (by rw [hneg]; exact hd.mul (IsSquare.sq _))

end d

end Cslib.Crypto.Systems.Elligator.Elligator1.CurveParameters
