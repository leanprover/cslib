/-
Copyright (c) 2026 Chris Anto Fröschl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Anto Fröschl
-/
module

public import Cslib.Init
public import Mathlib.Algebra.Field.Defs
public import Mathlib.FieldTheory.Finite.Basic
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
  unfold ParamData.c c
  intro h_contra
  have hs_sq_eq_neg_two : D.s ^ 2 = -2 := by grind
  have hs_sq_ne_neg_two := s_sq_ne_neg_two D
  contradiction

/-- `c + 1 ≠ 0`, since `c ≠ -1`. -/
lemma c_add_one_ne_zero [IsRegularParam D.s] : D.c + 1 ≠ 0 := by
  intro h_contra
  have hc_ne_neg_one := c_ne_neg_one D
  rw [← add_left_inj (-1)] at h_contra
  ring_nf at h_contra
  contradiction

/-- `c (c - 1) (c + 1) ≠ 0`, as required in [Bernstein2013a], Theorem 1. -/
lemma c_mul_sub_one_mul_add_one_ne_zero [Fintype F]
    [IsNonzeroParam D.s] [IsRegularParam D.s] [IsCardThreeModFour F] :
    D.c * (D.c - 1) * (D.c + 1) ≠ 0 := by
  unfold ParamData.c c
  apply mul_ne_zero
  · apply mul_ne_zero (c_ne_zero D) (c_sub_one_ne_zero D)
  · exact c_add_one_ne_zero D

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
  intro h_contra
  change D.c + 1 / D.c = 0 at h_contra
  have hcneg : D.c = -1 / D.c := by
    rwa [← add_left_inj (1 / D.c), neg_div, neg_add_cancel (1 / D.c)]
  have hcpow : D.c ^ 2 = -1 := by
    calc
      D.c ^ 2 = -1 / D.c * D.c := by
        rwa [← div_left_inj₀ (c_ne_zero D), pow_two, mul_div_assoc, div_self (c_ne_zero D),
          mul_one, mul_div_assoc, div_self (c_ne_zero D), mul_one]
      _ = -1 := by
        nth_rw 1 [← neg_one_mul 1]
        ring_nf
        rw [mul_inv_cancel₀ (c_ne_zero D)]
  have hsq : IsSquare (-1 : F) := by
    rw [← hcpow, pow_two]
    exact IsSquare.mul_self D.c
  exact not_isSquare_neg_one hsq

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
  rw [isSquare_iff_exists_mul_self D.d]
  change ¬∃ w, (-((2 / D.s ^ 2) + 1) ^ 2 / ((2 / D.s ^ 2) - 1) ^ 2) = w * w
  rintro ⟨w, hw⟩
  have hdivd : (2 / D.s ^ 2 - 1) ^ 2 ≠ 0 := by grind [s_sq_ne_pm_two]
  have hdivs : (2 / D.s ^ 2 + 1) ^ 2 ≠ 0 := by grind [s_sq_ne_pm_two]
  have heq : w ^ 2 * ((2 / D.s ^ 2) - 1) ^ 2 / ((2 / D.s ^ 2) + 1) ^ 2 = -1 := by
    rw [pow_two, ← hw, mul_div_assoc, div_mul_div_comm, mul_comm, ← div_mul_div_comm,
      div_self hdivd, neg_eq_neg_one_mul, mul_div_assoc, div_self hdivs]
    ring
  have hsq : IsSquare (-1 : F) := by
    rw [← heq]
    have hw_sq : IsSquare (w ^ 2) := by
      rw [pow_two]
      exact IsSquare.mul_self w
    have hdiv_sq : IsSquare (((2 / D.s ^ 2) - 1) ^ 2 / ((2 / D.s ^ 2) + 1) ^ 2) := by
      apply IsSquare.div
      · rw [pow_two]
        exact IsSquare.mul_self (2 / D.s ^ 2 - 1)
      · rw [pow_two]
        exact IsSquare.mul_self (2 / D.s ^ 2 + 1)
    rw [mul_div_assoc]
    exact hw_sq.mul hdiv_sq
  exact not_isSquare_neg_one hsq

end d

end Cslib.Crypto.Systems.Elligator.Elligator1.CurveParameters
