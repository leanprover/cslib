/-
Copyright (c) 2026 Coleman Maher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Coleman Maher
-/

import Cslib.Computability.QueryComplexity.Huang
import Mathlib.Tactic.NormNum

/-! # Tests for Boolean Fourier analysis and Huang's Sensitivity Theorem -/

namespace CslibTests.HuangSensitivity

open Cslib Cslib.BitString Cslib.QueryComplexity

/-- `A_3² = 3 • I` on the 3-dimensional hypercube. -/
example : huangMatrix 3 * huangMatrix 3 = (3 : ℝ) • 1 :=
  huangMatrix_sq 3

/-- Every 9-vertex induced subgraph of the 4-cube contains a vertex of induced degree at least 2. -/
example {H : Finset (BitString 4)} (hH : 9 ≤ H.card) :
    ∃ x ∈ H, 2 ≤ (hypercubeNeighbors H x).card := by
  obtain ⟨x, hxH, hdeg⟩ := huang_induced_subgraph (H := H) (by omega)
  refine ⟨x, hxH, ?_⟩
  by_contra hlt
  have hle : (hypercubeNeighbors H x).card ≤ 1 := by omega
  have hsq : (hypercubeNeighbors H x).card ^ 2 ≤ 1 := by nlinarith
  omega

/-- The 4-bit read-once formula `AND₂(OR₂(x₀, x₁), OR₂(x₂, x₃))`. -/
def andOr4 : BooleanFunction 4 := fun x => (x 0 || x 1) && (x 2 || x 3)

/-- Exact tightness of Huang's Sensitivity Theorem: `andOr4` has `s(f) = 2` and
`fourierDegree f = 4 = s(f)²`. -/
example : sensitivity andOr4 = 2 ∧ fourierDegree andOr4 = 4 := by
  have hsens : sensitivity andOr4 = 2 := by decide
  refine ⟨hsens, le_antisymm (fourierDegree_le_card andOr4) ?_⟩
  have hcoeff : fourierCoeff (fun x => pmOne (andOr4 x)) Finset.univ ≠ 0 := by
    unfold fourierCoeff
    let isPos (x : BitString 4) : Bool :=
      xor (andOr4 x) (decide ((Finset.univ.filter fun i : Fin 4 => x i = true).card % 2 = 1)) ==
        false
    have hterm (x : BitString 4) :
        pmOne (andOr4 x) * chi Finset.univ x = if isPos x then (1 : ℝ) else -1 := by
      rw [chi_univ_eq_neg_one_pow]
      set k := (Finset.univ.filter fun i : Fin 4 => x i = true).card
      rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hmod : k % 2 = 0 := by omega
        have hp : (-1 : ℝ) ^ k = 1 := by rw [hm, ← two_mul, pow_mul]; norm_num
        have his : isPos x = !(andOr4 x) := by simp [isPos, k, hmod]
        rw [hp, his]
        cases andOr4 x <;> simp [pmOne]
      · have hmod : k % 2 = 1 := by omega
        have hp : (-1 : ℝ) ^ k = -1 := by rw [hm, pow_succ, pow_mul]; norm_num
        have his : isPos x = andOr4 x := by simp [isPos, k, hmod]
        rw [hp, his]
        cases andOr4 x <;> simp [pmOne]
    have hsum : ∑ x : BitString 4, pmOne (andOr4 x) * chi Finset.univ x = -2 := by
      simp_rw [hterm]
      rw [Finset.sum_ite]
      have hP : (Finset.univ.filter fun x : BitString 4 => isPos x = true).card = 7 := by decide
      have hN : (Finset.univ.filter fun x : BitString 4 => ¬isPos x = true).card = 9 := by decide
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg, hP, hN]
      norm_num
    rw [hsum]
    norm_num
  simpa using card_le_fourierDegree hcoeff

/-- General instantiations of Huang's theorem and Boolean Fourier inequalities. -/
example {n : ℕ} (f : BooleanFunction n) :
    variance f ≤ totalInfluence f ∧
    totalInfluence f ≤ (sensitivity f : ℝ) ∧
    totalInfluence f ≤ (fourierDegree f : ℝ) ∧
    Real.sqrt (fourierDegree f) ≤ (sensitivity f : ℝ) ∧
    fourierDegree f ≤ sensitivity f ^ 2 :=
  ⟨variance_le_totalInfluence f,
   totalInfluence_le_sensitivity f,
   totalInfluence_le_fourierDegree f,
   sqrt_fourierDegree_le_sensitivity f,
   fourierDegree_le_sensitivity_sq f⟩

end CslibTests.HuangSensitivity
