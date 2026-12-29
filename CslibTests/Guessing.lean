/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import Cslib.Crypto.Experiment
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Guessing an independent uniform bit string

Even an unrestricted randomized adversary succeeds with probability exactly `2⁻ⁿ`.
Sampling the guess before the secret makes independence explicit.
-/

namespace CslibTests.Guessing

open Cslib.Crypto Cslib.Probability.PMF
open scoped NNReal

/-- Draw a guess, then check it against a fresh uniform secret. -/
noncomputable def guess {n : ℕ} (adversary : PMF (Fin n → Bool)) : Experiment :=
  adversary.bind fun g => (uniformOfFintype (Fin n → Bool)).map fun s => decide (s = g)

/-- Every fixed guess matches exactly one of the `2 ^ n` equally likely strings. -/
theorem succProbability_guess {n : ℕ} (adversary : PMF (Fin n → Bool)) :
    Experiment.succProbability (guess adversary) = ((2 : ℝ≥0) ^ n)⁻¹ := by
  have fixed (g : Fin n → Bool) :
      ((uniformOfFintype (Fin n → Bool)).map fun s => decide (s = g)) true =
        ((uniformOfFintype (Fin n → Bool)) g) := by
    simp [PMF.map_apply]
  apply NNReal.eq
  simp only [Experiment.succProbability, guess, ENNReal.coe_toNNReal_eq_toReal,
    bind_apply_toReal, fixed, uniformOfFintype_apply]
  rw [← Finset.sum_mul, sum_toReal]
  simp

/-- Comparing with certain failure converts the success bound into indistinguishability. -/
example : Experiment.Indistinguishable
    (fun (A : ∀ n, PMF (Fin n → Bool)) n => guess (A n))
    (fun _ _ => PMF.pure false) (fun _ => True) := by
  intro A _
  simp only [Experiment.advantage_pure_false, succProbability_guess]
  intro k
  apply NNReal.tendsto_coe.mp
  simpa [div_eq_mul_inv] using
    tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1 : ℝ) < 2)

end CslibTests.Guessing
