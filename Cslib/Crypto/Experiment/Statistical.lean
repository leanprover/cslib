/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

public import Cslib.Crypto.Experiment
public import Cslib.Probability.StatisticalDistance

/-!
# Statistical security and Boolean experiments

For Boolean experiments, distinguishing advantage is exactly statistical distance. A randomized
test cannot increase this distance, even on an infinite sample type. Consequently statistically
indistinguishable ensembles are secure against every family of tests, with no efficiency assumption.
-/

@[expose] public section

namespace Cslib.Crypto

open Probability.PMF
open scoped NNReal

/-- The absolute difference of success probabilities is precisely statistical distance
for Boolean experiments. -/
theorem Experiment.advantage_eq_nnDist (game1 game2 : Experiment) :
    advantage game1 game2 = nnDist game1 game2 := by
  have hfalse (p : PMF Bool) : (p false).toReal = 1 - (p true).toReal := by
    rw [← sum_toReal p, Fintype.sum_bool, add_sub_cancel_left]
  apply NNReal.eq
  rw [coe_advantage, coe_nnDist, dist_eq, Fintype.sum_bool]
  simp only [succProbability, ENNReal.coe_toNNReal_eq_toReal]
  rw [hfalse, hfalse, sub_sub_sub_cancel_left, abs_sub_comm (game2 true).toReal,
    add_self_div_two]

/-- No randomized Boolean test distinguishes better than the statistical distance. -/
theorem Experiment.advantage_bind_le_nnDist {α : Type*} (p q : PMF α) (test : α → Experiment) :
    advantage (p.bind test) (q.bind test) ≤ nnDist p q :=
  (advantage_eq_nnDist _ _).trans_le (nnDist_bind_le p q test)

/-- A statistical-closeness bound is an advantage bound for every randomized test. -/
theorem Experiment.advantage_le_of_statisticallyClose {α : Type*} {p q : PMF α} {ε : ℝ≥0}
    (h : StatisticallyClose p q ε) (test : α → Experiment) :
    advantage (p.bind test) (q.bind test) ≤ ε :=
  (advantage_bind_le_nnDist p q test).trans (by rw [← NNReal.coe_le_coe, coe_nnDist]; exact h)

/-- Two discrete ensembles are statistically indistinguishable when their statistical distance
is negligible. Neither their ambient type nor their supports need be finite. -/
def StatisticallyIndistinguishable {α : ℕ → Type*} (X Y : ∀ n, PMF (α n)) : Prop :=
  Negligible (fun n => nnDist (X n) (Y n))

namespace StatisticallyIndistinguishable

variable {α β : ℕ → Type*} {X Y Z : ∀ n, PMF (α n)}

/-- An ensemble is statistically indistinguishable from itself. -/
theorem refl (X : ∀ n, PMF (α n)) : StatisticallyIndistinguishable X X := by
  simp [StatisticallyIndistinguishable]

/-- Statistical indistinguishability is symmetric. -/
theorem symm (h : StatisticallyIndistinguishable X Y) : StatisticallyIndistinguishable Y X := by
  simpa [StatisticallyIndistinguishable, nnDist_comm] using h

/-- Statistical errors add across a game hop. -/
theorem trans (hXY : StatisticallyIndistinguishable X Y)
    (hYZ : StatisticallyIndistinguishable Y Z) : StatisticallyIndistinguishable X Z :=
  negligible_of_le (hXY.add hYZ) fun _ => nnDist_triangle _ _ _

/-- Arbitrary randomized postprocessing preserves statistical indistinguishability. -/
theorem bind (h : StatisticallyIndistinguishable X Y) (kernel : ∀ n, α n → PMF (β n)) :
    StatisticallyIndistinguishable (fun n => (X n).bind (kernel n))
      (fun n => (Y n).bind (kernel n)) :=
  negligible_of_le h fun _ => nnDist_bind_le _ _ _

/-- Deterministic postprocessing preserves statistical indistinguishability. -/
theorem map (h : StatisticallyIndistinguishable X Y) (f : ∀ n, α n → β n) :
    StatisticallyIndistinguishable (fun n => (X n).map (f n)) (fun n => (Y n).map (f n)) :=
  negligible_of_le h fun _ => nnDist_map_le _ _ _

/-- Statistical indistinguishability implies indistinguishability for any chosen class of
tests. The test may depend arbitrarily on the security parameter. -/
theorem indistinguishable (h : StatisticallyIndistinguishable X Y) {Adversary : Type*}
    (test : Adversary → (n : ℕ) → α n → Experiment) (Admissible : Adversary → Prop) :
    Experiment.Indistinguishable (fun adversary n => (X n).bind (test adversary n))
      (fun adversary n => (Y n).bind (test adversary n)) Admissible := fun _ _ =>
  negligible_of_le h fun _ => Experiment.advantage_bind_le_nnDist _ _ _

end StatisticallyIndistinguishable
end Cslib.Crypto
