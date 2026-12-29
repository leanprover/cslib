/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

public import Cslib.Crypto.Negligible
public import Cslib.Probability.PMF

/-!
# Security of Boolean experiments

An `Experiment` is the distribution of a security experiment's Boolean output for a fixed
adversary and security parameter. It is independent of the language used to write the experiment.
The adversary's distinguishing advantage is the absolute difference between its probabilities
of returning `true` in the two experiments ([BonehShoup2023], Section 3.1). Comparing an experiment
with certain failure recovers its success probability. Comparing it with a fair coin measures
prediction bias (`guessingAdvantage`). All three quantities have type `ℝ≥0`.

Families of games indexed by a natural-number security parameter are indistinguishable for a
class of adversaries when every admissible adversary has negligible advantage. Adversaries are
whole objects, which may themselves be families of tests, and the game at each parameter is
obtained from the adversary. Finite cryptographic primitives instantiate these definitions
directly, and computational definitions over infinite sample spaces can reuse them.

`IndistinguishableUpTo` bounds every admissible adversary by the same function. Setting
the bound to zero expresses perfect indistinguishability. With `Indistinguishable`, the
negligible bound may depend on the adversary. To quantify over every adversary, use
`fun _ => True`. The guessing example in `CslibTests.Guessing` proves a common bound
of `2⁻ⁿ` for every distribution of guesses independent of a uniform secret.
-/

@[expose] public section

namespace Cslib.Crypto

open scoped NNReal

/-- The Boolean output distribution of a security experiment for a fixed adversary and
security parameter. -/
abbrev Experiment := PMF Bool

namespace Experiment

/-- The probability that an experiment succeeds, that is, outputs `true`. -/
noncomputable abbrev succProbability (game : Experiment) : ℝ≥0 := (game true).toNNReal

/-- The probability that an experiment fails, that is, outputs `false`. -/
noncomputable abbrev failProbability (game : Experiment) : ℝ≥0 := (game false).toNNReal

/-- Success probability is at most one. -/
theorem succProbability_le_one (game : Experiment) : succProbability game ≤ 1 := by
  simpa using ENNReal.toNNReal_mono ENNReal.one_ne_top (PMF.coe_le_one game true)

/-- An experiment either succeeds or fails. -/
theorem succProbability_add_failProbability (game : Experiment) :
    succProbability game + failProbability game = 1 := by
  rw [succProbability, failProbability,
    ← ENNReal.toNNReal_add (game.apply_ne_top _) (game.apply_ne_top _), add_comm, ← tsum_bool,
    game.tsum_coe, ENNReal.toNNReal_one]

/-- Failure probability is the complement of success probability. -/
theorem failProbability_eq (game : Experiment) : failProbability game = 1 - succProbability game :=
  eq_tsub_of_add_eq (by rw [add_comm, succProbability_add_failProbability])

/-- Complementing a game's answer exchanges success and failure. -/
@[simp] theorem succProbability_not (game : Experiment) :
    succProbability (game.map Bool.not) = failProbability game := by
  simp [succProbability, failProbability]

/-- A fixed adversary distinguishes the two experiments with advantage
`|Pr[game1 = true] - Pr[game2 = true]|`. -/
noncomputable def advantage (game1 game2 : Experiment) : ℝ≥0 :=
  ⟨|(succProbability game1 : ℝ) - succProbability game2|, abs_nonneg _⟩

/-- As a real number, the advantage is the absolute difference of the success probabilities. -/
theorem coe_advantage (game1 game2 : Experiment) :
    (advantage game1 game2 : ℝ) = |(succProbability game1 : ℝ) - succProbability game2| := rfl

/-- The same gap as a nonnegative distance, for applying metric inequalities. -/
theorem advantage_eq_nnDist_succProbability (game1 game2 : Experiment) :
    advantage game1 game2 = nnDist game1.succProbability game2.succProbability := by
  apply NNReal.eq
  rw [coe_advantage, coe_nnDist, NNReal.dist_eq]

/-- Distinguishing advantage is at most one. -/
theorem advantage_le_one (game1 game2 : Experiment) : advantage game1 game2 ≤ 1 := by
  rw [advantage_eq_nnDist_succProbability, NNReal.nnDist_eq]
  exact max_le (tsub_le_iff_right.mpr (le_add_right (succProbability_le_one _)))
    (tsub_le_iff_right.mpr (le_add_right (succProbability_le_one _)))

/-- Distinguishing an experiment from itself gives zero advantage. -/
@[simp] theorem advantage_self (game : Experiment) : advantage game game = 0 := by
  rw [advantage_eq_nnDist_succProbability, nnDist_self]

/-- Swapping the games preserves advantage. -/
theorem advantage_comm (game1 game2 : Experiment) :
    advantage game1 game2 = advantage game2 game1 := by
  rw [advantage_eq_nnDist_succProbability, advantage_eq_nnDist_succProbability, nnDist_comm]

/-- Complementing both answers preserves advantage. -/
@[simp] theorem advantage_not (game1 game2 : Experiment) :
    advantage (game1.map Bool.not) (game2.map Bool.not) = advantage game1 game2 := by
  apply NNReal.eq
  rw [coe_advantage, coe_advantage, succProbability_not, succProbability_not, failProbability_eq,
    failProbability_eq, NNReal.coe_sub (succProbability_le_one _),
    NNReal.coe_sub (succProbability_le_one _), sub_sub_sub_cancel_left, abs_sub_comm]

/-- The elementary game-hopping inequality. -/
theorem advantage_triangle (first middle last : Experiment) :
    advantage first last ≤ advantage first middle + advantage middle last := by
  simp only [advantage_eq_nnDist_succProbability]
  exact nnDist_triangle _ _ _

/-- Comparing with certain failure measures the probability of success. -/
@[simp] theorem advantage_pure_false (game : Experiment) :
    advantage game (PMF.pure false) = succProbability game := by
  simp [advantage_eq_nnDist_succProbability, succProbability]

open Probability in
/-- The distinguishing advantage against a fair coin, measuring prediction bias. -/
noncomputable abbrev guessingAdvantage (game : Experiment) : ℝ≥0 :=
  advantage game (PMF.uniformOfFintype Bool)

open Probability in
/-- As a real number, the guessing advantage is the distance of the success probability from
one half. -/
theorem coe_guessingAdvantage (game : Experiment) :
    (guessingAdvantage game : ℝ) = |(succProbability game : ℝ) - 1 / 2| := by
  rw [guessingAdvantage, coe_advantage]
  simp [succProbability, ENNReal.toNNReal_ofNat]

/-- Two families of games are indistinguishable for a class of adversaries when each admissible
adversary has negligible advantage. The admissibility predicate applies to the whole adversary
before the security parameter is supplied, so it can constrain the adversary across all
parameters at once. -/
def Indistinguishable {Adversary : Type*} (game1 game2 : Adversary → ℕ → Experiment)
    (Admissible : Adversary → Prop) : Prop :=
  ∀ adversary, Admissible adversary →
    Negligible (fun n => advantage (game1 adversary n) (game2 adversary n))

/-- A common bound on the advantage of all admissible adversaries at each parameter. -/
def IndistinguishableUpTo {Adversary : Type*} (game1 game2 : Adversary → ℕ → Experiment)
    (Admissible : Adversary → Prop) (ε : ℕ → ℝ≥0) : Prop :=
  ∀ adversary, Admissible adversary →
    ∀ n, advantage (game1 adversary n) (game2 adversary n) ≤ ε n

/-- Restricting admissibility preserves a concrete bound. -/
theorem IndistinguishableUpTo.of_admissible {Adversary : Type*}
    {game1 game2 : Adversary → ℕ → Experiment} {Admissible Restricted : Adversary → Prop}
    {ε : ℕ → ℝ≥0} (h : IndistinguishableUpTo game1 game2 Admissible ε)
    (hsub : ∀ adversary, Restricted adversary → Admissible adversary) :
    IndistinguishableUpTo game1 game2 Restricted ε :=
  fun adversary ha => h adversary (hsub adversary ha)

/-- Restricting admissibility preserves indistinguishability. -/
theorem Indistinguishable.of_admissible {Adversary : Type*}
    {game1 game2 : Adversary → ℕ → Experiment}
    {Admissible Restricted : Adversary → Prop} (h : Indistinguishable game1 game2 Admissible)
    (hsub : ∀ adversary, Restricted adversary → Admissible adversary) :
    Indistinguishable game1 game2 Restricted := fun adversary ha => h adversary (hsub adversary ha)

/-- Enlarging an advantage bound preserves its guarantee. -/
theorem IndistinguishableUpTo.mono {Adversary : Type*}
    {game1 game2 : Adversary → ℕ → Experiment}
    {Admissible : Adversary → Prop} {ε δ : ℕ → ℝ≥0}
    (h : IndistinguishableUpTo game1 game2 Admissible ε) (hle : ∀ n, ε n ≤ δ n) :
    IndistinguishableUpTo game1 game2 Admissible δ :=
  fun adversary ha n => (h adversary ha n).trans (hle n)

/-- A family of games is indistinguishable from itself. -/
theorem Indistinguishable.refl {Adversary : Type*} (game : Adversary → ℕ → Experiment)
    (Admissible : Adversary → Prop) : Indistinguishable game game Admissible :=
  fun _ _ => by simp

/-- Swapping the games preserves a concrete bound. -/
theorem IndistinguishableUpTo.symm {Adversary : Type*}
    {game1 game2 : Adversary → ℕ → Experiment}
    {Admissible : Adversary → Prop} {ε : ℕ → ℝ≥0}
    (h : IndistinguishableUpTo game1 game2 Admissible ε) :
    IndistinguishableUpTo game2 game1 Admissible ε :=
  fun adversary ha n => (advantage_comm _ _).trans_le (h adversary ha n)

/-- Swapping the games preserves indistinguishability. -/
theorem Indistinguishable.symm {Adversary : Type*} {game1 game2 : Adversary → ℕ → Experiment}
    {Admissible : Adversary → Prop} (h : Indistinguishable game1 game2 Admissible) :
    Indistinguishable game2 game1 Admissible :=
  fun adversary ha => (h adversary ha).congr fun _ => advantage_comm _ _

/-- Concrete bounds add across a game hop. -/
theorem IndistinguishableUpTo.trans {Adversary : Type*}
    {first middle last : Adversary → ℕ → Experiment} {Admissible : Adversary → Prop} {ε δ : ℕ → ℝ≥0}
    (hfirst : IndistinguishableUpTo first middle Admissible ε)
    (hlast : IndistinguishableUpTo middle last Admissible δ) :
    IndistinguishableUpTo first last Admissible (fun n => ε n + δ n) :=
  fun adversary ha n =>
    (advantage_triangle _ _ _).trans (add_le_add (hfirst adversary ha n) (hlast adversary ha n))

/-- Indistinguishability composes through an intermediate family of games. -/
theorem Indistinguishable.trans {Adversary : Type*} {first middle last : Adversary → ℕ → Experiment}
    {Admissible : Adversary → Prop} (hfirst : Indistinguishable first middle Admissible)
    (hlast : Indistinguishable middle last Admissible) :
    Indistinguishable first last Admissible := fun adversary ha =>
  negligible_of_le ((hfirst adversary ha).add (hlast adversary ha))
    fun _ => advantage_triangle _ _ _

/-- A negligible common advantage bound implies indistinguishability. -/
theorem IndistinguishableUpTo.indistinguishable {Adversary : Type*}
    {game1 game2 : Adversary → ℕ → Experiment} {Admissible : Adversary → Prop} {ε : ℕ → ℝ≥0}
    (h : IndistinguishableUpTo game1 game2 Admissible ε) (hε : Negligible ε) :
    Indistinguishable game1 game2 Admissible :=
  fun adversary ha => negligible_of_le hε (h adversary ha)

/-- A reduction turns each target adversary into a source adversary. It transfers
indistinguishability from the source games to the target games when it preserves admissibility
and bounds the target advantage by the source advantage up to a polynomial loss and a negligible
error. The loss and the error may depend on the target adversary, while the reduction maps whole
adversaries and does not depend on the security parameter. -/
theorem Indistinguishable.of_reduction {SourceAdversary TargetAdversary : Type*}
    {source1 source2 : SourceAdversary → ℕ → Experiment}
    {target1 target2 : TargetAdversary → ℕ → Experiment}
    {SourceAdmissible : SourceAdversary → Prop} {TargetAdmissible : TargetAdversary → Prop}
    (h : Indistinguishable source1 source2 SourceAdmissible)
    (reduce : TargetAdversary → SourceAdversary)
    (hadmissible : ∀ adversary, TargetAdmissible adversary → SourceAdmissible (reduce adversary))
    (hbound : ∀ adversary, TargetAdmissible adversary →
      ∃ (loss : ℕ → ℕ) (error : ℕ → ℝ≥0), PolynomiallyBounded loss ∧ Negligible error ∧ ∀ n,
        advantage (target1 adversary n) (target2 adversary n) ≤
          loss n * advantage (source1 (reduce adversary) n) (source2 (reduce adversary) n) +
            error n) :
    Indistinguishable target1 target2 TargetAdmissible := by
  intro adversary ha
  obtain ⟨loss, error, hloss, herror, hbound⟩ := hbound adversary ha
  have hsource := h _ (hadmissible adversary ha)
  exact negligible_of_le (by fun_prop (disch := assumption)) hbound

end Experiment
end Cslib.Crypto
