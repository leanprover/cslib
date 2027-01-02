/-
Copyright (c) 2026 Coleman Maher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Coleman Maher
-/

module

public import Cslib.Computability.QueryComplexity.Measures
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Boolean Fourier analysis on the hypercube

This file develops discrete Fourier (Walsh–Hadamard) analysis for real-valued and Boolean functions
on the `n`-dimensional Boolean hypercube `BitString n = Fin n → Bool`, following [ODonnell2014]:

- **Walsh–Hadamard characters** `chi S x = ∏ i ∈ S, pmOne (x i)` and primal/dual orthogonality.
- **Fourier expansion & uniqueness:** `g x = ∑ S, fourierCoeff g S * chi S x`.
- **Plancherel and Parseval identities:**
  `(2 ^ n)⁻¹ * ∑ x, g x * h x = ∑ S, fourierCoeff g S * fourierCoeff h S` and
  `∑ S, (fourierCoeff (pmOne ∘ f) S) ^ 2 = 1` for every Boolean function `f`.
- **Coordinate influence, total influence, and Poincaré inequality:**
  `influence f i = ∑_{S ∋ i} f̂(S)²`, `totalInfluence f = ∑ S, |S| * f̂(S)²`,
  `totalInfluence f = (2 ^ n)⁻¹ * ∑ x, s(f, x) ≤ s(f)`, and
  `variance f ≤ totalInfluence f ≤ sensitivity f`.
- **Fourier degree** `fourierDegree f` (equal to the real multilinear degree of `pmOne ∘ f`).

## Main definitions

- `pmOne`: encodes `false ↦ 1`, `true ↦ -1`.
- `chi`: Walsh–Hadamard parity character `χ_S : BitString n → ℝ`.
- `fourierCoeff`: Fourier coefficient `f̂(S)`.
- `influence`, `totalInfluence`: coordinate and total influence (average sensitivity) of `f`.
- `variance`: variance of `pmOne ∘ f` under the uniform distribution on `{0,1}ⁿ`.
- `fourierDegree`: maximum cardinality of a set `S` with nonzero Fourier coefficient `f̂(S)`.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], Chapter 1–2.
-/

@[expose] public section

namespace Cslib

namespace QueryComplexity

open BitString

variable {n : ℕ}

/-! ## `±1` encoding and Walsh–Hadamard characters -/

/-- Standard `±1` encoding of a Boolean value: `false ↦ 1`, `true ↦ -1`. -/
def pmOne (b : Bool) : ℝ :=
  if b then -1 else 1

@[simp]
theorem pmOne_false : pmOne false = 1 := rfl

@[simp]
theorem pmOne_true : pmOne true = -1 := rfl

@[simp]
theorem pmOne_not (b : Bool) : pmOne (!b) = -pmOne b := by
  cases b <;> norm_num [pmOne]

@[simp]
theorem pmOne_mul_self (b : Bool) : pmOne b * pmOne b = 1 := by
  cases b <;> norm_num [pmOne]

@[simp]
theorem pmOne_sq (b : Bool) : pmOne b ^ 2 = 1 := by
  rw [sq, pmOne_mul_self]

theorem pmOne_xor (a b : Bool) : pmOne (xor a b) = pmOne a * pmOne b := by
  cases a <;> cases b <;> norm_num [pmOne]

theorem pmOne_ne_zero (b : Bool) : pmOne b ≠ 0 := by
  cases b <;> norm_num [pmOne]

/-- The Walsh–Hadamard character `χ_S(x) = ∏ i ∈ S, pmOne (x i)`. -/
def chi (S : Finset (Fin n)) (x : BitString n) : ℝ :=
  ∏ i ∈ S, pmOne (x i)

@[simp]
theorem chi_empty (x : BitString n) : chi (∅ : Finset (Fin n)) x = 1 := by
  simp [chi]

@[simp]
theorem chi_singleton (i : Fin n) (x : BitString n) : chi {i} x = pmOne (x i) := by
  simp [chi]

@[simp]
theorem chi_mul_self (S : Finset (Fin n)) (x : BitString n) : chi S x * chi S x = 1 := by
  unfold chi
  rw [← Finset.prod_mul_distrib]
  simp

theorem chi_update_of_mem {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S) (x : BitString n) :
    chi S (Function.update x i (!(x i))) = -chi S x := by
  unfold chi
  rw [← Finset.mul_prod_erase S _ hi, ← Finset.mul_prod_erase S _ hi]
  rw [Function.update_self, pmOne_not]
  have hprod : ∏ j ∈ S.erase i, pmOne (Function.update x i (!(x i)) j) =
      ∏ j ∈ S.erase i, pmOne (x j) :=
    Finset.prod_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hprod, neg_mul]

theorem chi_update_of_notMem {S : Finset (Fin n)} {i : Fin n} (hi : i ∉ S) (x : BitString n) :
    chi S (Function.update x i (!(x i))) = chi S x := by
  unfold chi
  exact Finset.prod_congr rfl fun j hj => by
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    rw [Function.update_of_ne hji]

theorem chi_update (S : Finset (Fin n)) (i : Fin n) (x : BitString n) :
    chi S (Function.update x i (!(x i))) = (if i ∈ S then -1 else 1) * chi S x := by
  by_cases hi : i ∈ S
  · simp [hi, chi_update_of_mem hi]
  · simp [hi, chi_update_of_notMem hi]

/-- The parity of `x` on all coordinates: `chi Finset.univ x = (-1) ^ #{i | x i = true}`. -/
theorem chi_univ_eq_neg_one_pow (x : BitString n) :
    chi Finset.univ x = (-1 : ℝ) ^ (Finset.univ.filter fun i => x i = true).card := by
  unfold chi
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => x i = true)]
  have h1 : ∏ i ∈ Finset.univ.filter (fun i => x i = true), pmOne (x i) =
      (-1 : ℝ) ^ (Finset.univ.filter fun i => x i = true).card := by
    calc ∏ i ∈ Finset.univ.filter (fun i => x i = true), pmOne (x i)
        = ∏ _i ∈ Finset.univ.filter (fun i => x i = true), (-1 : ℝ) :=
          Finset.prod_congr rfl fun i hi => by
            rw [(Finset.mem_filter.mp hi).2, pmOne_true]
      _ = (-1 : ℝ) ^ (Finset.univ.filter fun i => x i = true).card := Finset.prod_const _
  have h2 : ∏ i ∈ Finset.univ.filter (fun i => ¬x i = true), pmOne (x i) = 1 :=
    Finset.prod_eq_one fun i hi => by
      have hxf : x i = false := by
        have h := (Finset.mem_filter.mp hi).2
        cases hx : x i <;> simp_all
      rw [hxf, pmOne_false]
  rw [h1, h2, mul_one]

/-- Single-bit flip involution on `BitString n`. -/
private def flipCoordEquiv (i : Fin n) : BitString n ≃ BitString n :=
  Function.Involutive.toPerm (fun x => Function.update x i (!(x i))) fun x => by
    funext j
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]

private theorem sum_eq_zero_of_involutive_neg {α : Type*} [Fintype α] (e : α ≃ α)
    {g : α → ℝ} (hneg : ∀ a, g (e a) = -g a) : ∑ a, g a = 0 := by
  have hsum : ∑ a, g (e a) = ∑ a, g a := Equiv.sum_comp e g
  have hneg_sum : ∑ a, g (e a) = -∑ a, g a := by
    simp_rw [hneg]
    rw [Finset.sum_neg_distrib]
  linarith

/-- Primal orthogonality of Walsh–Hadamard characters. -/
theorem sum_chi_mul_chi (S T : Finset (Fin n)) :
    ∑ x : BitString n, chi S x * chi T x = if S = T then (2 ^ n : ℝ) else 0 := by
  by_cases hST : S = T
  · subst hST
    simp only [↓reduceIte, chi_mul_self, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    norm_cast
  · simp only [hST, ↓reduceIte]
    have hdiff : ∃ i : Fin n, (i ∈ S ∧ i ∉ T) ∨ (i ∉ S ∧ i ∈ T) := by
      by_contra hnone
      apply hST
      ext i
      by_cases hiS : i ∈ S <;> by_cases hiT : i ∈ T
      · simp [hiS, hiT]
      · exact (hnone ⟨i, Or.inl ⟨hiS, hiT⟩⟩).elim
      · exact (hnone ⟨i, Or.inr ⟨hiS, hiT⟩⟩).elim
      · simp [hiS, hiT]
    obtain ⟨i, hi⟩ := hdiff
    refine sum_eq_zero_of_involutive_neg (flipCoordEquiv i) fun x => ?_
    change chi S (Function.update x i (!(x i))) * chi T (Function.update x i (!(x i))) =
      -(chi S x * chi T x)
    rcases hi with ⟨hiS, hiT⟩ | ⟨hiS, hiT⟩
    · rw [chi_update_of_mem hiS, chi_update_of_notMem hiT, neg_mul]
    · rw [chi_update_of_notMem hiS, chi_update_of_mem hiT, mul_neg]

/-- Summing a single character over `{0,1}ⁿ` yields `2 ^ n` for `S = ∅` and `0` otherwise. -/
theorem sum_chi (S : Finset (Fin n)) :
    ∑ x : BitString n, chi S x = if S = ∅ then (2 ^ n : ℝ) else 0 := by
  have h := sum_chi_mul_chi S ∅
  simpa using h

/-- Toggling membership of `i` is an involution on `Finset (Fin n)`. -/
private def toggleEquiv (i : Fin n) : Finset (Fin n) ≃ Finset (Fin n) :=
  Function.Involutive.toPerm (fun S => if i ∈ S then S.erase i else insert i S) fun S => by
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte, Finset.notMem_erase, Finset.insert_erase]
    · simp only [hi, ↓reduceIte, Finset.mem_insert_self]
      exact Finset.erase_insert hi

/-- Dual orthogonality of Walsh–Hadamard characters over all subsets `S : Finset (Fin n)`. -/
theorem sum_subsets_chi_mul_chi (x y : BitString n) :
    ∑ S : Finset (Fin n), chi S x * chi S y = if x = y then (2 ^ n : ℝ) else 0 := by
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, chi_mul_self, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [Fintype.card_finset, Fintype.card_fin]
    norm_cast
  · simp only [hxy, ↓reduceIte]
    have hdiff : ∃ i : Fin n, x i ≠ y i := by
      by_contra hnone
      apply hxy
      funext i
      by_contra hne
      exact hnone ⟨i, hne⟩
    obtain ⟨i, hi⟩ := hdiff
    have hpm : pmOne (x i) * pmOne (y i) = -1 := by
      cases hx : x i <;> cases hy : y i <;> simp_all [pmOne]
    refine sum_eq_zero_of_involutive_neg (toggleEquiv i) fun S => ?_
    change chi (if i ∈ S then S.erase i else insert i S) x *
        chi (if i ∈ S then S.erase i else insert i S) y = -(chi S x * chi S y)
    by_cases hiS : i ∈ S
    · simp only [hiS, ↓reduceIte]
      have hx : chi S x = pmOne (x i) * chi (S.erase i) x := by
        unfold chi; exact (Finset.mul_prod_erase S _ hiS).symm
      have hy : chi S y = pmOne (y i) * chi (S.erase i) y := by
        unfold chi; exact (Finset.mul_prod_erase S _ hiS).symm
      rw [hx, hy]
      calc chi (S.erase i) x * chi (S.erase i) y
          = -((pmOne (x i) * pmOne (y i)) * (chi (S.erase i) x * chi (S.erase i) y)) := by
            rw [hpm]; ring
        _ = -(pmOne (x i) * chi (S.erase i) x * (pmOne (y i) * chi (S.erase i) y)) := by ring
    · simp only [hiS, ↓reduceIte]
      have hx : chi (insert i S) x = pmOne (x i) * chi S x := by
        unfold chi; exact Finset.prod_insert hiS
      have hy : chi (insert i S) y = pmOne (y i) * chi S y := by
        unfold chi; exact Finset.prod_insert hiS
      rw [hx, hy]
      calc pmOne (x i) * chi S x * (pmOne (y i) * chi S y)
          = (pmOne (x i) * pmOne (y i)) * (chi S x * chi S y) := by ring
        _ = -(chi S x * chi S y) := by rw [hpm]; ring

/-! ## Fourier coefficients, expansion, Plancherel, and Parseval -/

/-- The Fourier coefficient `ĝ(S) = 2⁻ⁿ ∑ x, g x * χ_S(x)`. -/
noncomputable def fourierCoeff (g : BitString n → ℝ) (S : Finset (Fin n)) : ℝ :=
  ((2 ^ n : ℝ))⁻¹ * ∑ x : BitString n, g x * chi S x

private theorem two_pow_ne_zero (n : ℕ) : (2 ^ n : ℝ) ≠ 0 :=
  pow_ne_zero n (by norm_num)

/-- Fourier expansion (inversion) on the Boolean hypercube:
every `g : BitString n → ℝ` is uniquely represented by its Fourier coefficients. -/
theorem fourier_expansion (g : BitString n → ℝ) (x : BitString n) :
    g x = ∑ S : Finset (Fin n), fourierCoeff g S * chi S x := by
  unfold fourierCoeff
  simp_rw [mul_assoc, ← Finset.mul_sum]
  calc g x
      = ((2 ^ n : ℝ))⁻¹ * (g x * (2 ^ n : ℝ)) := by
        field_simp [two_pow_ne_zero n]
    _ = ((2 ^ n : ℝ))⁻¹ * ∑ y : BitString n, g y * (if y = x then (2 ^ n : ℝ) else 0) := by
        congr 1
        simp [Finset.sum_ite_eq']
    _ = ((2 ^ n : ℝ))⁻¹ * ∑ y : BitString n, g y * ∑ S : Finset (Fin n), chi S y * chi S x := by
        simp_rw [sum_subsets_chi_mul_chi]
    _ = ((2 ^ n : ℝ))⁻¹ * ∑ S : Finset (Fin n), (∑ y : BitString n, g y * chi S y) * chi S x := by
        congr 1
        simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm

/-- Plancherel's identity: the uniform inner product equals the Fourier inner product. -/
theorem plancherel (g h : BitString n → ℝ) :
    ((2 ^ n : ℝ))⁻¹ * ∑ x : BitString n, g x * h x =
      ∑ S : Finset (Fin n), fourierCoeff g S * fourierCoeff h S := by
  have h1 : ∑ x : BitString n, g x * h x =
      ∑ S : Finset (Fin n), fourierCoeff g S * ∑ x : BitString n, h x * chi S x := by
    calc ∑ x : BitString n, g x * h x
        = ∑ x : BitString n, (∑ S : Finset (Fin n), fourierCoeff g S * chi S x) * h x :=
          Finset.sum_congr rfl fun x _ => by rw [← fourier_expansion g x]
      _ = ∑ x : BitString n, ∑ S : Finset (Fin n), fourierCoeff g S * (h x * chi S x) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun S _ => by ring
      _ = ∑ S : Finset (Fin n), ∑ x : BitString n, fourierCoeff g S * (h x * chi S x) :=
          Finset.sum_comm
      _ = ∑ S : Finset (Fin n), fourierCoeff g S * ∑ x : BitString n, h x * chi S x :=
          Finset.sum_congr rfl fun S _ => (Finset.mul_sum _ _ _).symm
  rw [h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  unfold fourierCoeff
  ring

/-- Parseval's identity for any real-valued function on the hypercube. -/
theorem parseval (g : BitString n → ℝ) :
    ((2 ^ n : ℝ))⁻¹ * ∑ x : BitString n, g x ^ 2 =
      ∑ S : Finset (Fin n), fourierCoeff g S ^ 2 := by
  simpa only [sq] using plancherel g g

/-- Parseval's identity for a Boolean function `f : BitString n → Bool`:
the squared Fourier coefficients of `pmOne ∘ f` sum to `1`. -/
theorem parseval_bool (f : BooleanFunction n) :
    ∑ S : Finset (Fin n), fourierCoeff (fun x => pmOne (f x)) S ^ 2 = 1 := by
  rw [← parseval]
  simp only [pmOne_sq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  push_cast
  field_simp [two_pow_ne_zero n]

/-! ## Coordinate influence, total influence, and Poincaré inequality -/

/-- The influence of coordinate `i` on `f`: the fraction of inputs at which `i` is sensitive. -/
noncomputable def influence (f : BooleanFunction n) (i : Fin n) : ℝ :=
  ((2 ^ n : ℝ))⁻¹ * ((Finset.univ.filter fun x => IsSensitiveCoord f x i).card : ℝ)

/-- Total influence (average sensitivity) `I[f] = ∑ i, Inf_i[f]`. -/
noncomputable def totalInfluence (f : BooleanFunction n) : ℝ :=
  ∑ i : Fin n, influence f i

/-- Variance of `pmOne ∘ f` under the uniform distribution on `{0,1}ⁿ`. -/
noncomputable def variance (f : BooleanFunction n) : ℝ :=
  1 - fourierCoeff (fun x => pmOne (f x)) ∅ ^ 2

/-- Fourier formula for coordinate influence: `Inf_i[f] = ∑_{S ∋ i} f̂(S)²`. -/
theorem influence_eq_sum_fourierCoeff_sq (f : BooleanFunction n) (i : Fin n) :
    influence f i =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S),
        fourierCoeff (fun x => pmOne (f x)) S ^ 2 := by
  let deriv : BitString n → ℝ := fun x =>
    (pmOne (f x) - pmOne (f (Function.update x i (!(x i))))) / 2
  have hderiv_sq (x : BitString n) :
      deriv x ^ 2 = if IsSensitiveCoord f x i then 1 else 0 := by
    by_cases hs : IsSensitiveCoord f x i
    · have hne : f (Function.update x i (!(x i))) ≠ f x := hs
      have hflip : f (Function.update x i (!(x i))) = !(f x) := by
        cases h1 : f (Function.update x i (!(x i))) <;> cases h2 : f x <;> simp_all
      simp only [hs, ↓reduceIte, deriv, hflip, pmOne_not]
      have hsq : pmOne (f x) ^ 2 = 1 := pmOne_sq (f x)
      nlinarith
    · have heq : f (Function.update x i (!(x i))) = f x := not_not.mp hs
      simp [hs, deriv, heq]
  have hinf : influence f i = ((2 ^ n : ℝ))⁻¹ * ∑ x : BitString n, deriv x ^ 2 := by
    simp_rw [hderiv_sq, Finset.sum_boole]
    rfl
  have hcoeff (S : Finset (Fin n)) :
      fourierCoeff deriv S = if i ∈ S then fourierCoeff (fun x => pmOne (f x)) S else 0 := by
    have hflip_sum :
        ∑ x : BitString n, pmOne (f (Function.update x i (!(x i)))) * chi S x =
          (if i ∈ S then -1 else 1) * ∑ x : BitString n, pmOne (f x) * chi S x := by
      have hcomp := Equiv.sum_comp (flipCoordEquiv i)
        (fun x => pmOne (f (Function.update x i (!(x i)))) * chi S x)
      rw [← hcomp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      change pmOne (f (Function.update (Function.update x i (!(x i))) i
            (!(Function.update x i (!(x i)) i)))) *
          chi S (Function.update x i (!(x i))) =
        (if i ∈ S then -1 else 1) * (pmOne (f x) * chi S x)
      have hupd : Function.update (Function.update x i (!(x i))) i
          (!(Function.update x i (!(x i)) i)) = x := by
        funext j
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji]
      rw [hupd, chi_update]
      ring
    unfold fourierCoeff
    have hsplit : ∑ x : BitString n, deriv x * chi S x =
        ((∑ x : BitString n, pmOne (f x) * chi S x) -
          ∑ x : BitString n, pmOne (f (Function.update x i (!(x i)))) * chi S x) / 2 := by
      simp_rw [deriv, sub_div, sub_mul, Finset.sum_sub_distrib, div_mul_eq_mul_div,
        ← Finset.sum_div]
    rw [hsplit, hflip_sum]
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte]; ring
    · simp [hi]
  rw [hinf, parseval, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [hcoeff]
  by_cases hi : i ∈ S <;> simp [hi]

/-- Fourier formula for total influence: `I[f] = ∑ S, |S| * f̂(S)²`. -/
theorem totalInfluence_eq_sum_card_mul_fourierCoeff_sq (f : BooleanFunction n) :
    totalInfluence f =
      ∑ S : Finset (Fin n), (S.card : ℝ) * fourierCoeff (fun x => pmOne (f x)) S ^ 2 := by
  unfold totalInfluence
  simp_rw [influence_eq_sum_fourierCoeff_sq, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.sum_filter]
  have hfilt : Finset.univ.filter (fun i : Fin n => i ∈ S) = S := by ext i; simp
  rw [hfilt, Finset.sum_const, nsmul_eq_mul]

/-- Total influence equals average sensitivity: `I[f] = 2⁻ⁿ ∑ x, s(f, x)`. -/
theorem totalInfluence_eq_avg_sensitivity (f : BooleanFunction n) :
    totalInfluence f = ((2 ^ n : ℝ))⁻¹ * ∑ x : BitString n, (sensitivityAt f x : ℝ) := by
  unfold totalInfluence influence
  rw [← Finset.mul_sum]
  congr 1
  have hnat : ∑ i : Fin n, (Finset.univ.filter fun x => IsSensitiveCoord f x i).card =
      ∑ x : BitString n, sensitivityAt f x := by
    simp only [sensitivityAt, sensitiveCoords, Finset.card_filter]
    exact Finset.sum_comm
  exact_mod_cast hnat

/-- Total influence is at most worst-case sensitivity: `I[f] ≤ s(f)`. -/
theorem totalInfluence_le_sensitivity (f : BooleanFunction n) :
    totalInfluence f ≤ (sensitivity f : ℝ) := by
  rw [totalInfluence_eq_avg_sensitivity]
  have hle : ∑ x : BitString n, (sensitivityAt f x : ℝ) ≤
      ∑ _x : BitString n, (sensitivity f : ℝ) :=
    Finset.sum_le_sum fun x _ => by exact_mod_cast sensitivityAt_le_sensitivity f x
  have hconst : ∑ _x : BitString n, (sensitivity f : ℝ) = (2 ^ n : ℝ) * (sensitivity f : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
    norm_cast
  have hpos : (0 : ℝ) ≤ ((2 ^ n : ℝ))⁻¹ := inv_nonneg.mpr (by positivity)
  calc ((2 ^ n : ℝ))⁻¹ * ∑ x : BitString n, (sensitivityAt f x : ℝ)
      ≤ ((2 ^ n : ℝ))⁻¹ * ((2 ^ n : ℝ) * (sensitivity f : ℝ)) :=
        mul_le_mul_of_nonneg_left (hle.trans_eq hconst) hpos
    _ = (sensitivity f : ℝ) := by field_simp [two_pow_ne_zero n]

/-- Variance equals the sum of all non-constant squared Fourier coefficients. -/
theorem variance_eq_sum_nonempty_fourierCoeff_sq (f : BooleanFunction n) :
    variance f =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S ≠ ∅),
        fourierCoeff (fun x => pmOne (f x)) S ^ 2 := by
  have hsplit := parseval_bool f
  have hadd := Finset.add_sum_erase Finset.univ
    (fun S : Finset (Fin n) => fourierCoeff (fun x => pmOne (f x)) S ^ 2)
    (Finset.mem_univ (∅ : Finset (Fin n)))
  have hfilt : Finset.univ.filter (fun S : Finset (Fin n) => S ≠ ∅) = Finset.univ.erase ∅ := by
    ext S; simp
  rw [hfilt]
  unfold variance
  linarith

/-- Poincaré inequality on the Boolean hypercube: `Var[f] ≤ I[f]`. -/
theorem variance_le_totalInfluence (f : BooleanFunction n) :
    variance f ≤ totalInfluence f := by
  rw [variance_eq_sum_nonempty_fourierCoeff_sq, totalInfluence_eq_sum_card_mul_fourierCoeff_sq]
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun S _ => ?_
  by_cases hS : S = ∅
  · subst hS; simp
  · simp only [ne_eq, hS, not_false_eq_true, ↓reduceIte]
    have hcard : (1 : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast Finset.one_le_card.mpr (Finset.ne_empty_iff_nonempty.mp hS)
    nlinarith [sq_nonneg (fourierCoeff (fun x => pmOne (f x)) S)]

/-! ## Fourier degree -/

/-- The set of subsets `S` with nonzero Fourier coefficient `f̂(S)`. -/
noncomputable def fourierSupport (f : BooleanFunction n) : Finset (Finset (Fin n)) :=
  letI := Classical.decPred fun S : Finset (Fin n) => fourierCoeff (fun x => pmOne (f x)) S ≠ 0
  Finset.univ.filter fun S => fourierCoeff (fun x => pmOne (f x)) S ≠ 0

@[simp]
theorem mem_fourierSupport {f : BooleanFunction n} {S : Finset (Fin n)} :
    S ∈ fourierSupport f ↔ fourierCoeff (fun x => pmOne (f x)) S ≠ 0 := by
  unfold fourierSupport
  simp

/-- The Fourier degree (real multilinear polynomial degree) of `f`: the largest cardinality of a
subset `S` with nonzero Fourier coefficient `f̂(S)`. -/
noncomputable def fourierDegree (f : BooleanFunction n) : ℕ :=
  (fourierSupport f).sup Finset.card

/-- Every nonzero Fourier coefficient has subset cardinality at most `fourierDegree f`. -/
theorem card_le_fourierDegree {f : BooleanFunction n} {S : Finset (Fin n)}
    (hS : fourierCoeff (fun x => pmOne (f x)) S ≠ 0) : S.card ≤ fourierDegree f :=
  Finset.le_sup (mem_fourierSupport.mpr hS)

/-- `fourierDegree f ≤ n`. -/
theorem fourierDegree_le_card (f : BooleanFunction n) : fourierDegree f ≤ n :=
  Finset.sup_le fun S _ => (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)

/-- Some subset of size `fourierDegree f` has a nonzero Fourier coefficient. -/
theorem exists_fourierCoeff_ne_zero_card_eq (f : BooleanFunction n) :
    ∃ S : Finset (Fin n),
      fourierCoeff (fun x => pmOne (f x)) S ≠ 0 ∧ S.card = fourierDegree f := by
  have hne : (fourierSupport f).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall : ∀ S : Finset (Fin n), fourierCoeff (fun x => pmOne (f x)) S = 0 := by
      intro S
      by_contra hneS
      have hmem : S ∈ fourierSupport f := mem_fourierSupport.mpr hneS
      rw [hemp] at hmem
      exact Finset.notMem_empty S hmem
    have h1 := parseval_bool f
    simp [hall] at h1
  obtain ⟨S, hSmem, hSmax⟩ := Finset.exists_max_image (fourierSupport f) Finset.card hne
  refine ⟨S, mem_fourierSupport.mp hSmem, ?_⟩
  apply le_antisymm (card_le_fourierDegree (mem_fourierSupport.mp hSmem))
  exact Finset.sup_le fun T hT => hSmax T hT

/-- `I[f] ≤ deg(f)`: total influence is bounded by Fourier degree. -/
theorem totalInfluence_le_fourierDegree (f : BooleanFunction n) :
    totalInfluence f ≤ (fourierDegree f : ℝ) := by
  rw [totalInfluence_eq_sum_card_mul_fourierCoeff_sq]
  calc ∑ S : Finset (Fin n), (S.card : ℝ) * fourierCoeff (fun x => pmOne (f x)) S ^ 2
      ≤ ∑ S : Finset (Fin n),
          (fourierDegree f : ℝ) * fourierCoeff (fun x => pmOne (f x)) S ^ 2 := by
        refine Finset.sum_le_sum fun S _ => ?_
        by_cases hS : fourierCoeff (fun x => pmOne (f x)) S = 0
        · simp [hS]
        · exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast card_le_fourierDegree hS) (sq_nonneg _)
    _ = (fourierDegree f : ℝ) * ∑ S : Finset (Fin n),
          fourierCoeff (fun x => pmOne (f x)) S ^ 2 := (Finset.mul_sum _ _ _).symm
    _ = (fourierDegree f : ℝ) := by rw [parseval_bool, mul_one]

/-- `fourierDegree f = 0` if and only if `f` is constant. -/
theorem fourierDegree_eq_zero_iff (f : BooleanFunction n) :
    fourierDegree f = 0 ↔ ∃ b, ∀ x, f x = b := by
  constructor
  · intro hdeg
    have hzero : ∀ S : Finset (Fin n), S ≠ ∅ → fourierCoeff (fun x => pmOne (f x)) S = 0 := by
      intro S hS
      by_contra hne
      have hcard := card_le_fourierDegree hne
      rw [hdeg] at hcard
      exact hS (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard))
    have hexp (x : BitString n) : pmOne (f x) = fourierCoeff (fun y => pmOne (f y)) ∅ := by
      rw [fourier_expansion (fun y => pmOne (f y)) x]
      rw [Finset.sum_eq_single (∅ : Finset (Fin n))]
      · simp
      · intro S _ hSne; simp [hzero S hSne]
      · intro hemp; exact (hemp (Finset.mem_univ _)).elim
    refine ⟨f (fun _ => false), fun x => ?_⟩
    have hpm : pmOne (f x) = pmOne (f (fun _ => false)) := by
      rw [hexp x, hexp (fun _ => false)]
    cases h1 : f x <;> cases h2 : f (fun _ => false)
    · rfl
    · rw [h1, h2] at hpm; norm_num [pmOne] at hpm
    · rw [h1, h2] at hpm; norm_num [pmOne] at hpm
    · rfl
  · rintro ⟨b, hb⟩
    apply Nat.eq_zero_of_le_zero
    refine Finset.sup_le fun S hS => ?_
    have hne : fourierCoeff (fun x => pmOne (f x)) S ≠ 0 := mem_fourierSupport.mp hS
    by_cases hSemp : S = ∅
    · simp [hSemp]
    · exfalso
      apply hne
      unfold fourierCoeff
      have hconst : ∑ x : BitString n, pmOne (f x) * chi S x =
          pmOne b * ∑ x : BitString n, chi S x := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by rw [hb x]
      rw [hconst, sum_chi]
      simp [hSemp]

end QueryComplexity

end Cslib
