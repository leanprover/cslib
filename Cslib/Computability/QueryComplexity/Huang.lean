/-
Copyright (c) 2026 Coleman Maher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Coleman Maher
-/

module

public import Cslib.Computability.QueryComplexity.Fourier
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Mul

import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Huang's Sensitivity Theorem

This file proves **Huang's Sensitivity Theorem** ([Huang2019]), resolving the Nisan–Szegedy
sensitivity conjecture (in its sharp degree form `√deg(f) ≤ s(f)`):

1. **Signed hypercube adjacency matrix** `huangMatrix n`: a symmetric `2^n × 2^n` matrix supported
   on edges of the `n`-dimensional hypercube `Q_n` with entries in `{-1, 0, 1}` satisfying
   `huangMatrix n * huangMatrix n = (n : ℝ) • 1`.
2. **Huang's Induced Hypercube Subgraph Theorem** (`huang_induced_subgraph`,
   `huang_induced_subgraph_sqrt`): every induced subgraph `H` of the `n`-dimensional hypercube with
   strictly more than `2^(n - 1)` vertices (i.e., `2^n < 2 * H.card`) contains a vertex of induced
   degree at least `√n` (equivalently `n ≤ (hypercubeNeighbors H x).card ^ 2`).
   We use the elementary eigenspace-dimension proof (Knuth 2019): the bipartite parity involution
   anti-commutes with `huangMatrix n`, showing the `+√n`-eigenspace has dimension `2^(n - 1)`, so
   Grassmann's formula guarantees a nonzero `+√n`-eigenvector supported on `H`, and inspecting a
   maximum-magnitude entry yields the degree bound directly without Cauchy interlacing.
3. **Huang's Sensitivity Theorem for Boolean functions** (`fourierDegree_le_sensitivity_sq`,
   `sqrt_fourierDegree_le_sensitivity`): for every Boolean function `f : BitString n → Bool`,
   `fourierDegree f ≤ sensitivity f ^ 2` and `Real.sqrt (fourierDegree f) ≤ sensitivity f`.

## Main definitions

- `huangSign`: edge sign `(-1) ^ #{j < i | x j = true}` for flipping coordinate `i` from `x`.
- `huangMatrix`: signed adjacency matrix `A_n` of the `n`-dimensional hypercube.
- `hypercubeNeighbors`: set of coordinates whose single-bit flip stays inside a vertex set `H`.

## Main results

- `huangMatrix_transpose`: `(huangMatrix n).transpose = huangMatrix n`.
- `mulVec_huangMatrix_mulVec`: `huangMatrix n *ᵥ (huangMatrix n *ᵥ v) = (n : ℝ) • v`.
- `huangMatrix_sq`: `huangMatrix n * huangMatrix n = (n : ℝ) • 1`.
- `huang_induced_subgraph`: `2 ^ n < 2 * H.card → ∃ x ∈ H, n ≤ (hypercubeNeighbors H x).card ^ 2`.
- `huang_induced_subgraph_sqrt`: `2 ^ n < 2 * H.card → ∃ x ∈ H, √n ≤ (hypercubeNeighbors H x).card`.
- `fourierDegree_le_sensitivity_sq`: `fourierDegree f ≤ sensitivity f ^ 2`.
- `sqrt_fourierDegree_le_sensitivity`: `Real.sqrt (fourierDegree f) ≤ sensitivity f`.

## References

* [H. Huang, *Induced subgraphs of hypercubes and a proof of the Sensitivity Conjecture*,
  Annals of Mathematics 190(3), 2019][Huang2019]
-/

@[expose] public section

namespace Cslib

namespace QueryComplexity

open BitString

variable {n : ℕ}

/-! ## Signed hypercube adjacency matrix `A_n` -/

/-- Edge sign `(-1) ^ #{j < i | x j = true}` for the signed hypercube adjacency matrix. -/
def huangSign (x : BitString n) (i : Fin n) : ℝ :=
  (-1 : ℝ) ^ (Finset.univ.filter fun j : Fin n => j < i ∧ x j = true).card

theorem huangSign_mul_self (x : BitString n) (i : Fin n) :
    huangSign x i * huangSign x i = 1 := by
  unfold huangSign
  rw [← mul_pow]
  norm_num

theorem abs_huangSign (x : BitString n) (i : Fin n) : |huangSign x i| = 1 := by
  unfold huangSign
  rw [abs_pow, abs_neg, abs_one, one_pow]

theorem huangSign_update_of_le {x : BitString n} {i j : Fin n} (hij : i ≤ j) :
    huangSign (Function.update x j (!(x j))) i = huangSign x i := by
  unfold huangSign
  congr 2
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hkj : k < i → k ≠ j := fun hlt => ne_of_lt (lt_of_lt_of_le hlt hij)
  constructor
  · rintro ⟨hk, hval⟩
    rw [Function.update_of_ne (hkj hk)] at hval
    exact ⟨hk, hval⟩
  · rintro ⟨hk, hval⟩
    rw [Function.update_of_ne (hkj hk)]
    exact ⟨hk, hval⟩

theorem huangSign_update_of_lt {x : BitString n} {i j : Fin n} (hij : i < j) :
    huangSign (Function.update x i (!(x i))) j = -huangSign x j := by
  unfold huangSign
  set S₁ := Finset.univ.filter fun k : Fin n => k < j ∧ Function.update x i (!(x i)) k = true
  set S₂ := Finset.univ.filter fun k : Fin n => k < j ∧ x k = true
  have hcard : S₁.card = S₂.card + 1 ∨ S₂.card = S₁.card + 1 := by
    cases hxi : x i with
    | false =>
      left
      have hnot : i ∉ S₂ := by simp [S₂, hxi]
      have hins : S₁ = insert i S₂ := by
        ext k
        simp only [S₁, S₂, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hki : k = i
        · subst hki; simp [hij, hxi]
        · simp [hki]
      rw [hins, Finset.card_insert_of_notMem hnot]
    | true =>
      right
      have hmem : i ∈ S₂ := by simp [S₂, hij, hxi]
      have herase : S₁ = S₂.erase i := by
        ext k
        simp only [S₁, S₂, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hki : k = i
        · subst hki; simp [hxi]
        · simp [hki]
      rw [herase, Finset.card_erase_add_one hmem]
  rcases hcard with h | h <;> rw [h, pow_succ] <;> ring

/-- Huang's signed adjacency matrix `A_n` of the `n`-dimensional Boolean hypercube. -/
def huangMatrix (n : ℕ) : Matrix (BitString n) (BitString n) ℝ :=
  Matrix.of fun x y =>
    ∑ i : Fin n, if y = Function.update x i (!(x i)) then huangSign x i else 0

private theorem update_flip_inj {x : BitString n} {i j : Fin n}
    (h : Function.update x i (!(x i)) = Function.update x j (!(x j))) : i = j := by
  by_contra hne
  have hi := congrFun h i
  rw [Function.update_self, Function.update_of_ne hne] at hi
  cases hx : x i <;> simp_all

theorem huangMatrix_apply_update (x : BitString n) (i : Fin n) :
    huangMatrix n x (Function.update x i (!(x i))) = huangSign x i := by
  unfold huangMatrix
  simp only [Matrix.of_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hne : Function.update x i (!(x i)) ≠ Function.update x j (!(x j)) :=
      fun heq => hji (update_flip_inj heq).symm
    simp [hne]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- `huangMatrix n` is symmetric: `(huangMatrix n).transpose = huangMatrix n`. -/
theorem huangMatrix_transpose (n : ℕ) : (huangMatrix n).transpose = huangMatrix n := by
  ext x y
  simp only [Matrix.transpose_apply, huangMatrix, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hxy : x = Function.update y i (!(y i))
  · have hyx : y = Function.update x i (!(x i)) := by
      rw [hxy]; funext j; by_cases hji : j = i <;> simp [hji]
    have h1 : (if x = Function.update y i (!(y i)) then huangSign y i else 0) = huangSign y i := by
      simp [hxy]
    have h2 : (if y = Function.update x i (!(x i)) then huangSign x i else 0) = huangSign x i := by
      simp [hyx]
    rw [h1, h2, hxy, huangSign_update_of_le (le_refl i)]
  · have hyx : y ≠ Function.update x i (!(x i)) := by
      intro h; apply hxy; rw [h]; funext j; by_cases hji : j = i <;> simp [hji]
    simp [hxy, hyx]

/-- Explicit action of `huangMatrix n` on vectors `v : BitString n → ℝ`. -/
theorem mulVec_huangMatrix (v : BitString n → ℝ) (x : BitString n) :
    (huangMatrix n).mulVec v x =
      ∑ i : Fin n, huangSign x i * v (Function.update x i (!(x i))) := by
  simp only [Matrix.mulVec, dotProduct, huangMatrix, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (Function.update x i (!(x i)))]
  · simp
  · intro y _ hne; simp [hne]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private theorem update_flip_comm (x : BitString n) {i j : Fin n} (hij : i ≠ j) :
    Function.update (Function.update x i (!(x i))) j (!(Function.update x i (!(x i)) j)) =
      Function.update (Function.update x j (!(x j))) i (!(Function.update x j (!(x j)) i)) := by
  funext k
  by_cases hki : k = i
  · subst hki; simp [hij]
  · by_cases hkj : k = j
    · subst hkj; simp [Ne.symm hij]
    · simp [hki, hkj]

/-- Applying `huangMatrix n` twice multiplies every vector by `n`. -/
theorem mulVec_huangMatrix_mulVec (v : BitString n → ℝ) :
    (huangMatrix n).mulVec ((huangMatrix n).mulVec v) = (n : ℝ) • v := by
  funext x
  simp only [Pi.smul_apply, smul_eq_mul, mulVec_huangMatrix]
  simp_rw [Finset.mul_sum]
  let term (i j : Fin n) : ℝ :=
    huangSign x i * (huangSign (Function.update x i (!(x i))) j *
      v (Function.update (Function.update x i (!(x i))) j
        (!(Function.update x i (!(x i)) j))))
  change ∑ i : Fin n, ∑ j : Fin n, term i j = (n : ℝ) * v x
  have hdiag (i : Fin n) : term i i = v x := by
    have hupd : Function.update (Function.update x i (!(x i))) i
        (!(Function.update x i (!(x i)) i)) = x := by
      funext k; by_cases hki : k = i <;> simp [hki]
    dsimp only [term]
    rw [hupd, huangSign_update_of_le (le_refl i), ← mul_assoc, huangSign_mul_self, one_mul]
  have hanti {i j : Fin n} (hij : i ≠ j) : term i j = -term j i := by
    dsimp only [term]
    rw [update_flip_comm x hij]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · rw [huangSign_update_of_lt hlt, huangSign_update_of_le (le_of_lt hlt)]
      ring
    · rw [huangSign_update_of_le (le_of_lt hgt), huangSign_update_of_lt hgt]
      ring
  have hsplit : ∑ i : Fin n, ∑ j : Fin n, term i j =
      (∑ i : Fin n, term i i) +
      ∑ i : Fin n, ∑ j : Fin n, if j = i then 0 else term i j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.add_sum_erase Finset.univ (term i) (Finset.mem_univ i)]
    congr 1
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext j; simp
  have hoff_zero : ∑ i : Fin n, ∑ j : Fin n, (if j = i then (0 : ℝ) else term i j) = 0 := by
    have hswap : ∑ i : Fin n, ∑ j : Fin n, (if j = i then (0 : ℝ) else term i j) =
        ∑ i : Fin n, ∑ j : Fin n, (if i = j then (0 : ℝ) else term j i) :=
      Finset.sum_comm
    have hneg : ∑ i : Fin n, ∑ j : Fin n, (if i = j then (0 : ℝ) else term j i) =
        -∑ i : Fin n, ∑ j : Fin n, (if j = i then (0 : ℝ) else term i j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hji : j = i
      · simp [hji]
      · have hij : i ≠ j := Ne.symm hji
        simp [hji, hij, hanti hij]
    linarith
  rw [hsplit, hoff_zero, add_zero]
  simp_rw [hdiag]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Huang's fundamental matrix identity: `A_n * A_n = n • I`. -/
theorem huangMatrix_sq (n : ℕ) : huangMatrix n * huangMatrix n = (n : ℝ) • 1 := by
  ext x y
  have h := congrFun (mulVec_huangMatrix_mulVec (Pi.single y (1 : ℝ))) x
  rw [Matrix.mulVec_mulVec] at h
  simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm] using h

/-! ## Eigenspace dimension via the bipartite parity involution -/

/-- The linear operator `v ↦ huangMatrix n *ᵥ v` on `BitString n → ℝ`. -/
private noncomputable def huangLin (n : ℕ) : (BitString n → ℝ) →ₗ[ℝ] (BitString n → ℝ) :=
  Matrix.mulVecLin (huangMatrix n)

/-- The `+√n` eigenspace of `huangMatrix n`. -/
private noncomputable def eigPos (n : ℕ) : Submodule ℝ (BitString n → ℝ) :=
  LinearMap.ker (huangLin n - Real.sqrt n • LinearMap.id)

/-- The `-√n` eigenspace of `huangMatrix n`. -/
private noncomputable def eigNeg (n : ℕ) : Submodule ℝ (BitString n → ℝ) :=
  LinearMap.ker (huangLin n + Real.sqrt n • LinearMap.id)

/-- The bipartite parity involution `(P v) x = χ_univ(x) * v x`. -/
private def parityLin (n : ℕ) : (BitString n → ℝ) →ₗ[ℝ] (BitString n → ℝ) where
  toFun v x := chi Finset.univ x * v x
  map_add' u v := by funext x; simp [mul_add]
  map_smul' c v := by funext x; simp; ring

private theorem parityLin_comp_self (v : BitString n → ℝ) :
    parityLin n (parityLin n v) = v := by
  funext x
  simp only [parityLin, LinearMap.coe_mk, AddHom.coe_mk, ← mul_assoc, chi_mul_self, one_mul]

private theorem huangLin_parityLin (v : BitString n → ℝ) :
    huangLin n (parityLin n v) = -parityLin n (huangLin n v) := by
  funext x
  simp only [huangLin, Matrix.mulVecLin_apply, mulVec_huangMatrix, parityLin, LinearMap.coe_mk,
    AddHom.coe_mk, Pi.neg_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [chi_update_of_mem (Finset.mem_univ i)]
  ring

private theorem mem_eigPos_iff {v : BitString n → ℝ} :
    v ∈ eigPos n ↔ huangLin n v = Real.sqrt n • v := by
  simp [eigPos, sub_eq_zero]

private theorem mem_eigNeg_iff {v : BitString n → ℝ} :
    v ∈ eigNeg n ↔ huangLin n v = -(Real.sqrt n • v) := by
  simp [eigNeg, add_eq_zero_iff_eq_neg]

private theorem eigPos_sup_eigNeg (hn : 0 < n) : eigPos n ⊔ eigNeg n = ⊤ := by
  rw [eq_top_iff]
  intro v _
  set s : ℝ := Real.sqrt n
  have hsq : s * s = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
  have hpos : (0 : ℝ) < s := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  let c : ℝ := (2 * s)⁻¹
  let vPos : BitString n → ℝ := c • (huangLin n v + s • v)
  let vNeg : BitString n → ℝ := c • (s • v - huangLin n v)
  have hvPos : vPos ∈ eigPos n := by
    rw [mem_eigPos_iff]
    change huangLin n vPos = s • vPos
    have h2 : huangLin n (huangLin n v) = (s * s) • v := hsq.symm ▸ mulVec_huangMatrix_mulVec v
    simp only [vPos, map_smul, map_add, h2]
    funext x
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  have hvNeg : vNeg ∈ eigNeg n := by
    rw [mem_eigNeg_iff]
    change huangLin n vNeg = -(s • vNeg)
    have h2 : huangLin n (huangLin n v) = (s * s) • v := hsq.symm ▸ mulVec_huangMatrix_mulVec v
    simp only [vNeg, map_smul, map_sub, h2]
    funext x
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul]
    ring
  have hsum : v = vPos + vNeg := by
    funext x
    simp only [vPos, vNeg, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, c]
    field_simp [hpos.ne']
    ring
  rw [hsum]
  exact Submodule.add_mem_sup hvPos hvNeg

private theorem eigPos_inf_eigNeg (hn : 0 < n) : eigPos n ⊓ eigNeg n = ⊥ := by
  rw [eq_bot_iff]
  intro v ⟨hpos_v, hneg_v⟩
  have h1' : huangLin n v = Real.sqrt n • v := mem_eigPos_iff.mp hpos_v
  have h2' : huangLin n v = -(Real.sqrt n • v) := mem_eigNeg_iff.mp hneg_v
  have hsqrt : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  rw [Submodule.mem_bot]
  funext x
  have h1 := congrFun h1' x
  have h2 := congrFun h2' x
  simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at h1 h2
  have hzero : Real.sqrt n * v x = 0 := by linarith
  exact (mul_eq_zero.mp hzero).resolve_left hsqrt.ne'

private noncomputable def eigEquiv (n : ℕ) : eigPos n ≃ₗ[ℝ] eigNeg n where
  toFun v := ⟨parityLin n v.val, by
    rw [mem_eigNeg_iff, huangLin_parityLin, mem_eigPos_iff.mp v.property, map_smul]⟩
  invFun v := ⟨parityLin n v.val, by
    rw [mem_eigPos_iff, huangLin_parityLin, mem_eigNeg_iff.mp v.property, map_neg, map_smul,
      neg_neg]⟩
  map_add' u v := Subtype.ext (map_add (parityLin n) u.val v.val)
  map_smul' c v := Subtype.ext (map_smul (parityLin n) c v.val)
  left_inv v := Subtype.ext (parityLin_comp_self v.val)
  right_inv v := Subtype.ext (parityLin_comp_self v.val)

private theorem two_mul_finrank_eigPos (hn : 0 < n) :
    2 * Module.finrank ℝ (eigPos n) = 2 ^ n := by
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq (eigPos n) (eigNeg n)
  rw [eigPos_sup_eigNeg hn, eigPos_inf_eigNeg hn, finrank_top, finrank_bot, add_zero] at hgrass
  have heq : Module.finrank ℝ (eigPos n) = Module.finrank ℝ (eigNeg n) :=
    (eigEquiv n).finrank_eq
  have htop : Module.finrank ℝ (BitString n → ℝ) = 2 ^ n := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  omega

/-! ## Huang's Induced Hypercube Subgraph Theorem -/

/-- Coordinates whose single-bit flip maps `x` to another vertex inside `H`. -/
def hypercubeNeighbors (H : Finset (BitString n)) (x : BitString n) : Finset (Fin n) :=
  Finset.univ.filter fun i => Function.update x i (!(x i)) ∈ H

/-- Subspace of vectors supported on `H`. -/
private def supportSubmodule (H : Finset (BitString n)) : Submodule ℝ (BitString n → ℝ) where
  carrier := {v | ∀ x, x ∉ H → v x = 0}
  add_mem' hu hv x hx := by simp [hu x hx, hv x hx]
  zero_mem' _ _ := rfl
  smul_mem' c _ hv x hx := by simp [hv x hx]

private def supportSubmoduleEquiv (H : Finset (BitString n)) :
    supportSubmodule H ≃ₗ[ℝ] ({x : BitString n // x ∈ H} → ℝ) where
  toFun v x := v.val x.val
  invFun w := ⟨fun x => if hx : x ∈ H then w ⟨x, hx⟩ else 0,
    fun x hx => by simp [hx]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := Subtype.ext <| funext fun x => by
    by_cases hx : x ∈ H
    · simp [hx]
    · simp [hx, v.property x hx]
  right_inv w := funext fun ⟨x, hx⟩ => by simp [hx]

private theorem finrank_supportSubmodule (H : Finset (BitString n)) :
    Module.finrank ℝ (supportSubmodule H) = H.card := by
  rw [(supportSubmoduleEquiv H).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

/-- **Huang's Induced Hypercube Subgraph Theorem** ([Huang2019], Theorem 1.1), square-root form:
every induced subgraph `H` of the `n`-dimensional hypercube with `|H| > 2^(n - 1)` (written
`2 ^ n < 2 * H.card`) contains a vertex with at least `√n` neighbors in `H`. -/
theorem huang_induced_subgraph_sqrt {H : Finset (BitString n)} (hH : 2 ^ n < 2 * H.card) :
    ∃ x ∈ H, Real.sqrt n ≤ (hypercubeNeighbors H x).card := by
  by_cases hn0 : n = 0
  · subst hn0
    have hne : H.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, hx, by simp⟩
  have hn : 0 < n := Nat.pos_of_ne_zero hn0
  have htop : Module.finrank ℝ (BitString n → ℝ) = 2 ^ n := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq (supportSubmodule H) (eigPos n)
  have hsup_le : Module.finrank ℝ (↥(supportSubmodule H ⊔ eigPos n)) ≤ 2 ^ n := by
    rw [← htop]
    exact Submodule.finrank_le _
  have hinf_pos : 0 < Module.finrank ℝ (↥(supportSubmodule H ⊓ eigPos n)) := by
    have h1 := finrank_supportSubmodule H
    have h2 := two_mul_finrank_eigPos hn
    omega
  have hinf_ne_bot : supportSubmodule H ⊓ eigPos n ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hinf_pos
    exact Nat.lt_irrefl 0 hinf_pos
  obtain ⟨v, ⟨hvH, hvEig⟩, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf_ne_bot
  have hvEig' : huangLin n v = Real.sqrt n • v := mem_eigPos_iff.mp hvEig
  have huniv_ne : (Finset.univ : Finset (BitString n)).Nonempty :=
    ⟨fun _ => false, Finset.mem_univ _⟩
  obtain ⟨x₀, _, hx₀_max⟩ := Finset.exists_max_image Finset.univ (fun x => |v x|) huniv_ne
  have hvx₀_pos : 0 < |v x₀| := by
    have hex : ∃ y, v y ≠ 0 := by
      by_contra hzero
      apply hv_ne
      funext y
      by_contra hy
      exact hzero ⟨y, hy⟩
    obtain ⟨y, hy⟩ := hex
    exact lt_of_lt_of_le (abs_pos.mpr hy) (hx₀_max y (Finset.mem_univ y))
  have hx₀H : x₀ ∈ H := by
    by_contra hnot
    have h0 : v x₀ = 0 := hvH x₀ hnot
    rw [h0, abs_zero] at hvx₀_pos
    exact lt_irrefl 0 hvx₀_pos
  refine ⟨x₀, hx₀H, ?_⟩
  have heig_x₀ : (huangMatrix n).mulVec v x₀ = Real.sqrt n * v x₀ := by
    have h := congrFun hvEig' x₀
    simpa [huangLin] using h
  have hbound : Real.sqrt n * |v x₀| ≤ ((hypercubeNeighbors H x₀).card : ℝ) * |v x₀| := by
    calc Real.sqrt n * |v x₀|
        = |Real.sqrt n * v x₀| := by
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      _ = |∑ i : Fin n, huangSign x₀ i * v (Function.update x₀ i (!(x₀ i)))| := by
          rw [← heig_x₀, mulVec_huangMatrix]
      _ ≤ ∑ i : Fin n, |huangSign x₀ i * v (Function.update x₀ i (!(x₀ i)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin n, |v (Function.update x₀ i (!(x₀ i)))| := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [abs_mul, abs_huangSign, one_mul]
      _ = ∑ i ∈ hypercubeNeighbors H x₀, |v (Function.update x₀ i (!(x₀ i)))| := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
          have hnot : Function.update x₀ i (!(x₀ i)) ∉ H := by
            simpa [hypercubeNeighbors] using hi
          rw [hvH _ hnot, abs_zero]
      _ ≤ ∑ _i ∈ hypercubeNeighbors H x₀, |v x₀| :=
          Finset.sum_le_sum fun i _ => hx₀_max _ (Finset.mem_univ _)
      _ = ((hypercubeNeighbors H x₀).card : ℝ) * |v x₀| := by
          rw [Finset.sum_const, nsmul_eq_mul]
  exact le_of_mul_le_mul_right hbound hvx₀_pos

/-- **Huang's Induced Hypercube Subgraph Theorem** ([Huang2019], Theorem 1.1), integer form:
every induced subgraph `H` of `Q_n` with `2 ^ n < 2 * H.card` contains a vertex whose squared
induced degree is at least `n`. -/
theorem huang_induced_subgraph {H : Finset (BitString n)} (hH : 2 ^ n < 2 * H.card) :
    ∃ x ∈ H, n ≤ (hypercubeNeighbors H x).card ^ 2 := by
  obtain ⟨x, hxH, hsqrt⟩ := huang_induced_subgraph_sqrt hH
  refine ⟨x, hxH, ?_⟩
  have hreal : (n : ℝ) ≤ ((hypercubeNeighbors H x).card : ℝ) ^ 2 := by
    calc (n : ℝ)
        = Real.sqrt n ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg n)).symm
      _ ≤ ((hypercubeNeighbors H x).card : ℝ) ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
  exact_mod_cast hreal

/-! ## Huang's Sensitivity Theorem for Boolean functions -/

/-- Parity of the Hamming weight of a bit string as a `Bool`. -/
private def parityBool (x : BitString n) : Bool :=
  decide ((Finset.univ.filter fun i => x i = true).card % 2 = 1)

private theorem pmOne_parityBool (x : BitString n) :
    pmOne (parityBool x) = chi Finset.univ x := by
  rw [chi_univ_eq_neg_one_pow]
  unfold parityBool pmOne
  set k := (Finset.univ.filter fun i => x i = true).card
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · simp [hm, ← two_mul, pow_mul]
  · simp [hm, pow_succ, pow_mul]

private theorem parityBool_update (x : BitString n) (i : Fin n) :
    parityBool (Function.update x i (!(x i))) = !(parityBool x) := by
  have hpm : pmOne (parityBool (Function.update x i (!(x i)))) = pmOne (!(parityBool x)) := by
    rw [pmOne_parityBool, pmOne_not, pmOne_parityBool, chi_update_of_mem (Finset.mem_univ i)]
  cases h1 : parityBool (Function.update x i (!(x i))) <;> cases h2 : parityBool x
  · rw [h1, h2] at hpm; norm_num [pmOne] at hpm
  · rfl
  · rfl
  · rw [h1, h2] at hpm; norm_num [pmOne] at hpm

/-- If a `d`-bit Boolean function has nonzero top-degree Fourier coefficient, then `d ≤ s(f)²`. -/
private theorem card_le_sensitivity_sq_of_fourierCoeff_univ_ne_zero {d : ℕ}
    {f : BooleanFunction d} (htop : fourierCoeff (fun x => pmOne (f x)) Finset.univ ≠ 0) :
    d ≤ sensitivity f ^ 2 := by
  let g : BooleanFunction d := fun x => xor (f x) (parityBool x)
  have hsum_ne : ∑ x : BitString d, pmOne (g x) ≠ 0 := by
    intro hzero
    apply htop
    unfold fourierCoeff
    have hprod : ∑ x : BitString d, pmOne (f x) * chi Finset.univ x =
        ∑ x : BitString d, pmOne (g x) :=
      Finset.sum_congr rfl fun x _ => by
        rw [← pmOne_parityBool, ← pmOne_xor]
    rw [hprod, hzero, mul_zero]
  let H₀ := Finset.univ.filter fun x : BitString d => g x = false
  let H₁ := Finset.univ.filter fun x : BitString d => g x = true
  have hcard_add : H₀.card + H₁.card = 2 ^ d := by
    have hdisj : Disjoint H₀ H₁ := by
      rw [Finset.disjoint_left]
      intro x hx0 hx1
      have h0 : g x = false := (Finset.mem_filter.mp hx0).2
      have h1 : g x = true := (Finset.mem_filter.mp hx1).2
      rw [h0] at h1
      exact Bool.false_ne_true h1
    have hunion : H₀ ∪ H₁ = Finset.univ := by
      ext x
      simp only [H₀, H₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases g x <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  have hcard_ne : H₀.card ≠ H₁.card := by
    intro heq
    apply hsum_ne
    have hsum : ∑ x : BitString d, pmOne (g x) = (H₀.card : ℝ) - (H₁.card : ℝ) := by
      have hdisj : Disjoint H₀ H₁ := by
        rw [Finset.disjoint_left]
        intro x hx0 hx1
        have h0 := (Finset.mem_filter.mp hx0).2
        have h1 := (Finset.mem_filter.mp hx1).2
        rw [h0] at h1; exact Bool.false_ne_true h1
      have hunion : H₀ ∪ H₁ = Finset.univ := by
        ext x; simp only [H₀, H₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        cases g x <;> simp
      rw [← hunion, Finset.sum_union hdisj]
      have s0 : ∑ x ∈ H₀, pmOne (g x) = (H₀.card : ℝ) := by
        calc ∑ x ∈ H₀, pmOne (g x)
            = ∑ _x ∈ H₀, (1 : ℝ) :=
              Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2, pmOne_false]
          _ = (H₀.card : ℝ) := by simp
      have s1 : ∑ x ∈ H₁, pmOne (g x) = -(H₁.card : ℝ) := by
        calc ∑ x ∈ H₁, pmOne (g x)
            = ∑ _x ∈ H₁, (-1 : ℝ) :=
              Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2, pmOne_true]
          _ = -(H₁.card : ℝ) := by simp
      rw [s0, s1]; ring
    rw [hsum, heq, sub_self]
  have hnb_eq (b : Bool) {x : BitString d} (hx : g x = b) :
      hypercubeNeighbors (Finset.univ.filter fun y => g y = b) x = sensitiveCoords f x := by
    ext i
    simp only [hypercubeNeighbors, sensitiveCoords, Finset.mem_filter, Finset.mem_univ, true_and,
      IsSensitiveCoord]
    rw [← hx]
    dsimp only [g]
    rw [parityBool_update]
    cases f (Function.update x i (!(x i))) <;> cases f x <;> cases parityBool x <;> simp
  have hbig : ∃ b : Bool, 2 ^ d < 2 * (Finset.univ.filter fun y : BitString d => g y = b).card := by
    rcases lt_or_gt_of_ne hcard_ne with hlt | hgt
    · exact ⟨true, by change 2 ^ d < 2 * H₁.card; omega⟩
    · exact ⟨false, by change 2 ^ d < 2 * H₀.card; omega⟩
  obtain ⟨b, hb⟩ := hbig
  obtain ⟨x, hxmem, hdeg⟩ := huang_induced_subgraph hb
  have hx : g x = b := (Finset.mem_filter.mp hxmem).2
  rw [hnb_eq b hx] at hdeg
  exact hdeg.trans (Nat.pow_le_pow_left (sensitivityAt_le_sensitivity f x) 2)

/-- Joining a fixing outside `S` and an assignment on `S` (indexed by `e : Fin d ≃ S`) into a full
`BitString n`. -/
private def joinSubcube {S : Finset (Fin n)} {d : ℕ} (e : Fin d ≃ S)
    (z : {j : Fin n // j ∉ S} → Bool) (u : BitString d) : BitString n :=
  fun j => if hj : j ∈ S then u (e.symm ⟨j, hj⟩) else z ⟨j, hj⟩

private def joinSubcubeEquiv {S : Finset (Fin n)} {d : ℕ} (e : Fin d ≃ S) :
    (({j : Fin n // j ∉ S} → Bool) × BitString d) ≃ BitString n where
  toFun p := joinSubcube e p.1 p.2
  invFun x := (fun j => x j.val, fun k => x (e k).val)
  left_inv p := by
    rcases p with ⟨z, u⟩
    ext j
    · simp [joinSubcube, j.property]
    · simp [joinSubcube, (e j).property]
  right_inv x := by
    funext j
    by_cases hj : j ∈ S
    · simp [joinSubcube, hj]
    · simp [joinSubcube, hj]

/-- **Huang's Sensitivity Theorem** ([Huang2019], Corollary 1.2):
the Fourier degree (real multilinear polynomial degree) of any Boolean function is bounded by the
square of its sensitivity: `fourierDegree f ≤ sensitivity f ^ 2`. -/
theorem fourierDegree_le_sensitivity_sq (f : BooleanFunction n) :
    fourierDegree f ≤ sensitivity f ^ 2 := by
  obtain ⟨S, hSne, hScard⟩ := exists_fourierCoeff_ne_zero_card_eq f
  set d := fourierDegree f
  let e : Fin d ≃ S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hScard])).symm
  have hsum_eq :
      ∑ z : {j : Fin n // j ∉ S} → Bool,
        ∑ u : BitString d, pmOne (f (joinSubcube e z u)) * chi Finset.univ u =
        ∑ x : BitString n, pmOne (f x) * chi S x := by
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (joinSubcubeEquiv e) _ _ fun ⟨z, u⟩ => ?_
    change pmOne (f (joinSubcube e z u)) * chi Finset.univ u =
      pmOne (f (joinSubcube e z u)) * chi S (joinSubcube e z u)
    congr 1
    unfold chi
    rw [← Finset.prod_coe_sort S]
    refine Fintype.prod_equiv e _ _ fun k => ?_
    simp [joinSubcube, (e k).property]
  have hex_z : ∃ z : {j : Fin n // j ∉ S} → Bool,
      fourierCoeff (fun u => pmOne (f (joinSubcube e z u))) Finset.univ ≠ 0 := by
    by_contra hall
    apply hSne
    unfold fourierCoeff
    have hzero : ∑ z : {j : Fin n // j ∉ S} → Bool,
        ∑ u : BitString d, pmOne (f (joinSubcube e z u)) * chi Finset.univ u = 0 := by
      refine Finset.sum_eq_zero fun z _ => ?_
      by_contra hne_z
      apply hall
      refine ⟨z, ?_⟩
      unfold fourierCoeff
      exact mul_ne_zero (inv_ne_zero (pow_ne_zero d (by norm_num))) hne_z
    rw [← hsum_eq, hzero, mul_zero]
  obtain ⟨z, hz⟩ := hex_z
  let f' : BooleanFunction d := fun u => f (joinSubcube e z u)
  have hd_le : d ≤ sensitivity f' ^ 2 :=
    card_le_sensitivity_sq_of_fourierCoeff_univ_ne_zero hz
  have hsens_le : sensitivity f' ≤ sensitivity f := by
    refine Finset.sup_le fun u _ => ?_
    let x := joinSubcube e z u
    have hinj : Function.Injective fun k : Fin d => (e k).val := fun k₁ k₂ h =>
      e.injective (Subtype.ext h)
    have hmap : ∀ k ∈ sensitiveCoords f' u, (e k).val ∈ sensitiveCoords f x := by
      intro k hk
      rw [mem_sensitiveCoords] at hk ⊢
      have hupd : joinSubcube e z (Function.update u k (!(u k))) =
          Function.update x (e k).val (!(x (e k).val)) := by
        funext j
        by_cases hj : j ∈ S
        · by_cases hje : j = (e k).val
          · subst hje
            simp [joinSubcube, x, hj]
          · have hne : e.symm ⟨j, hj⟩ ≠ k := fun heq => by
              apply hje
              have := congrArg (fun a => (e a).val) heq
              simpa using this
            simp [joinSubcube, x, hj, hje, hne]
        · have hje : j ≠ (e k).val := fun h => hj (h ▸ (e k).property)
          simp [joinSubcube, x, hj, hje]
      unfold IsSensitiveCoord at hk ⊢
      dsimp only [f'] at hk
      rwa [hupd] at hk
    have hcard_le : sensitivityAt f' u ≤ sensitivityAt f x := by
      unfold sensitivityAt
      rw [← Finset.card_image_of_injective (sensitiveCoords f' u) hinj]
      exact Finset.card_le_card fun i hi => by
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
        exact hmap k hk
    exact hcard_le.trans (sensitivityAt_le_sensitivity f x)
  exact hd_le.trans (Nat.pow_le_pow_left hsens_le 2)

/-- **Huang's Sensitivity Theorem** ([Huang2019], Corollary 1.2), square-root form:
`√(deg(f)) ≤ s(f)` for every Boolean function `f`. -/
theorem sqrt_fourierDegree_le_sensitivity (f : BooleanFunction n) :
    Real.sqrt (fourierDegree f) ≤ (sensitivity f : ℝ) := by
  have hsq : (fourierDegree f : ℝ) ≤ (sensitivity f : ℝ) ^ 2 := by
    exact_mod_cast fourierDegree_le_sensitivity_sq f
  calc Real.sqrt (fourierDegree f)
      ≤ Real.sqrt ((sensitivity f : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = (sensitivity f : ℝ) := Real.sqrt_sq (Nat.cast_nonneg _)

end QueryComplexity

end Cslib
