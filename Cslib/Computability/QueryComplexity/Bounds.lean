/-
Copyright (c) 2026 Coleman Maher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Coleman Maher
-/

module

public import Cslib.Computability.QueryComplexity.DecisionTree

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

/-!
# Polynomial relationships between Boolean query complexity measures

This file proves the classical polynomial bounds connecting sensitivity `s(f)`, block sensitivity
`bs(f)`, certificate complexity `C(f)`, and deterministic decision tree complexity `D(f)` for any
Boolean function `f : BitString n → Bool`:

- **Nisan's Theorem** ([Nisan1989]):
  `C_b(f) ≤ s_{!b}(f) * bs_b(f)`, `C(f) ≤ s(f) * bs(f)`, and `C(f) ≤ bs(f) ^ 2`.
- **Nisan's Monotone Function Theorem** ([Nisan1989]):
  for every monotone Boolean function `f`, `bs_b(f) = s_b(f)` and `bs(f) = s(f)`, giving
  `C(f) ≤ s(f) ^ 2` and `D(f) ≤ s(f) ^ 3`.
- **Blum–Impagliazzo / Hartmanis–Hemachandra / Tardos / Buhrman–de Wolf Theorem**
  ([BlumImpagliazzo1987], [HartmanisHemachandra1987], [Tardos1989], [BuhrmanDeWolf2002]):
  `D(f) ≤ C_b(f) * bs_{!b}(f)`, `D(f) ≤ C(f) * bs(f)`, `D(f) ≤ C(f) ^ 2`,
  `D(f) ≤ s(f) * bs(f) ^ 2`, and `D(f) ≤ bs(f) ^ 3`.

## Main definitions

- `sensitivityOn f b`: one-sided sensitivity `s_b(f)` over inputs with `f x = b`.
- `blockSensitivityOn f b`: one-sided block sensitivity `bs_b(f)` over inputs with `f x = b`.
- `certificateComplexityOn f b`: one-sided certificate complexity `C_b(f)` over inputs with
  `f x = b`.

## Main results

- `certificateComplexityOn_le_sensitivityOn_mul_blockSensitivityOn`: `C_b(f) ≤ s_{!b}(f) * bs_b(f)`.
- `certificateComplexity_le_sensitivity_mul_blockSensitivity`: `C(f) ≤ s(f) * bs(f)`.
- `certificateComplexity_le_blockSensitivity_sq`: `C(f) ≤ bs(f) ^ 2`.
- `blockSensitivityOn_eq_sensitivityOn_of_monotone`: `Monotone f → bs_b(f) = s_b(f)`.
- `blockSensitivity_eq_sensitivity_of_monotone`: `Monotone f → bs(f) = s(f)`.
- `decisionTreeComplexity_le_certificateComplexityOn_mul_blockSensitivityOn`:
  `D(f) ≤ C_b(f) * bs_{!b}(f)`.
- `decisionTreeComplexity_le_certificateComplexity_mul_blockSensitivity`: `D(f) ≤ C(f) * bs(f)`.
- `decisionTreeComplexity_le_certificateComplexity_sq`: `D(f) ≤ C(f) ^ 2`.
- `decisionTreeComplexity_le_sensitivity_mul_blockSensitivity_sq`: `D(f) ≤ s(f) * bs(f) ^ 2`.
- `decisionTreeComplexity_le_blockSensitivity_cube`: `D(f) ≤ bs(f) ^ 3`.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09], Chapter 12.
* [M. Blum, R. Impagliazzo, *Generic Oracles and Oracle Classes*][BlumImpagliazzo1987]
* [H. Buhrman, R. de Wolf, *Complexity measures and decision tree complexity:
  a survey*][BuhrmanDeWolf2002]
* [J. Hartmanis, L. Hemachandra, *One-way functions, robustness, and the non-isomorphism of
  NP-complete sets*][HartmanisHemachandra1987]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012], Chapter 14.
* [N. Nisan, *CREW PRAMs and decision trees*][Nisan1989]
* [G. Tardos, *Query complexity, or why is it difficult to separate NP^A ∩ coNP^A from P^A by
  random oracles A?*][Tardos1989]
-/

@[expose] public section

namespace Cslib

namespace QueryComplexity

open BitString

variable {n : ℕ}

/-! ## One-sided complexity measures -/

/-- One-sided sensitivity `s_b(f)`: maximum of `s(f, x)` over all inputs with `f x = b`. -/
def sensitivityOn (f : BooleanFunction n) (b : Bool) : ℕ :=
  (Finset.univ.filter fun x => f x = b).sup (sensitivityAt f)

/-- One-sided block sensitivity `bs_b(f)`: maximum of `bs(f, x)` over inputs with `f x = b`. -/
def blockSensitivityOn (f : BooleanFunction n) (b : Bool) : ℕ :=
  (Finset.univ.filter fun x => f x = b).sup (blockSensitivityAt f)

/-- One-sided certificate complexity `C_b(f)`: maximum of `C(f, x)` over inputs with `f x = b`. -/
def certificateComplexityOn (f : BooleanFunction n) (b : Bool) : ℕ :=
  (Finset.univ.filter fun x => f x = b).sup (certificateComplexityAt f)

theorem sensitivityAt_le_sensitivityOn {f : BooleanFunction n} {x : BitString n} {b : Bool}
    (hx : f x = b) : sensitivityAt f x ≤ sensitivityOn f b :=
  Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)

theorem blockSensitivityAt_le_blockSensitivityOn {f : BooleanFunction n} {x : BitString n}
    {b : Bool} (hx : f x = b) : blockSensitivityAt f x ≤ blockSensitivityOn f b :=
  Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)

theorem certificateComplexityAt_le_certificateComplexityOn {f : BooleanFunction n}
    {x : BitString n} {b : Bool} (hx : f x = b) :
    certificateComplexityAt f x ≤ certificateComplexityOn f b :=
  Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)

theorem sensitivityOn_le_sensitivity (f : BooleanFunction n) (b : Bool) :
    sensitivityOn f b ≤ sensitivity f :=
  Finset.sup_le fun x _ => sensitivityAt_le_sensitivity f x

theorem blockSensitivityOn_le_blockSensitivity (f : BooleanFunction n) (b : Bool) :
    blockSensitivityOn f b ≤ blockSensitivity f :=
  Finset.sup_le fun x _ => blockSensitivityAt_le_blockSensitivity f x

theorem certificateComplexityOn_le_certificateComplexity (f : BooleanFunction n) (b : Bool) :
    certificateComplexityOn f b ≤ certificateComplexity f :=
  Finset.sup_le fun x _ => certificateComplexityAt_le_certificateComplexity f x

private theorem sup_univ_eq_max_filter (f : BooleanFunction n) (m : BitString n → ℕ) :
    Finset.univ.sup m =
      max ((Finset.univ.filter fun x => f x = false).sup m)
        ((Finset.univ.filter fun x => f x = true).sup m) := by
  apply le_antisymm
  · refine Finset.sup_le fun x _ => ?_
    cases hx : f x with
    | false =>
      exact le_max_of_le_left (Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩))
    | true =>
      exact le_max_of_le_right (Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩))
  · exact max_le
      (Finset.sup_le fun x _ => Finset.le_sup (Finset.mem_univ x))
      (Finset.sup_le fun x _ => Finset.le_sup (Finset.mem_univ x))

theorem sensitivity_eq_max_sensitivityOn (f : BooleanFunction n) :
    sensitivity f = max (sensitivityOn f false) (sensitivityOn f true) :=
  sup_univ_eq_max_filter f (sensitivityAt f)

theorem blockSensitivity_eq_max_blockSensitivityOn (f : BooleanFunction n) :
    blockSensitivity f = max (blockSensitivityOn f false) (blockSensitivityOn f true) :=
  sup_univ_eq_max_filter f (blockSensitivityAt f)

theorem certificateComplexity_eq_max_certificateComplexityOn (f : BooleanFunction n) :
    certificateComplexity f =
      max (certificateComplexityOn f false) (certificateComplexityOn f true) :=
  sup_univ_eq_max_filter f (certificateComplexityAt f)

theorem sensitivityOn_le_blockSensitivityOn (f : BooleanFunction n) (b : Bool) :
    sensitivityOn f b ≤ blockSensitivityOn f b :=
  Finset.sup_mono_fun fun x _ => sensitivityAt_le_blockSensitivityAt f x

theorem blockSensitivityOn_le_certificateComplexityOn (f : BooleanFunction n) (b : Bool) :
    blockSensitivityOn f b ≤ certificateComplexityOn f b :=
  Finset.sup_mono_fun fun x _ => blockSensitivityAt_le_certificateComplexityAt f x

/-! ### Negation and input-complement dualities -/

@[simp]
theorem sensitivityAt_not (f : BooleanFunction n) (x : BitString n) :
    sensitivityAt (fun y => !(f y)) x = sensitivityAt f x := by
  have h : sensitiveCoords (fun y => !(f y)) x = sensitiveCoords f x := by
    ext i; simp [IsSensitiveCoord]
  simp [sensitivityAt, h]

@[simp]
theorem blockSensitivityAt_not (f : BooleanFunction n) (x : BitString n) :
    blockSensitivityAt (fun y => !(f y)) x = blockSensitivityAt f x := by
  have h : sensitiveFamilies (fun y => !(f y)) x = sensitiveFamilies f x := by
    ext F; simp [IsSensitiveFamily, IsSensitiveBlock]
  simp [blockSensitivityAt, h]

@[simp]
theorem certificateComplexityAt_not (f : BooleanFunction n) (x : BitString n) :
    certificateComplexityAt (fun y => !(f y)) x = certificateComplexityAt f x := by
  have h : (Finset.univ.filter (IsCertificate (fun y => !(f y)) x)) =
      (Finset.univ.filter (IsCertificate f x)) := by
    ext S
    simp [IsCertificate]
  simp [certificateComplexityAt, h]

@[simp]
theorem sensitivityOn_not (f : BooleanFunction n) (b : Bool) :
    sensitivityOn (fun y => !(f y)) b = sensitivityOn f (!b) := by
  have hfilt : (Finset.univ.filter fun x => (!(f x)) = b) =
      (Finset.univ.filter fun x => f x = !b) := by
    ext x; cases f x <;> cases b <;> simp
  unfold sensitivityOn
  rw [hfilt]
  exact Finset.sup_congr rfl fun x _ => sensitivityAt_not f x

@[simp]
theorem blockSensitivityOn_not (f : BooleanFunction n) (b : Bool) :
    blockSensitivityOn (fun y => !(f y)) b = blockSensitivityOn f (!b) := by
  have hfilt : (Finset.univ.filter fun x => (!(f x)) = b) =
      (Finset.univ.filter fun x => f x = !b) := by
    ext x; cases f x <;> cases b <;> simp
  unfold blockSensitivityOn
  rw [hfilt]
  exact Finset.sup_congr rfl fun x _ => blockSensitivityAt_not f x

@[simp]
theorem certificateComplexityOn_not (f : BooleanFunction n) (b : Bool) :
    certificateComplexityOn (fun y => !(f y)) b = certificateComplexityOn f (!b) := by
  have hfilt : (Finset.univ.filter fun x => (!(f x)) = b) =
      (Finset.univ.filter fun x => f x = !b) := by
    ext x; cases f x <;> cases b <;> simp
  unfold certificateComplexityOn
  rw [hfilt]
  exact Finset.sup_congr rfl fun x _ => certificateComplexityAt_not f x

@[simp]
theorem sensitivity_not (f : BooleanFunction n) :
    sensitivity (fun y => !(f y)) = sensitivity f :=
  Finset.sup_congr rfl fun x _ => sensitivityAt_not f x

@[simp]
theorem blockSensitivity_not (f : BooleanFunction n) :
    blockSensitivity (fun y => !(f y)) = blockSensitivity f :=
  Finset.sup_congr rfl fun x _ => blockSensitivityAt_not f x

@[simp]
theorem certificateComplexity_not (f : BooleanFunction n) :
    certificateComplexity (fun y => !(f y)) = certificateComplexity f :=
  Finset.sup_congr rfl fun x _ => certificateComplexityAt_not f x

/-! ## Nisan's Theorem: `C(f) ≤ s(f) * bs(f) ≤ bs(f) ^ 2` -/

/-- Every sensitive block contains a minimal sensitive block. -/
theorem exists_isMinimalSensitiveBlock_subset {f : BooleanFunction n} {x : BitString n}
    {B : Block n} (hB : IsSensitiveBlock f x B) :
    ∃ B' ⊆ B, IsMinimalSensitiveBlock f x B' := by
  classical
  induction hcard : B.card using Nat.strong_induction_on generalizing B with
  | _ k ih =>
    by_cases hmin : ∀ C ⊂ B, ¬ IsSensitiveBlock f x C
    · exact ⟨B, Finset.Subset.refl B, hB, hmin⟩
    · have hex : ∃ C ⊂ B, IsSensitiveBlock f x C := by
        by_contra hnone
        exact hmin fun C hCB hC => hnone ⟨C, hCB, hC⟩
      obtain ⟨C, hCB, hC⟩ := hex
      have hlt : C.card < k := hcard ▸ Finset.card_lt_card hCB
      obtain ⟨B', hB'C, hB'min⟩ := ih C.card hlt hC rfl
      exact ⟨B', hB'C.trans hCB.subset, hB'min⟩

/-- A minimal sensitive block is always nonempty. -/
theorem IsMinimalSensitiveBlock.nonempty {f : BooleanFunction n} {x : BitString n} {B : Block n}
    (hB : IsMinimalSensitiveBlock f x B) : B.Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  subst hemp
  exact hB.1 (by simp)

/-- One-sided size bound for a minimal sensitive block: `|B| ≤ s_{!(f x)}(f)`. -/
theorem IsMinimalSensitiveBlock.card_le_sensitivityOn {f : BooleanFunction n} {x : BitString n}
    {B : Block n} (hB : IsMinimalSensitiveBlock f x B) :
    B.card ≤ sensitivityOn f (!(f x)) := by
  have hflip : f (flipBlock B x) = !(f x) := by
    have hne : f (flipBlock B x) ≠ f x := hB.1
    cases h1 : f (flipBlock B x) <;> cases h2 : f x <;> simp_all
  exact (card_le_sensitivityAt fun _ hi => hB.isSensitiveCoord_flipBlock hi).trans
    (sensitivityAt_le_sensitivityOn hflip)

/-- A family of pairwise disjoint minimal sensitive blocks for `f` at `x`. -/
def IsMinimalSensitiveFamily (f : BooleanFunction n) (x : BitString n)
    (F : Finset (Block n)) : Prop :=
  (∀ B ∈ F, IsMinimalSensitiveBlock f x B) ∧ (F : Set (Block n)).PairwiseDisjoint id

instance (f : BooleanFunction n) (x : BitString n) (F : Finset (Block n)) :
    Decidable (IsMinimalSensitiveFamily f x F) :=
  decidable_of_iff
    ((∀ B ∈ F, IsMinimalSensitiveBlock f x B) ∧ ∀ P ∈ F, ∀ Q ∈ F, P ≠ Q → Disjoint P Q) Iff.rfl

theorem IsMinimalSensitiveFamily.isSensitiveFamily {f : BooleanFunction n} {x : BitString n}
    {F : Finset (Block n)} (hF : IsMinimalSensitiveFamily f x F) : IsSensitiveFamily f x F :=
  ⟨fun B hB => (hF.1 B hB).1, hF.2⟩

/-- Pointwise asymmetric Nisan bound: `C(f, x) ≤ s_{!(f x)}(f) * bs(f, x)`. -/
theorem certificateComplexityAt_le_sensitivityOn_mul_blockSensitivityAt (f : BooleanFunction n)
    (x : BitString n) :
    certificateComplexityAt f x ≤ sensitivityOn f (!(f x)) * blockSensitivityAt f x := by
  let famSet : Finset (Finset (Block n)) := Finset.univ.filter (IsMinimalSensitiveFamily f x)
  have hne : famSet.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [IsMinimalSensitiveFamily]⟩⟩
  obtain ⟨F, hFmem, hFmax⟩ := Finset.exists_max_image famSet Finset.card hne
  have hF : IsMinimalSensitiveFamily f x F := (Finset.mem_filter.mp hFmem).2
  let S : Finset (Fin n) := F.biUnion id
  have hcert : IsCertificate f x S := by
    intro y hy
    by_contra hne_f
    let D : Block n := Finset.univ.filter fun i => y i ≠ x i
    have hflip : flipBlock D x = y := by
      funext i
      by_cases h : y i = x i
      · have hi : i ∉ D := by simp [D, h]
        rw [flipBlock_apply_of_notMem hi, h]
      · have hi : i ∈ D := by simp [D, h]
        rw [flipBlock_apply_of_mem hi]
        cases hyi : y i <;> cases hxi : x i <;> simp_all
    have hDsens : IsSensitiveBlock f x D := by
      unfold IsSensitiveBlock
      rw [hflip]
      exact hne_f
    obtain ⟨D', hD'sub, hD'min⟩ := exists_isMinimalSensitiveBlock_subset hDsens
    have hD'disj : ∀ B ∈ F, Disjoint D' B := by
      intro B hB
      rw [Finset.disjoint_left]
      intro i hiD' hiB
      have hiD : i ∈ D := hD'sub hiD'
      have hiS : i ∈ S := Finset.mem_biUnion.mpr ⟨B, hB, hiB⟩
      exact (Finset.mem_filter.mp hiD).2 (hy i hiS)
    have hD'notMem : D' ∉ F := by
      intro hmem
      have hdisj : Disjoint D' D' := hD'disj D' hmem
      have hemp : D' = ∅ := Finset.bot_eq_empty ▸ disjoint_self.mp hdisj
      exact hD'min.nonempty.ne_empty hemp
    have hins : IsMinimalSensitiveFamily f x (insert D' F) := by
      refine ⟨fun B hB => ?_, fun P hP Q hQ hPQ => ?_⟩
      · rcases Finset.mem_insert.mp hB with rfl | hBF
        · exact hD'min
        · exact hF.1 B hBF
      · rcases Finset.mem_insert.mp hP with rfl | hPF <;>
          rcases Finset.mem_insert.mp hQ with rfl | hQF
        · exact (hPQ rfl).elim
        · exact hD'disj Q hQF
        · exact (hD'disj P hPF).symm
        · exact hF.2 hPF hQF hPQ
    have hle := hFmax (insert D' F) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hins⟩)
    rw [Finset.card_insert_of_notMem hD'notMem] at hle
    omega
  have hScard : S.card ≤ sensitivityOn f (!(f x)) * F.card := by
    calc S.card
        ≤ ∑ B ∈ F, B.card := Finset.card_biUnion_le
      _ ≤ ∑ _B ∈ F, sensitivityOn f (!(f x)) :=
          Finset.sum_le_sum fun B hB => (hF.1 B hB).card_le_sensitivityOn
      _ = F.card * sensitivityOn f (!(f x)) := by simp
      _ = sensitivityOn f (!(f x)) * F.card := Nat.mul_comm _ _
  calc certificateComplexityAt f x
      ≤ S.card := certificateComplexityAt_le hcert
    _ ≤ sensitivityOn f (!(f x)) * F.card := hScard
    _ ≤ sensitivityOn f (!(f x)) * blockSensitivityAt f x :=
        Nat.mul_le_mul_left _ (card_le_blockSensitivityAt hF.isSensitiveFamily)

/-- One-sided Nisan Theorem ([Nisan1989]): `C_b(f) ≤ s_{!b}(f) * bs_b(f)`. -/
theorem certificateComplexityOn_le_sensitivityOn_mul_blockSensitivityOn (f : BooleanFunction n)
    (b : Bool) :
    certificateComplexityOn f b ≤ sensitivityOn f (!b) * blockSensitivityOn f b := by
  refine Finset.sup_le fun x hx => ?_
  have hfx : f x = b := (Finset.mem_filter.mp hx).2
  calc certificateComplexityAt f x
      ≤ sensitivityOn f (!(f x)) * blockSensitivityAt f x :=
        certificateComplexityAt_le_sensitivityOn_mul_blockSensitivityAt f x
    _ = sensitivityOn f (!b) * blockSensitivityAt f x := by rw [hfx]
    _ ≤ sensitivityOn f (!b) * blockSensitivityOn f b :=
        Nat.mul_le_mul_left _ (blockSensitivityAt_le_blockSensitivityOn hfx)

/-- Pointwise Nisan Theorem ([Nisan1989]): `C(f, x) ≤ s(f) * bs(f, x)`. -/
theorem certificateComplexityAt_le_sensitivity_mul_blockSensitivityAt (f : BooleanFunction n)
    (x : BitString n) :
    certificateComplexityAt f x ≤ sensitivity f * blockSensitivityAt f x :=
  (certificateComplexityAt_le_sensitivityOn_mul_blockSensitivityAt f x).trans
    (Nat.mul_le_mul_right _ (sensitivityOn_le_sensitivity f (!(f x))))

/-- Nisan's Theorem ([Nisan1989]): `C(f) ≤ s(f) * bs(f)`. -/
theorem certificateComplexity_le_sensitivity_mul_blockSensitivity (f : BooleanFunction n) :
    certificateComplexity f ≤ sensitivity f * blockSensitivity f :=
  Finset.sup_le fun x _ =>
    (certificateComplexityAt_le_sensitivity_mul_blockSensitivityAt f x).trans
      (Nat.mul_le_mul_left _ (blockSensitivityAt_le_blockSensitivity f x))

/-- Corollary of Nisan's Theorem: `C(f) ≤ bs(f) ^ 2`. -/
theorem certificateComplexity_le_blockSensitivity_sq (f : BooleanFunction n) :
    certificateComplexity f ≤ blockSensitivity f ^ 2 := by
  rw [sq]
  exact (certificateComplexity_le_sensitivity_mul_blockSensitivity f).trans
    (Nat.mul_le_mul_right _ (sensitivity_le_blockSensitivity f))

/-! ## Nisan's Monotone Function Theorem: `bs(f) = s(f)` -/

private theorem eq_false_of_mem_minimalSensitiveBlock_of_monotone {f : BooleanFunction n}
    (hf : Monotone f) {x : BitString n} (hx : f x = false) {B : Block n}
    (hB : IsMinimalSensitiveBlock f x B) {i : Fin n} (hi : i ∈ B) : x i = false := by
  by_contra hne
  have hxi : x i = true := by cases h : x i <;> simp_all
  have hle : flipBlock B x ≤ flipBlock (B.erase i) x := by
    intro j
    by_cases hji : j = i
    · subst hji
      rw [flipBlock_apply_of_mem hi, flipBlock_apply_of_notMem (Finset.notMem_erase _ _), hxi]
      simp
    · by_cases hjB : j ∈ B
      · rw [flipBlock_apply_of_mem hjB,
          flipBlock_apply_of_mem (Finset.mem_erase.mpr ⟨hji, hjB⟩)]
      · rw [flipBlock_apply_of_notMem hjB,
          flipBlock_apply_of_notMem (fun h => hjB (Finset.mem_of_mem_erase h))]
  have hflipB : f (flipBlock B x) = true := by
    have hsens : f (flipBlock B x) ≠ f x := hB.1
    rw [hx] at hsens
    cases h : f (flipBlock B x) <;> simp_all
  have hflipE : f (flipBlock (B.erase i) x) = true := by
    have hmono := hf hle
    rw [hflipB] at hmono
    cases h : f (flipBlock (B.erase i) x) with
    | true => rfl
    | false =>
      rw [h] at hmono
      exact (Bool.false_ne_true (le_antisymm (Bool.false_le _) hmono)).elim
  exact hB.not_isSensitiveBlock_erase hi (by unfold IsSensitiveBlock; rw [hflipE, hx]; decide)

private theorem blockSensitivityOn_false_le_sensitivityOn_false_of_monotone
    {f : BooleanFunction n} (hf : Monotone f) :
    blockSensitivityOn f false ≤ sensitivityOn f false := by
  classical
  refine Finset.sup_le fun x hx => ?_
  have hfx : f x = false := (Finset.mem_filter.mp hx).2
  refine Finset.sup_le fun F hFmem => ?_
  have hF : IsSensitiveFamily f x F := mem_sensitiveFamilies.mp hFmem
  have hmin_ex : ∀ B ∈ F, ∃ B' ⊆ B, IsMinimalSensitiveBlock f x B' :=
    fun B hB => exists_isMinimalSensitiveBlock_subset (hF.1 B hB)
  let shrink (B : Block n) : Block n :=
    if hB : B ∈ F then Classical.choose (hmin_ex B hB) else ∅
  have hshrink_sub {B : Block n} (hB : B ∈ F) : shrink B ⊆ B := by
    simpa [shrink, hB] using (Classical.choose_spec (hmin_ex B hB)).1
  have hshrink_min {B : Block n} (hB : B ∈ F) : IsMinimalSensitiveBlock f x (shrink B) := by
    simpa [shrink, hB] using (Classical.choose_spec (hmin_ex B hB)).2
  let F' : Finset (Block n) := F.image shrink
  have hshrink_inj : Set.InjOn shrink F := by
    intro P hP Q hQ heq
    by_contra hne
    have hdisj : Disjoint (shrink P) (shrink Q) :=
      Disjoint.mono (hshrink_sub hP) (hshrink_sub hQ) (hF.2 hP hQ hne)
    rw [heq] at hdisj
    exact (hshrink_min hQ).nonempty.ne_empty (Finset.bot_eq_empty ▸ disjoint_self.mp hdisj)
  have hF'card : F'.card = F.card := Finset.card_image_of_injOn hshrink_inj
  have hF'min : ∀ B ∈ F', IsMinimalSensitiveBlock f x B := by
    intro B hB
    obtain ⟨B₀, hB₀, rfl⟩ := Finset.mem_image.mp hB
    exact hshrink_min hB₀
  have hF'disj : (F' : Set (Block n)).PairwiseDisjoint id := by
    intro P hP Q hQ hPQ
    obtain ⟨P₀, hP₀, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨Q₀, hQ₀, rfl⟩ := Finset.mem_image.mp hQ
    have hne₀ : P₀ ≠ Q₀ := fun h => hPQ (congrArg shrink h)
    exact Disjoint.mono (hshrink_sub hP₀) (hshrink_sub hQ₀) (hF.2 hP₀ hQ₀ hne₀)
  by_cases hF'emp : F' = ∅
  · rw [← hF'card, hF'emp]
    simp
  obtain ⟨B₀, hB₀⟩ := Finset.nonempty_of_ne_empty hF'emp
  obtain ⟨i₀, _⟩ := (hF'min B₀ hB₀).nonempty
  let allU : Finset (Block n) :=
    (F'.biUnion id).powerset.filter fun U => f (flipBlock U x) = false
  have hallU_ne : allU.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
    simpa using hfx
  obtain ⟨U, hUmem, hUmax⟩ := Finset.exists_max_image allU Finset.card hallU_ne
  have hUsub : U ⊆ F'.biUnion id := Finset.mem_powerset.mp (Finset.mem_filter.mp hUmem).1
  have hUf : f (flipBlock U x) = false := (Finset.mem_filter.mp hUmem).2
  have hall_false : ∀ i ∈ F'.biUnion id, x i = false := by
    intro i hi
    obtain ⟨B, hBF', hiB⟩ := Finset.mem_biUnion.mp hi
    exact eq_false_of_mem_minimalSensitiveBlock_of_monotone hf hfx (hF'min B hBF') hiB
  let y : BitString n := flipBlock U x
  have hpick : ∀ B ∈ F', ∃ i ∈ B, i ∉ U := by
    intro B hBF'
    by_contra hsub
    have hBU : B ⊆ U := fun i hi => by
      by_contra hiU
      exact hsub ⟨i, hi, hiU⟩
    have hle : flipBlock B x ≤ y := by
      intro j
      dsimp only [y]
      by_cases hjB : j ∈ B
      · rw [flipBlock_apply_of_mem hjB, flipBlock_apply_of_mem (hBU hjB)]
      · rw [flipBlock_apply_of_notMem hjB]
        by_cases hjU : j ∈ U
        · rw [flipBlock_apply_of_mem hjU, hall_false j (hUsub hjU)]
          simp
        · rw [flipBlock_apply_of_notMem hjU]
    have hflipB : f (flipBlock B x) = true := by
      have hsens : f (flipBlock B x) ≠ f x := (hF'min B hBF').1
      rw [hfx] at hsens
      cases h : f (flipBlock B x) <;> simp_all
    have hmono := hf hle
    rw [hflipB, hUf] at hmono
    exact Bool.false_ne_true (le_antisymm (Bool.false_le _) hmono)
  let pick (B : Block n) : Fin n :=
    if hB : B ∈ F' then Classical.choose (hpick B hB) else i₀
  have hpick_mem {B : Block n} (hB : B ∈ F') : pick B ∈ B := by
    simpa [pick, hB] using (Classical.choose_spec (hpick B hB)).1
  have hpick_notU {B : Block n} (hB : B ∈ F') : pick B ∉ U := by
    simpa [pick, hB] using (Classical.choose_spec (hpick B hB)).2
  have hpick_inj : Set.InjOn pick F' := by
    intro P hP Q hQ heq
    by_contra hne
    have hdisj := hF'disj hP hQ hne
    exact Finset.disjoint_left.mp hdisj (hpick_mem hP) (heq ▸ hpick_mem hQ)
  have hpick_sens : ∀ i ∈ F'.image pick, IsSensitiveCoord f y i := by
    intro i hi
    obtain ⟨B, hBF', rfl⟩ := Finset.mem_image.mp hi
    have hiB : pick B ∈ B := hpick_mem hBF'
    have hiU : pick B ∉ U := hpick_notU hBF'
    have hupd : Function.update y (pick B) (!(y (pick B))) = flipBlock (insert (pick B) U) x := by
      funext j
      by_cases hji : j = pick B
      · subst hji
        simp [y, hiU]
      · simp [y, flipBlock, hji]
    unfold IsSensitiveCoord
    rw [hupd, hUf]
    intro hf_eq
    have hins_mem : insert (pick B) U ∈ allU := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hf_eq⟩
      exact Finset.insert_subset (Finset.mem_biUnion.mpr ⟨B, hBF', hiB⟩) hUsub
    have hle := hUmax (insert (pick B) U) hins_mem
    rw [Finset.card_insert_of_notMem hiU] at hle
    omega
  calc F.card
      = F'.card := hF'card.symm
    _ = (F'.image pick).card := (Finset.card_image_of_injOn hpick_inj).symm
    _ ≤ sensitivityAt f y := card_le_sensitivityAt hpick_sens
    _ ≤ sensitivityOn f false := sensitivityAt_le_sensitivityOn hUf

private def dualFun (f : BooleanFunction n) : BooleanFunction n :=
  fun x => !(f fun i => !(x i))

private theorem monotone_dualFun {f : BooleanFunction n} (hf : Monotone f) :
    Monotone (dualFun f) := by
  intro x y hxy
  have hrev : (fun i => !(y i)) ≤ (fun i => !(x i)) := by
    intro i
    have hi := hxy i
    cases hx : x i <;> cases hy : y i <;> simp_all
  have hmono := hf hrev
  unfold dualFun
  cases h1 : f (fun i => !(y i)) <;> cases h2 : f (fun i => !(x i)) <;> simp_all

private theorem flipBlock_compNot (B : Block n) (x : BitString n) :
    flipBlock B (fun i => !(x i)) = fun i => !(flipBlock B x i) := by
  funext i
  by_cases hi : i ∈ B <;> simp [flipBlock, hi]

private theorem sensitivityAt_dualFun (f : BooleanFunction n) (x : BitString n) :
    sensitivityAt (dualFun f) x = sensitivityAt f (fun i => !(x i)) := by
  have h : sensitiveCoords (dualFun f) x = sensitiveCoords f (fun i => !(x i)) := by
    ext i
    simp only [mem_sensitiveCoords, IsSensitiveCoord, dualFun]
    have hupd : (fun j => !(Function.update x i (!(x i)) j)) =
        Function.update (fun j => !(x j)) i (!(!(x i))) := by
      funext j
      by_cases hji : j = i
      · subst hji; simp
      · simp [Function.update_of_ne hji]
    rw [hupd]
    simp
  simp [sensitivityAt, h]

private theorem blockSensitivityAt_dualFun (f : BooleanFunction n) (x : BitString n) :
    blockSensitivityAt (dualFun f) x = blockSensitivityAt f (fun i => !(x i)) := by
  have h : sensitiveFamilies (dualFun f) x = sensitiveFamilies f (fun i => !(x i)) := by
    ext F
    simp only [mem_sensitiveFamilies, IsSensitiveFamily, IsSensitiveBlock, dualFun]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun B hB => ?_, h2⟩
      have hB' := h1 B hB
      rw [← flipBlock_compNot] at hB'
      simpa using hB'
    · rintro ⟨h1, h2⟩
      refine ⟨fun B hB => ?_, h2⟩
      have hB' := h1 B hB
      rw [flipBlock_compNot] at hB'
      simpa using hB'
  simp [blockSensitivityAt, h]

private theorem sensitivityOn_dualFun (f : BooleanFunction n) (b : Bool) :
    sensitivityOn (dualFun f) b = sensitivityOn f (!b) := by
  apply le_antisymm
  · refine Finset.sup_le fun x hx => ?_
    have hfx : f (fun i => !(x i)) = !b := by
      have h := (Finset.mem_filter.mp hx).2
      unfold dualFun at h
      cases h1 : f (fun i => !(x i)) <;> cases b <;> simp_all
    rw [sensitivityAt_dualFun]
    exact sensitivityAt_le_sensitivityOn hfx
  · refine Finset.sup_le fun x hx => ?_
    have hfx : f x = !b := (Finset.mem_filter.mp hx).2
    let x' : BitString n := fun i => !(x i)
    have hx' : dualFun f x' = b := by
      simp [dualFun, x', hfx]
    have hcomp : (fun i => !(x' i)) = x := by funext i; simp [x']
    have hsens : sensitivityAt f x = sensitivityAt (dualFun f) x' := by
      rw [sensitivityAt_dualFun, hcomp]
    rw [hsens]
    exact sensitivityAt_le_sensitivityOn hx'

private theorem blockSensitivityOn_dualFun (f : BooleanFunction n) (b : Bool) :
    blockSensitivityOn (dualFun f) b = blockSensitivityOn f (!b) := by
  apply le_antisymm
  · refine Finset.sup_le fun x hx => ?_
    have hfx : f (fun i => !(x i)) = !b := by
      have h := (Finset.mem_filter.mp hx).2
      unfold dualFun at h
      cases h1 : f (fun i => !(x i)) <;> cases b <;> simp_all
    rw [blockSensitivityAt_dualFun]
    exact blockSensitivityAt_le_blockSensitivityOn hfx
  · refine Finset.sup_le fun x hx => ?_
    have hfx : f x = !b := (Finset.mem_filter.mp hx).2
    let x' : BitString n := fun i => !(x i)
    have hx' : dualFun f x' = b := by
      simp [dualFun, x', hfx]
    have hcomp : (fun i => !(x' i)) = x := by funext i; simp [x']
    have hbs : blockSensitivityAt f x = blockSensitivityAt (dualFun f) x' := by
      rw [blockSensitivityAt_dualFun, hcomp]
    rw [hbs]
    exact blockSensitivityAt_le_blockSensitivityOn hx'

/-- Nisan's Monotone Function Theorem ([Nisan1989]), one-sided form:
for every monotone Boolean function `f` and output bit `b`, `bs_b(f) = s_b(f)`. -/
theorem blockSensitivityOn_eq_sensitivityOn_of_monotone {f : BooleanFunction n}
    (hf : Monotone f) (b : Bool) : blockSensitivityOn f b = sensitivityOn f b := by
  apply le_antisymm _ (sensitivityOn_le_blockSensitivityOn f b)
  cases b with
  | false => exact blockSensitivityOn_false_le_sensitivityOn_false_of_monotone hf
  | true =>
    have h := blockSensitivityOn_false_le_sensitivityOn_false_of_monotone (monotone_dualFun hf)
    simpa [blockSensitivityOn_dualFun, sensitivityOn_dualFun] using h

/-- Nisan's Monotone Function Theorem ([Nisan1989]):
for every monotone Boolean function `f`, `bs(f) = s(f)`. -/
theorem blockSensitivity_eq_sensitivity_of_monotone {f : BooleanFunction n} (hf : Monotone f) :
    blockSensitivity f = sensitivity f := by
  rw [blockSensitivity_eq_max_blockSensitivityOn, sensitivity_eq_max_sensitivityOn,
    blockSensitivityOn_eq_sensitivityOn_of_monotone hf false,
    blockSensitivityOn_eq_sensitivityOn_of_monotone hf true]

/-- For every monotone Boolean function `f`, `C(f) ≤ s(f) ^ 2`. -/
theorem certificateComplexity_le_sensitivity_sq_of_monotone {f : BooleanFunction n}
    (hf : Monotone f) : certificateComplexity f ≤ sensitivity f ^ 2 := by
  rw [← blockSensitivity_eq_sensitivity_of_monotone hf]
  exact certificateComplexity_le_blockSensitivity_sq f

/-! ## Blum–Impagliazzo / Hartmanis–Hemachandra / Tardos Theorem: `D(f) ≤ C(f) * bs(f)` -/

/-- Chain of `false`-forcing certificates previously queried along a decision-tree path. -/
private structure CertChain (f : BooleanFunction n) (ρ : PartialAssignment n)
    (prev : List (PartialAssignment n)) : Prop where
  forces : ∀ C ∈ prev, Forces f C false
  support_sub : ∀ C ∈ prev, support C ⊆ support ρ
  prefix_agree : ∀ (j : Fin prev.length) (i : Fin n) (b : Bool),
    (∃ r : Fin prev.length, r < j ∧ i ∈ support prev[r]) →
    prev[j] i = some b → ρ i = some b

private theorem CertChain.length_le_blockSensitivityAt {f : BooleanFunction n}
    {ρ : PartialAssignment n} {prev : List (PartialAssignment n)}
    (hchain : CertChain f ρ prev) {y : BitString n} (hy : Agrees ρ y) (hfy : f y = true) :
    prev.length ≤ blockSensitivityAt f y := by
  classical
  let blk (j : Fin prev.length) : Block n :=
    (support prev[j]).filter fun i => prev[j] i ≠ some (y i)
  have hblk_sens (j : Fin prev.length) : IsSensitiveBlock f y (blk j) := by
    have hag : Agrees prev[j] (flipBlock (blk j) y) := by
      intro i b hb
      have hi_sup : i ∈ support prev[j] := mem_support.mpr (by simp [hb])
      by_cases hyb : y i = b
      · have hi_not : i ∉ blk j := by
          simp only [blk, Finset.mem_filter, not_and, not_not]
          intro _
          rw [hb, hyb]
        rw [flipBlock_apply_of_notMem hi_not, hyb]
      · have hi_mem : i ∈ blk j := by
          simp only [blk, Finset.mem_filter]
          exact ⟨hi_sup, by rw [hb]; intro h; exact hyb (Option.some.inj h).symm⟩
        rw [flipBlock_apply_of_mem hi_mem]
        cases hyi : y i <;> cases b <;> simp_all
    have hval : f (flipBlock (blk j) y) = false :=
      hchain.forces prev[j] (List.getElem_mem j.isLt) _ hag
    unfold IsSensitiveBlock
    rw [hval, hfy]
    decide
  have hblk_ne (j : Fin prev.length) : (blk j).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    exact hblk_sens j (by simp [hemp])
  have hblk_disj {r j : Fin prev.length} (hlt : r < j) : Disjoint (blk r) (blk j) := by
    rw [Finset.disjoint_left]
    intro i hir hij
    have hir_sup : i ∈ support prev[r] := (Finset.mem_filter.mp hir).1
    have hij_sup : i ∈ support prev[j] := (Finset.mem_filter.mp hij).1
    have hij_ne : prev[j] i ≠ some (y i) := (Finset.mem_filter.mp hij).2
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (mem_support.mp hij_sup)
    have hρi : ρ i = some b := hchain.prefix_agree j i b ⟨r, hlt, hir_sup⟩ hb
    have hyi : y i = b := hy i b hρi
    exact hij_ne (by rw [hb, hyi])
  have hblk_inj : Function.Injective blk := by
    intro r j heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hdisj := hblk_disj hlt
      rw [heq] at hdisj
      exact (hblk_ne j).ne_empty (Finset.bot_eq_empty ▸ disjoint_self.mp hdisj)
    · have hdisj := hblk_disj hgt
      rw [← heq] at hdisj
      exact (hblk_ne r).ne_empty (Finset.bot_eq_empty ▸ disjoint_self.mp hdisj)
  let F : Finset (Block n) := Finset.univ.image blk
  have hF : IsSensitiveFamily f y F := by
    refine ⟨fun B hB => ?_, fun P hP Q hQ hPQ => ?_⟩
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hB
      exact hblk_sens j
    · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hP
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hQ
      have hne : r ≠ j := fun h => hPQ (congrArg blk h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hblk_disj hlt
      · exact (hblk_disj hgt).symm
  calc prev.length
      = Fintype.card (Fin prev.length) := (Fintype.card_fin _).symm
    _ = F.card := by rw [Finset.card_image_of_injective _ hblk_inj, Finset.card_univ]
    _ ≤ blockSensitivityAt f y := card_le_blockSensitivityAt hF

private theorem CertChain.append {f : BooleanFunction n} {ρ ρ' : PartialAssignment n}
    {prev : List (PartialAssignment n)} (hchain : CertChain f ρ prev)
    {x : BitString n} (hx : Agrees ρ x) (hfx : f x = false)
    {S : Finset (Fin n)} (hS : IsCertificate f x S)
    (hext : DecisionTree.Extends ρ ρ') (hsup : support ρ' = support ρ ∪ S) :
    CertChain f ρ' (prev ++ [restrict x S]) := by
  refine ⟨?_, ?_, ?_⟩
  · intro C hC
    rcases List.mem_append.mp hC with hCprev | hCnew
    · exact hchain.forces C hCprev
    · simp only [List.mem_singleton] at hCnew
      subst hCnew
      exact hfx ▸ isCertificate_iff_forces_restrict.mp hS
  · intro C hC
    rcases List.mem_append.mp hC with hCprev | hCnew
    · exact (hchain.support_sub C hCprev).trans (DecisionTree.support_subset_of_extends hext)
    · simp only [List.mem_singleton] at hCnew
      subst hCnew
      rw [support_restrict, hsup]
      exact Finset.subset_union_right
  · intro j i b ⟨r, hrlt, hir⟩ hjb
    change (prev ++ [restrict x S])[j.val] i = some b at hjb
    change i ∈ support (prev ++ [restrict x S])[r.val] at hir
    by_cases hj : j.val < prev.length
    · have hr : r.val < prev.length := lt_trans hrlt hj
      have hj_eq : (prev ++ [restrict x S])[j.val] = prev[j.val] :=
        List.getElem_append_left hj
      have hr_eq : (prev ++ [restrict x S])[r.val] = prev[r.val] :=
        List.getElem_append_left hr
      rw [hj_eq] at hjb
      rw [hr_eq] at hir
      exact hext i b (hchain.prefix_agree ⟨j.val, hj⟩ i b ⟨⟨r.val, hr⟩, hrlt, hir⟩ hjb)
    · have hj_eq_len : j.val = prev.length := by
        have hlt := j.isLt
        simp only [List.length_append, List.length_singleton] at hlt
        omega
      have hr : r.val < prev.length := by omega
      have hr_eq : (prev ++ [restrict x S])[r.val] = prev[r.val] :=
        List.getElem_append_left hr
      rw [hr_eq] at hir
      have hi_ρ : i ∈ support ρ := hchain.support_sub prev[r.val] (List.getElem_mem hr) hir
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (mem_support.mp hi_ρ)
      have hxc : x i = c := hx i c hc
      have hj_val : (prev ++ [restrict x S])[j.val] = restrict x S := by
        simp [hj_eq_len]
      rw [hj_val] at hjb
      dsimp only [restrict] at hjb
      by_cases hiS : i ∈ S
      · simp only [hiS, ↓reduceIte, Option.some.injEq] at hjb
        rw [← hjb, hxc]
        exact hext i c hc
      · simp [hiS] at hjb

private theorem exists_tree_of_certChain (f : BooleanFunction n) :
    ∀ (rem : ℕ) (ρ : PartialAssignment n) (prev : List (PartialAssignment n)),
      CertChain f ρ prev →
      prev.length + rem = blockSensitivityOn f true →
      ∃ T : DecisionTree n,
        (∀ z, Agrees ρ z → T.eval z = f z) ∧
        T.depth ≤ rem * certificateComplexityOn f false
  | 0, ρ, prev, hchain, hlen => by
    by_cases hex1 : ∃ y, Agrees ρ y ∧ f y = true
    · obtain ⟨y, hy, hfy⟩ := hex1
      refine ⟨.leaf true, fun z hz => ?_, by simp⟩
      by_contra hfz_ne
      have hfz : f z = false := by cases h : f z <;> simp_all
      let ρ' := DecisionTree.extendByList ρ (List.finRange n) y
      have hsup' : support ρ' = support ρ ∪ Finset.univ := by
        rw [DecisionTree.support_extendByList]
        congr 1
        ext i; simp
      have hchain' := hchain.append hz hfz (isCertificate_univ f z)
        (DecisionTree.extends_extendByList ρ _ y) hsup'
      have hle := hchain'.length_le_blockSensitivityAt
        (DecisionTree.agrees_extendByList hy _) hfy
      have hle1 : blockSensitivityAt f y ≤ blockSensitivityOn f true :=
        blockSensitivityAt_le_blockSensitivityOn hfy
      simp only [List.length_append, List.length_singleton] at hle
      omega
    · refine ⟨.leaf false, fun z hz => ?_, by simp⟩
      cases hfz : f z with
      | false => rfl
      | true => exact (hex1 ⟨z, hz, hfz⟩).elim
  | rem + 1, ρ, prev, hchain, hlen => by
    classical
    by_cases hall1 : ∀ z, Agrees ρ z → f z = true
    · exact ⟨.leaf true, fun z hz => (hall1 z hz).symm, Nat.zero_le _⟩
    · have hex0 : ∃ x, Agrees ρ x ∧ f x = false := by
        by_contra hnone
        exact hall1 fun z hz => by
          cases hfz : f z with
          | true => rfl
          | false => exact (hnone ⟨z, hz, hfz⟩).elim
      obtain ⟨x, hx, hfx⟩ := hex0
      obtain ⟨S, hScert, hScard⟩ := exists_isCertificate_card_eq f x
      let l : List (Fin n) := S.toList
      have hl_toFinset : l.toFinset = S := Finset.toList_toFinset S
      have hl_len : l.length ≤ certificateComplexityOn f false := by
        rw [Finset.length_toList, hScard]
        exact certificateComplexityAt_le_certificateComplexityOn hfx
      have hrec (ρ' : PartialAssignment n)
          (hext : DecisionTree.Extends ρ ρ')
          (hsup : support ρ' = support ρ ∪ l.toFinset) :
          ∃ T' : DecisionTree n,
            (∀ z, Agrees ρ' z → T'.eval z = f z) ∧
            T'.depth ≤ rem * certificateComplexityOn f false := by
        have hchain' := hchain.append hx hfx hScert hext (hsup.trans (by rw [hl_toFinset]))
        refine exists_tree_of_certChain f rem ρ' (prev ++ [restrict x S]) hchain' ?_
        simp only [List.length_append, List.length_singleton]
        omega
      let k (ρ' : PartialAssignment n) : DecisionTree n :=
        if h : DecisionTree.Extends ρ ρ' ∧ support ρ' = support ρ ∪ l.toFinset then
          Classical.choose (hrec ρ' h.1 h.2)
        else
          .leaf false
      refine ⟨DecisionTree.queryList ρ l k, ?_, ?_⟩
      · intro z hz
        rw [DecisionTree.eval_queryList]
        have hcond : DecisionTree.Extends ρ (DecisionTree.extendByList ρ l z) ∧
            support (DecisionTree.extendByList ρ l z) = support ρ ∪ l.toFinset :=
          ⟨DecisionTree.extends_extendByList ρ l z, DecisionTree.support_extendByList ρ l z⟩
        have hk_spec := Classical.choose_spec (hrec _ hcond.1 hcond.2)
        simpa [k, hcond] using hk_spec.1 z (DecisionTree.agrees_extendByList hz l)
      · have hdepth := DecisionTree.depth_queryList_le (ρ := ρ) (l := l) (k := k)
          (d := rem * certificateComplexityOn f false) fun ρ' hext hsup => by
            have hcond : DecisionTree.Extends ρ ρ' ∧ support ρ' = support ρ ∪ l.toFinset :=
              ⟨hext, hsup⟩
            simpa [k, hcond] using (Classical.choose_spec (hrec ρ' hext hsup)).2
        calc (DecisionTree.queryList ρ l k).depth
            ≤ l.length + rem * certificateComplexityOn f false := hdepth
          _ ≤ certificateComplexityOn f false + rem * certificateComplexityOn f false :=
              Nat.add_le_add_right hl_len _
          _ = (rem + 1) * certificateComplexityOn f false := by
              rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

private theorem decisionTreeComplexity_le_certificateComplexityOn_false_mul
    (f : BooleanFunction n) :
    decisionTreeComplexity f ≤ certificateComplexityOn f false * blockSensitivityOn f true := by
  have hchain0 : CertChain f (fun _ => none) [] := by
    refine ⟨fun _ h => by simp at h, fun _ h => by simp at h, fun j => j.elim0⟩
  obtain ⟨T, hT, hd⟩ := exists_tree_of_certChain f (blockSensitivityOn f true) (fun _ => none) []
    hchain0 (by simp)
  have hcomp : T.Computes f := fun x => hT x (fun _ _ hb => by simp at hb)
  calc decisionTreeComplexity f
      ≤ T.depth := decisionTreeComplexity_le_of_computes hcomp
    _ ≤ blockSensitivityOn f true * certificateComplexityOn f false := hd
    _ = certificateComplexityOn f false * blockSensitivityOn f true := Nat.mul_comm _ _

/-- Asymmetric Blum–Impagliazzo / Hartmanis–Hemachandra / Tardos / Buhrman–de Wolf bound:
`D(f) ≤ C_b(f) * bs_{!b}(f)` for both `b = false` and `b = true`. -/
theorem decisionTreeComplexity_le_certificateComplexityOn_mul_blockSensitivityOn
    (f : BooleanFunction n) (b : Bool) :
    decisionTreeComplexity f ≤ certificateComplexityOn f b * blockSensitivityOn f (!b) := by
  cases b with
  | false => exact decisionTreeComplexity_le_certificateComplexityOn_false_mul f
  | true =>
    have h := decisionTreeComplexity_le_certificateComplexityOn_false_mul (fun x => !(f x))
    simpa using h

/-- `D(f) ≤ C(f) * bs(f)` ([BuhrmanDeWolf2002], Theorem 4). -/
theorem decisionTreeComplexity_le_certificateComplexity_mul_blockSensitivity
    (f : BooleanFunction n) :
    decisionTreeComplexity f ≤ certificateComplexity f * blockSensitivity f :=
  (decisionTreeComplexity_le_certificateComplexityOn_mul_blockSensitivityOn f false).trans
    (Nat.mul_le_mul (certificateComplexityOn_le_certificateComplexity f false)
      (blockSensitivityOn_le_blockSensitivity f true))

/-- Blum–Impagliazzo / Hartmanis–Hemachandra / Tardos Theorem
([BlumImpagliazzo1987], [HartmanisHemachandra1987], [Tardos1989]): `D(f) ≤ C(f) ^ 2`. -/
theorem decisionTreeComplexity_le_certificateComplexity_sq (f : BooleanFunction n) :
    decisionTreeComplexity f ≤ certificateComplexity f ^ 2 := by
  rw [sq]
  exact (decisionTreeComplexity_le_certificateComplexity_mul_blockSensitivity f).trans
    (Nat.mul_le_mul_left _ (blockSensitivity_le_certificateComplexity f))

/-- Combining Nisan's Theorem with `D(f) ≤ C(f) * bs(f)`: `D(f) ≤ s(f) * bs(f) ^ 2`. -/
theorem decisionTreeComplexity_le_sensitivity_mul_blockSensitivity_sq (f : BooleanFunction n) :
    decisionTreeComplexity f ≤ sensitivity f * blockSensitivity f ^ 2 := by
  calc decisionTreeComplexity f
      ≤ certificateComplexity f * blockSensitivity f :=
        decisionTreeComplexity_le_certificateComplexity_mul_blockSensitivity f
    _ ≤ (sensitivity f * blockSensitivity f) * blockSensitivity f :=
        Nat.mul_le_mul_right _ (certificateComplexity_le_sensitivity_mul_blockSensitivity f)
    _ = sensitivity f * blockSensitivity f ^ 2 := by rw [sq, Nat.mul_assoc]

/-- Cubic block-sensitivity upper bound ([BuhrmanDeWolf2002]): `D(f) ≤ bs(f) ^ 3`. -/
theorem decisionTreeComplexity_le_blockSensitivity_cube (f : BooleanFunction n) :
    decisionTreeComplexity f ≤ blockSensitivity f ^ 3 := by
  calc decisionTreeComplexity f
      ≤ sensitivity f * blockSensitivity f ^ 2 :=
        decisionTreeComplexity_le_sensitivity_mul_blockSensitivity_sq f
    _ ≤ blockSensitivity f * blockSensitivity f ^ 2 :=
        Nat.mul_le_mul_right _ (sensitivity_le_blockSensitivity f)
    _ = blockSensitivity f ^ 3 := (pow_succ' _ 2).symm

/-- For every monotone Boolean function `f`, `D(f) ≤ s(f) ^ 3`. -/
theorem decisionTreeComplexity_le_sensitivity_cube_of_monotone {f : BooleanFunction n}
    (hf : Monotone f) : decisionTreeComplexity f ≤ sensitivity f ^ 3 := by
  rw [← blockSensitivity_eq_sensitivity_of_monotone hf]
  exact decisionTreeComplexity_le_blockSensitivity_cube f

end QueryComplexity

end Cslib
