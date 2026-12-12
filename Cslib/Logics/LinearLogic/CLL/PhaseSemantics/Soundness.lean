/-
Copyright (c) 2026 Tanner Duve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tanner Duve, Bhavik Mehta, Aleph Prover
-/

module

public import Cslib.Logics.LinearLogic.CLL.Basic
public import Cslib.Logics.LinearLogic.CLL.PhaseSemantics.Basic

public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Data.Set.Basic
import Mathlib.Algebra.Group.Idempotent
import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# Soundness of phase semantics for CLL

This file proves that provable sequents of classical linear logic are valid in every
phase space under every valuation.

## Main results

* `interpProp_dual`: interpretation commutes with duality
* `ax_valid`: the axiom sequent is valid
* `cut_valid`: cut preserves validity
* `bang_valid_of_allQuest`: promotion is sound for all-quest contexts
* `isValid_of_derivable`: every derivable sequent is semantically valid
-/

@[expose] public section

namespace Cslib.Logic.CLL

open scoped Pointwise
open PhaseSpace PhaseSpace.Fact Logic InferenceSystem

universe u

variable {Atom : Type u} {M : Type*} [PhaseSpace M]

/-! ## Exponential structural lemmas -/

theorem quest_contract_le (G : Fact M) :
    (ʔG ⅋ ʔG) ≤ ʔG := by
  intro m hm x ⟨hxG, hxI⟩
  rw [← hxI.1.eq]
  exact hm _ <| Set.mul_mem_mul (orth_extensive _ ⟨hxG, hxI⟩) (orth_extensive _ ⟨hxG, hxI⟩)

theorem le_quest (G : Fact M) : G ≤ ʔG := by
  intro x hx y ⟨hy, _⟩
  exact mul_comm y x ▸ hy x hx

theorem bot_le_quest (G : Fact M) :
    ⊥ ≤ ʔG := by
  intro m hm x ⟨_, hxI⟩
  exact mul_comm m x ▸ (mem_one.mp hxI.2) m hm

theorem quest_quest_le {G : Fact M} :
    ʔ(ʔG) ≤ ʔG := by
  intro m hm x hx
  exact hm x ⟨fun y hy => mul_comm x y ▸ hy x hx, hx.2⟩

theorem quest_idem {G : Fact M} : ʔ(ʔG) = ʔG :=
  le_antisymm quest_quest_le (le_quest _)

theorem quest_monotone {G H : Fact M}
    (hGH : G ≤ H) : (ʔG : Fact M) ≤ ʔH := by
  intro x hx y ⟨hyH, hyI⟩
  exact hx y ⟨orth_antitone hGH hyH, hyI⟩

theorem tensor_mem_inter_I_of_mem_inter_I
    {G H : Fact M} {g h : M}
    (hg : g ∈ (G : Set M) ∩ I) (hh : h ∈ (H : Set M) ∩ I) :
    g * h ∈ ((G ⊗ H) : Set M) ∩ I :=
  ⟨mul_subset_tensor (Set.mul_mem_mul hg.1 hh.1),
   hg.2.1.mul hh.2.1, mul_mem_one hg.2.2 hh.2.2⟩

theorem mul_inter_I_subset_tensor_inter_I {G H : Fact M} :
    Set.image2 (· * ·) ((G : Set M) ∩ I) ((H : Set M) ∩ I) ⊆
    ((G ⊗ H : Fact M) : Set M) ∩ I := by
  rintro _ ⟨g, hg, h, hh, rfl⟩
  exact tensor_mem_inter_I_of_mem_inter_I hg hh

theorem bang_tensor_le {G H : Fact M} :
    (bang G ⊗ bang H : Fact M) ≤ bang (G ⊗ H) := by
  apply dual_dual_subset_Fact_iff.mpr
  have hbang : (bang G : Set M) * bang H ⊆
      (((G : Set M) ∩ I) * ((H : Set M) ∩ I))⫠⫠ := by
    exact tensor_assoc_aux
  exact hbang.trans (dual_dual_subset_Fact_iff.mpr
    (mul_inter_I_subset_tensor_inter_I.trans (orth_extensive _)))

/-! ## Duality between ! and ? -/

theorem quest_neg_set (G : Fact M) :
    (ʔ(Gᗮ) : Set M) = (!G : Set M)⫠ := by
  calc
    _ = ((G : Set M)⫠⫠ ∩ I)⫠ := rfl
    _ = ((G : Set M) ∩ I)⫠ := by rw [← G.eq]
    _ = _ := by rw [bang, dualFact_coe, triple_orth]

theorem quest_neg (G : Fact M) :
    ʔ(Gᗮ) = (!G)ᗮ :=
  SetLike.coe_injective (quest_neg_set G)

theorem bang_neg (G : Fact M) :
    (!(Gᗮ)) = (ʔG)ᗮ := by
  rw [← Fact.neg_neg (G := !Gᗮ), ← quest_neg, Fact.neg_neg]

theorem quest_par_le {G H : Fact M} :
    (ʔ(G ⅋ H)) ≤ ʔG ⅋ ʔH := by
  rw [← neg_le_neg_iff, neg_par, ← bang_neg G, ← bang_neg H,
    ← bang_neg (G ⅋ H), neg_par]
  exact bang_tensor_le

/-! ## Quest-stability of all-quest contexts -/

theorem Sequent.quest_toFact_le_of_allQuest
    {v : Atom → Fact M} {Γ : Sequent Atom} (hQuest : Γ.allQuest) :
    ʔ(Sequent.toFact v Γ) ≤ Sequent.toFact v Γ := by
  induction Γ using Multiset.induction_on with
  | empty =>
    intro m hm
    exact mul_one m ▸
      hm 1 ⟨fun x hx => by rwa [one_mul], ⟨IsIdempotentElem.one, one_mem_one⟩⟩
  | @cons A Γ ih =>
    cases A <;> simp only [Sequent.allQuest, Multiset.map_cons,
      Multiset.fold_cons_left, Bool.false_and, Bool.false_eq_true] at hQuest ⊢
    simp only [Sequent.toFact_cons, interpProp_quest]
    exact le_trans quest_par_le (par_le_par quest_quest_le (ih hQuest))

/-! ## Validity helpers -/

theorem isValid_par_iff {G H : Fact M} : (G ⅋ H).IsValid ↔ Gᗮ ≤ H := by
  rw [Fact.IsValid, par_of_linImpl, linImpl_iff_implies]
  constructor
  · intro h x hx
    simpa using h x hx
  · intro h x hx
    rw [one_mul]
    exact h hx

theorem bang_valid_of_stable_context {G H : Fact M}
    (hstable : ʔH ≤ H) (hvalid : (G ⅋ H).IsValid) :
    ((bang G) ⅋ H).IsValid := by
  rw [isValid_par_iff, ← quest_neg]
  exact le_trans (quest_monotone (isValid_par_iff.mp hvalid)) hstable

theorem bang_valid_of_allQuest
    {v : Atom → Fact M} {a : Proposition Atom} {Γ : Sequent Atom}
    (hΓ : Γ.allQuest) (hall : (⟦a⟧v ⅋ Sequent.toFact v Γ).IsValid) :
    ((!⟦a⟧v) ⅋ Sequent.toFact v Γ).IsValid :=
  bang_valid_of_stable_context (Sequent.quest_toFact_le_of_allQuest hΓ) hall

theorem interpProp_dual
    (v : Atom → Fact M) (a : Proposition Atom) :
    ⟦a⫠⟧v = (⟦a⟧v)ᗮ := by
  induction a with
  | atom _ | atomDual _ | one | zero | top | bot => simp [interpProp, Proposition.dual]
  | tensor _ _ ihA ihB | parr _ _ ihA ihB =>
    simp [Proposition.dual, ihA, ihB, neg_tensor, neg_par]
  | oplus _ _ ihA ihB | «with» _ _ ihA ihB =>
    simp [Proposition.dual, ihA, ihB, neg_plus, neg_with]
  | bang _ ih => simp [Proposition.dual, ih, quest_neg]
  | quest _ ih => simp [Proposition.dual, ih, bang_neg]

/-! ### Semantic counterparts of the inference rules -/

theorem ax_valid (v : Atom → Fact M) (a : Proposition Atom) :
    (⟦a⟧v ⅋ (⟦a⟧v)ᗮ).IsValid :=
  isValid_par_iff.mpr le_rfl

theorem cut_valid {v : Atom → Fact M}
    {a : Proposition Atom} {Γ Δ : Sequent Atom}
    (hΓ : (⟦a⟧v ⅋ Sequent.toFact v Γ).IsValid)
    (hΔ : ((⟦a⟧v)ᗮ ⅋ Sequent.toFact v Δ).IsValid) :
    (Sequent.toFact v Γ ⅋ Sequent.toFact v Δ).IsValid := by
  rw [isValid_par_iff] at hΓ hΔ ⊢
  exact (orth_antitone hΓ).trans hΔ

theorem quest_valid_of_valid {G : Fact M}
    (hG : G.IsValid) : (ʔG).IsValid :=
  isValid_monotone (le_quest G) hG

theorem one_valid : (1 : Fact M).IsValid := one_mem_one

theorem bot_valid {G : Fact M} (hG : G.IsValid) : (⊥ ⅋ G).IsValid := by rwa [bot_par]

theorem parr_valid {A B G : Fact M} (h : (A ⅋ B ⅋ G).IsValid) : ((A ⅋ B) ⅋ G).IsValid := by
  rwa [par_assoc]

theorem tensor_valid {A B G H : Fact M}
    (hAG : (A ⅋ G).IsValid) (hBH : (B ⅋ H).IsValid) :
    ((A ⊗ B) ⅋ (G ⅋ H)).IsValid := by
  rw [isValid_par_iff, neg_tensor]
  exact par_le_par (isValid_par_iff.mp hAG) (isValid_par_iff.mp hBH)

theorem oplus₁_valid {A B G : Fact M} (h : (A ⅋ G).IsValid) : ((A ⊕ B) ⅋ G).IsValid :=
  isValid_monotone (par_le_par le_plus_left le_rfl) h

theorem oplus₂_valid {A B G : Fact M} (h : (B ⅋ G).IsValid) : ((A ⊕ B) ⅋ G).IsValid :=
  isValid_monotone (par_le_par le_plus_right le_rfl) h

theorem with_valid {A B G : Fact M}
    (hA : (A ⅋ G).IsValid) (hB : (B ⅋ G).IsValid) : ((A & B) ⅋ G).IsValid := by
  rw [with_par_distrib, valid_with]
  exact ⟨hA, hB⟩

theorem top_valid {G : Fact M} : ((⊤ : Fact M) ⅋ G).IsValid := by
  simp [Fact.IsValid]

theorem quest_valid {A G : Fact M} (h : (A ⅋ G).IsValid) : ((ʔA) ⅋ G).IsValid :=
  isValid_monotone (par_le_par (le_quest _) le_rfl) h

theorem weaken_valid {A G : Fact M} (hG : G.IsValid) : ((ʔA) ⅋ G).IsValid := by
  have : (⊥ ⅋ G) ≤ (ʔA) ⅋ G := par_le_par (bot_le_quest A) le_rfl
  rw [bot_par] at this
  exact isValid_monotone this hG

theorem contract_valid {A G : Fact M} (h : ((ʔA) ⅋ (ʔA) ⅋ G).IsValid) : ((ʔA) ⅋ G).IsValid := by
  rw [← par_assoc] at h
  exact isValid_monotone (par_le_par (quest_contract_le _) le_rfl) h

/-! ## Soundness -/

/-- Every derivable sequent is valid in any phase space under any valuation. -/
theorem isValid_of_derivable {Γ : Sequent Atom} (h : Derivable Γ) (v : Atom → Fact M) :
    (Sequent.toFact v Γ).IsValid := by
  obtain ⟨p⟩ := h
  induction p with
  | @ax a =>
    simpa [Sequent.pair_eq_cons_cons, interpProp_dual] using ax_valid v a
  | @cut a _ _ _ _ ihp ihq =>
    rw [Sequent.toFact_add]
    exact cut_valid (a := a) (by simpa using ihp) (by simpa [interpProp_dual] using ihq)
  | one => simp
  | bot _ ih => simpa using ih
  | parr _ ih =>
    simp only [Sequent.toFact_cons, interpProp_parr] at ih ⊢
    exact parr_valid ih
  | tensor _ _ ihp ihq =>
    simp only [Sequent.toFact_cons, Sequent.toFact_add, interpProp_tensor] at ihp ihq ⊢
    exact tensor_valid ihp ihq
  | oplus₁ _ ih =>
    simp only [Sequent.toFact_cons, interpProp_oplus] at ih ⊢
    exact oplus₁_valid ih
  | oplus₂ _ ih =>
    simp only [Sequent.toFact_cons, interpProp_oplus] at ih ⊢
    exact oplus₂_valid ih
  | «with» _ _ ihp ihq =>
    simp only [Sequent.toFact_cons, interpProp_with] at ihp ihq ⊢
    exact with_valid ihp ihq
  | top => simp [Fact.IsValid]
  | quest _ ih =>
    simp only [Sequent.toFact_cons, interpProp_quest] at ih ⊢
    exact quest_valid ih
  | weaken _ ih =>
    simp only [Sequent.toFact_cons, interpProp_quest]
    exact weaken_valid ih
  | contract _ ih =>
    simp only [Sequent.toFact_cons, interpProp_quest] at ih ⊢
    exact contract_valid ih
  | bang hQuestCtx _ ih =>
    simp only [Sequent.toFact_cons, interpProp_bang] at ih ⊢
    exact bang_valid_of_allQuest hQuestCtx ih

end Cslib.Logic.CLL
