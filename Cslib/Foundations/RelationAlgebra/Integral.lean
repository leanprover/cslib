/-
Copyright (c) 2026 Thomas Waring. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Waring
-/

module

public import Cslib.Foundations.RelationAlgebra.Hom
public import Cslib.Foundations.RelationAlgebra.SpecialElements

/-! # Integral and simple relation algebras -/

@[expose] public section

namespace Cslib.RelationAlgebra

open HasMulResidual

variable {α : Type*} [RelationAlgebra α] {a b : α}

lemma IsIntegral.relDom_eq_one [IsIntegral α] (ha : a ≠ ⊥) : relDom a = 1 :=
  (isAtom_one.le_iff_eq (relDom_eq_bot_iff.not.mpr ha)).mp (le_one_of_corefl _)

/-- A relation algebra is integral iff it is nontrivial, and every non-bot element has full
domain. -/
theorem isIntegral_iff_forall_relDom :
    IsIntegral α ↔ Nontrivial α ∧ ∀ a : α, a ≠ ⊥ → relDom a = 1 := by
  refine ⟨fun _ ↦ ⟨inferInstance, fun _ ↦ IsIntegral.relDom_eq_one⟩, ?_⟩
  intro ⟨hnt, h⟩
  rw [isIntegral_iff_isAtom_one, isAtom_iff_le_of_ge]
  constructor
  · simp [one_eq_bot_iff, not_subsingleton]
  · intro a hbot hle
    rw [← @relDom_of_isRelCorefl _ _ _ ⟨hle⟩, h a hbot]

lemma IsIntegral.relCod_eq_one [IsIntegral α] (ha : a ≠ ⊥) : relCod a = 1 :=
  (isAtom_one.le_iff_eq (relCod_eq_bot_iff.not.mpr ha)).mp (le_one_of_corefl _)

/-- A relation algebra is integral iff it is nontrivial, and every non-bot element has full
codomain. -/
theorem isIntegral_iff_forall_relCod :
    IsIntegral α ↔ Nontrivial α ∧ ∀ a : α, a ≠ ⊥ → relCod a = 1 := by
  refine ⟨fun _ ↦ ⟨inferInstance, fun _ ↦ IsIntegral.relCod_eq_one⟩, ?_⟩
  simp_rw [isIntegral_iff_forall_relDom, and_imp, ← relCod_star]
  grind [star_inj, star_bot]

lemma IsIntegral.mul_eq_bot_iff [IsIntegral α] : a * b = ⊥ ↔ a = ⊥ ∨ b = ⊥ := by
  constructor
  · intro hab
    obtain (hb | hb) := isAtom_one.le_iff.mp (le_one_of_corefl <| relDom b)
    · exact Or.inr <| relDom_eq_bot_iff.mp hb
    · refine Or.inl <| eq_bot_iff.mpr ?_
      grw [← mul_one a, ← hb, relDom, inf_le_left, ← mul_assoc, hab, bot_mul]
  · rintro (rfl | rfl)
    all_goals simp

theorem isIntegral_tfae (α : Type*) [RelationAlgebra α] [Nontrivial α] :
    [IsIntegral α, ∀ a b : α, a * b = ⊥ → a = ⊥ ∨ b = ⊥,
      ∀ a : α, a ≠ ⊥ → relDom a = 1, ∀ a : α, a ≠ ⊥ → relCod a = 1,
      ∀ a : α, a ≠ ⊥ → a * ⊤ = ⊤, ∀ a : α, a ≠ ⊥ → ⊤ * a = ⊤].TFAE := by
  tfae_have 2 → 5 := fun h a hbot ↦ by
    rw [← compl_inj_iff, compl_top]
    apply h (star a) (a * ⊤)ᶜ (by grw [eq_bot_iff, tarski, compl_top]) |>.resolve_left
    rwa [← star_bot, star_inj, ← ne_eq]
  tfae_have 1 → 2 := fun _ _ _ ↦ IsIntegral.mul_eq_bot_iff.mp
  tfae_have 1 ↔ 3 := by simp_all [isIntegral_iff_forall_relDom]
  tfae_have 1 ↔ 4 := by simp_all [isIntegral_iff_forall_relCod]
  tfae_have 3 ↔ 5 := by simp [relDom_eq_one_iff]
  tfae_have 4 ↔ 6 := by simp [relCod_eq_one_iff]
  tfae_finish

/-- Every homomorphism from a simple relation algebra to a nontrivial one is injective. -/
theorem IsSimple.injective [IsSimple α] {β : Type*} [RelationAlgebra β] [Nontrivial β]
    (f : RelationAlgebraHom α β) : Function.Injective f := by
  intro x y e
  rw [← symmDiff_eq_bot]
  by_contra ne
  have he := congrArg f (IsSimple.top_mul_mul_top ne)
  rw [map_mul, map_mul, map_symmDiff', e, symmDiff_self, mul_bot, bot_mul, map_top] at he
  exact bot_ne_top he

/-- Every homomorphism from an integral relation algebra to a nontrivial one is injective. -/
theorem IsIntegral.injective [IsIntegral α] {β : Type*} [RelationAlgebra β] [Nontrivial β]
    (f : RelationAlgebraHom α β) : Function.Injective f :=
  IsSimple.injective f

end Cslib.RelationAlgebra
