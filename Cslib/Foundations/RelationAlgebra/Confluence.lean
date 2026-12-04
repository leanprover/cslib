/-
Copyright (c) 2026 Thomas Waring. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Waring
-/

module

public import Cslib.Foundations.RelationAlgebra.SpecialElements

/-!-/

@[expose] public section

namespace Cslib.RelationAlgebra

variable {α : Type*} [RelationAlgebra α] {a b c : α}

/-- Weakly commuting elements. -/
abbrev WCommute (a b : α) : Prop := a * b ≤ b * a

lemma WCommute.le (h : WCommute a b) : a * b ≤ b * a := h

lemma Commute.wcommute (h : Commute a b) : WCommute a b := h.eq.le

lemma WCommute.star_swap (h : WCommute a b) : WCommute (star b) (star a) := by
  simpa using star_le_star_iff.mpr h

lemma WCommute.star_star_iff : WCommute (star a) (star b) ↔ WCommute b a :=
  ⟨fun h ↦ star_star a ▸ star_star b ▸ h.star_swap, WCommute.star_swap⟩

lemma WCommute.one_right (a : α) : WCommute a 1 := by simp

lemma WCommute.one_left (a : α) : WCommute 1 a := by simp

lemma WCommute.sup_right (hb : WCommute a b) (hc : WCommute a c) : WCommute a (b ⊔ c) := by
  grw [WCommute, mul_sup, sup_mul, hb.le, hc.le]

lemma WCommute.sup_left (ha : WCommute a c) (hb : WCommute b c) : WCommute (a ⊔ b) c := by
  grw [WCommute, sup_mul, mul_sup, ha.le, hb.le]

lemma WCommute.reflGen_right (h : WCommute a b) : WCommute a (reflGen b) :=
  (one_right a).sup_right h

lemma WCommute.reflGen_left (h : WCommute a b) : WCommute (reflGen a) b :=
  (one_left b).sup_left h

section Complete

variable {α : Type*} [CompleteRelationAlgebra α] {a b c : α}

lemma wcommute_transGen_of_mul_le (h : a * b ≤ transGen b * a) : WCommute a (transGen b) := by
  apply transGen_induction (a * · ≤ transGen b * a) h ?_ (by simp [mul_sSup])
  intro c hc _
  grw [← mul_assoc, hc, mul_assoc, h, ← mul_assoc, mul_self_le_of_trans]

lemma wcommute_reflTransGen_of_mul_le (h : a * b ≤ reflTransGen b * a) :
    WCommute a (reflTransGen b) := by
  apply reflTransGen_induction (a * · ≤ reflTransGen b * a) ?_ ?_ (by simp [mul_sSup])
  · grw [mul_one, ← one_le_of_refl (reflTransGen b), one_mul]
  · intro c hc _
    grw [← mul_assoc, hc, mul_assoc, h, ← mul_assoc, mul_self_le_of_trans]

theorem WCommute.isRelTrans_mul [IsRelTrans a] [IsRelTrans b] (h : WCommute a b) :
    IsRelTrans (b * a) where
  mul_self_le := calc
    b * a * (b * a) = b * (a * b) * a := by ac_rfl
    _ ≤ b * b * (a * a) := by grw [h.le, ← mul_assoc, mul_assoc]
    _ ≤ b * a := mul_le_mul' (mul_self_le_of_trans b) (mul_self_le_of_trans a)

theorem wcommute_of_isRelTrans_mul [IsRelRefl a] [IsRelRefl b] (hab : IsRelTrans (b * a)) :
    WCommute a b := by
  nth_grw 1 [WCommute, ← mul_self_le_of_trans (b * a), ← le_mul_left (b := b),
    ← le_mul_right (b := a)]

private lemma precond_mul_le_mul {a b : α} [IsRelCorefl b] :
    a * (rightResidual a (b * ⊤) ⊓ 1) ≤ b * a := by
  grw [mul_inf_le, mul_rightResidual_le, mul_one, left_modular, top_inf_eq, ← mul_assoc,
    star_eq_of_symm b, mul_self_le_of_trans b]

private lemma precond_sup {a b c : α} [IsRelCorefl c] : rightResidual (a ⊔ b) (c * ⊤) ⊓ 1 =
    (rightResidual a (c * ⊤) ⊓ 1) * (rightResidual b (c * ⊤) ⊓ 1) := calc
  rightResidual (a ⊔ b) (c * ⊤) ⊓ 1 =
      (rightResidual a (c * ⊤) ⊓ 1) ⊓ (rightResidual b (c * ⊤) ⊓ 1) := by
    simp [rightResidual, sup_mul]; grind
  _ = _ := by refine (@mul_eq_inf α _ _ _ ?_ ?_).symm <;> exact ⟨inf_le_right⟩

theorem newmann (hwf : IsRelWF (a ⊔ star b)) (h : a * b ≤ reflTransGen b * reflTransGen a) :
    WCommute (reflTransGen a) (reflTransGen b) := by
  set s := (leftResidual (reflTransGen b) <| rightResidual (reflTransGen a) <|
    reflTransGen b * reflTransGen a) ⊓ 1 with heq
  have hs (x : α) [IsRelCorefl x] : x ≤ s ↔
      reflTransGen a * x * reflTransGen b ≤ reflTransGen b * reflTransGen a := by
    simp [heq, le_rightResidual_iff, le_leftResidual_iff, le_one_of_corefl x, mul_assoc]
  suffices s = 1 by simpa [this] using hs 1
  have hrtg (x y z : α) : reflTransGen x * y * reflTransGen z =
      y ⊔ reflTransGen x * x * y ⊔ y * z * reflTransGen z ⊔
      reflTransGen x * x * y * z * reflTransGen z := by
    nth_rw 1 [reflTransGen_eq_sup x, reflTransGen_eq_sup' z]
    simp [mul_sup, sup_mul, mul_assoc, sup_assoc]
  have : IsRelCorefl s := ⟨inf_le_right⟩
  apply hwf.ind_corefl
  simp_rw [@hs _ ⟨inf_le_right⟩, hrtg, sup_le_iff]
  split_ands
  · grw [inf_le_right, ← one_le_of_refl (reflTransGen b), ← le_mul_right]
  · grw [inf_le_right, ← le_mul_left, mul_one, reflTransGen_mul_self, reflTransGen, ← le_reflGen]
  · grw [inf_le_right, ← le_mul_right, one_mul, self_mul_reflTransGen, reflTransGen, ← le_reflGen]
  · calc
    _ ≤ reflTransGen a * (a * (rightResidual a (s * ⊤) ⊓ 1)) *
      star (star b * (rightResidual (star b) (s * ⊤) ⊓ 1)) * reflTransGen b := by
        have : IsRelCorefl (rightResidual (star b) (s * ⊤) ⊓ 1) := ⟨inf_le_right⟩
        simp only [precond_sup, mul_assoc, star_mul, star_star]
        rw [star_eq_of_symm (rightResidual (star b) (s * ⊤) ⊓ 1)]
    _ ≤ reflTransGen a * s * (a * b) * s * reflTransGen b := by
      grw [precond_mul_le_mul, precond_mul_le_mul]; simp [star_eq_of_symm s, mul_assoc]
    _ ≤ reflTransGen a * s * reflTransGen b * (reflTransGen a * s * reflTransGen b) := by
        grw [h]; simp [mul_assoc]
    _ ≤ reflTransGen b * (reflTransGen a * reflTransGen a) * s * reflTransGen b := by
        nth_grw 1 [(hs s).mp le_rfl]; simp [mul_assoc]
    _ ≤ reflTransGen b * (reflTransGen a * s * reflTransGen b) := by
        grw [mul_self_le_of_trans]; simp [mul_assoc]
    _ ≤ reflTransGen b * reflTransGen a := by grw [(hs s).mp le_rfl, ← mul_assoc,
        mul_self_le_of_trans]

-- lemma wcommute_transGen_of_transGen_mul_le (h : transGen a * b ≤ transGen b * transGen a) :
--     WCommute (transGen a) (transGen b) := wcommute_transGen_of_mul_le h

-- lemma WCommute.transGen_right (h : WCommute a b) : WCommute a (transGen b) := by
--   apply (transGenStep b).lfp_induction (p := (a * · ≤ transGen b * a))
--   · intro c hc _
--     grw [transGenStep_coe, mul_sup, ← mul_assoc, hc, mul_assoc, h.le, ← mul_assoc, ← sup_mul,
--       ← transGen_eq_sup]
--   · simp [mul_sSup]

-- lemma WCommute.transGen_left (h : WCommute a b) : WCommute (transGen a) b := by
--   rw [← star_star_iff, star_transGen]
--   exact h.star_swap.transGen_right

-- lemma wcommute_transGen_of_transGen_mul_le (h : transGen a * b ≤ transGen b * transGen a) :
--     WCommute (transGen a) (transGen b) := by
--   apply (transGenStep b).lfp_induction (p := (transGen a * · ≤ transGen b * transGen a))
--   · intro c hc _
--     grw [transGenStep_coe, mul_sup, ← mul_assoc, hc, mul_assoc, h, ← mul_assoc, ← sup_mul,
--       mul_self_le_of_trans (transGen b), sup_idem]
--   · simp [mul_sSup]

-- lemma wcommute_reflTransGen_of_reflTransGen_mul_le
--     (h : reflTransGen a * b ≤ reflTransGen b * reflTransGen a) :
--     WCommute (reflTransGen a) (reflTransGen b) := by


end Complete

end Cslib.RelationAlgebra
