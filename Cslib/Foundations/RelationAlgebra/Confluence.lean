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

protected lemma WCommute.reflGen (h : WCommute a b) : WCommute (reflGen a) (reflGen b) :=
  h.reflGen_left.reflGen_right

section Complete

variable {α : Type*} [CompleteRelationAlgebra α] {a b c : α}

lemma wcommute_transGen_of_mul_le (h : a * b ≤ transGen b * a) : WCommute a (transGen b) := by
  apply transGen_induction (a * · ≤ transGen b * a) h ?_ (by simp [mul_sSup])
  intro c hc _
  grw [← mul_assoc, hc, mul_assoc, h, ← mul_assoc, mul_self_le_of_trans]

lemma transGen_wcommute_of_mul_le (h : a * b ≤ b * transGen a) : WCommute (transGen a) b := by
  rw [← WCommute.star_star_iff, star_transGen]
  apply wcommute_transGen_of_mul_le
  simpa using star_le_star_iff.mpr h

lemma WCommute.transGen_right (h : WCommute a b) : WCommute a (transGen b) := by
  apply wcommute_transGen_of_mul_le
  grw [h.le, le_transGen b]

lemma WCommute.transGen_left (h : WCommute a b) : WCommute (transGen a) b := by
  rw [← star_star_iff, star_transGen]
  exact h.star_swap.transGen_right

protected lemma WCommute.transGen (h : WCommute a b) : WCommute (transGen a) (transGen b) :=
  h.transGen_left.transGen_right

lemma wcommute_reflTransGen_of_mul_le (h : a * b ≤ reflTransGen b * a) :
    WCommute a (reflTransGen b) := by
  apply reflTransGen_induction (a * · ≤ reflTransGen b * a) ?_ ?_ (by simp [mul_sSup])
  · grw [mul_one, ← one_le_of_refl (reflTransGen b), one_mul]
  · intro c hc _
    grw [← mul_assoc, hc, mul_assoc, h, ← mul_assoc, mul_self_le_of_trans]

lemma reflTransGen_wcommute_of_mul_le (h : a * b ≤ b * reflTransGen a) :
    WCommute (reflTransGen a) b := by
  rw [← WCommute.star_star_iff, star_reflTransGen]
  apply wcommute_reflTransGen_of_mul_le
  simpa using star_le_star_iff.mpr h

lemma WCommute.reflTransGen_right (h : WCommute a b) : WCommute a (reflTransGen b) :=
  reflGen_transGen b ▸ h.transGen_right.reflGen_right

lemma WCommute.reflTransGen_left (h : WCommute a b) : WCommute (reflTransGen a) b :=
  reflGen_transGen a ▸ h.transGen_left.reflGen_left

protected lemma WCommute.reflTransGen (h : WCommute a b) :
    WCommute (reflTransGen a) (reflTransGen b) :=
  h.reflTransGen_left.reflTransGen_right

theorem WCommute.isRelTrans_mul [IsRelTrans a] [IsRelTrans b] (h : WCommute a b) :
    IsRelTrans (b * a) where
  mul_self_le := calc
    b * a * (b * a) = b * (a * b) * a := by ac_rfl
    _ ≤ b * b * (a * a) := by grw [h.le, ← mul_assoc, mul_assoc]
    _ ≤ b * a := mul_le_mul' (mul_self_le_of_trans b) (mul_self_le_of_trans a)

theorem WCommute.reflTransGen_sup_eq (h : WCommute a b) :
    reflTransGen (a ⊔ b) = reflTransGen b * reflTransGen a := by
  apply le_antisymm
  · have := h.reflTransGen.isRelTrans_mul
    have := isRelRefl_mul (reflTransGen b) (reflTransGen a)
    rw [reflTransGen_le]
    exact sup_le ((le_reflTransGen a).trans le_mul_left) ((le_reflTransGen b).trans le_mul_right)
  · refine le_trans ?_ (mul_self_le_of_trans _)
    gcongr
    · exact le_sup_right
    · exact le_sup_left

theorem wcommute_of_isRelTrans_mul [IsRelRefl a] [IsRelRefl b] (hab : IsRelTrans (b * a)) :
    WCommute a b := by
  nth_grw 1 [WCommute, ← mul_self_le_of_trans (b * a), ← le_mul_left (b := b),
    ← le_mul_right (b := a)]

theorem IsRelWF.reflTransGen_wcommute_of_mul_le_reflTransGen_mul (hwf : IsRelWF (a ⊔ star b))
    (h : a * b ≤ reflTransGen b * reflTransGen a) : WCommute (reflTransGen a) (reflTransGen b) := by
  set s := (leftResidual (reflTransGen b) <| rightResidual (reflTransGen a) <|
    reflTransGen b * reflTransGen a) ⊓ 1 with heq
  -- `s` is the "set" on which the conclusion holds ...
  have hs (x : α) [IsRelCorefl x] : x ≤ s ↔
      reflTransGen a * x * reflTransGen b ≤ reflTransGen b * reflTransGen a := by
    simp [heq, le_rightResidual_iff, le_leftResidual_iff, le_one_of_corefl x, mul_assoc]
  suffices s = 1 by simpa [this] using hs 1 -- ... so we prove it is everything
  -- case split on `reflTransGen`
  have hrtg (x y z : α) : reflTransGen x * y * reflTransGen z = y ⊔ reflTransGen x * x * y ⊔
      y * z * reflTransGen z ⊔ reflTransGen x * x * y * z * reflTransGen z := by
    nth_rw 1 [reflTransGen_eq_sup x, reflTransGen_eq_sup' z]
    simp [mul_sup, sup_mul, mul_assoc, sup_assoc]
  have : IsRelCorefl s := ⟨inf_le_right⟩
  apply hwf.ind_corefl
  simp_rw [hs, hrtg, sup_le_iff]
  split_ands
  -- the cases where one reduction is reflexive are easy
  · grw [le_one_of_corefl (postcond _ _), ← one_le_of_refl (reflTransGen b), ← le_mul_right]
  · grw [mul_right_le, ← le_mul_left, reflTransGen_mul_self_le]
  · grw [mul_left_le (a := postcond _ _), ← le_mul_right, self_mul_reflTransGen_le]
  -- the key step: use local confluence `h`, and the "inductive hypothesis" via `hs` and the fact
  -- that `a * postcond a s ≤ s * a` and `precond b s ≤ b * s`
  · calc
    _ = reflTransGen a * (a * postcond a s) * (precond b s * b) * reflTransGen b := by
        rw [postcond_sup, ← mul_eq_inf, postcond_star]; simp [mul_assoc]
    _ ≤ reflTransGen a * s * (a * b) * s * reflTransGen b := by
        grw [mul_postcond_le_mul, precond_mul_le_mul]; simp [mul_assoc]
    _ ≤ reflTransGen a * s * reflTransGen b * reflTransGen a * s * reflTransGen b := by
        grw [h]; simp [mul_assoc]
    _ ≤ reflTransGen b * (reflTransGen a * reflTransGen a) * s * reflTransGen b := by
        nth_grw 1 [(hs s).mp le_rfl]; simp [mul_assoc]
    _ ≤ reflTransGen b * (reflTransGen a * s * reflTransGen b) := by
        grw [mul_self_le_of_trans]; simp [mul_assoc]
    _ ≤ reflTransGen b * reflTransGen a := by
        grw [(hs s).mp le_rfl, ← mul_assoc, mul_self_le_of_trans]

lemma reflTransGen_mul_reflTransGen_eq_sup (h : a * b ≤ 1) :
    reflTransGen a * reflTransGen b = reflTransGen a ⊔ reflTransGen b := by
  refine le_antisymm ?_ (sup_le le_mul_right le_mul_left)
  apply reflTransGen_induction (reflTransGen a * · ≤ reflTransGen a ⊔ reflTransGen b)
  · grw [mul_one, ← le_sup_left]
  · intro c hc  _
    nth_grw 1 [← mul_assoc, hc, sup_mul, reflTransGen_mul_self_le, reflTransGen_eq_sup a, sup_mul,
      mul_assoc, h, le_reflTransGen b]
    grind
  · simp [mul_sSup]

theorem wcommute_reflTransGen_of_mul_le_one (h : a * b ≤ 1) :
    WCommute (reflTransGen a) (reflTransGen b) :=
  (reflTransGen_mul_reflTransGen_eq_sup h).le.trans <| sup_le le_mul_left le_mul_right

end Complete

end Cslib.RelationAlgebra

namespace SetRel

open Cslib.RelationAlgebra

variable {α : Type*} {s r : SetRel α α}

theorem diamondCommute_iff :
    Relation.DiamondCommute (· ~[s] ·) (· ~[r] ·) ↔ WCommute (star s) r := by
  simp [Relation.DiamondCommute, join₂_iff, Set.subset_def]
  grind

theorem diamond_iff : Relation.Diamond (· ~[r] ·) ↔ WCommute (star r) r :=
  diamondCommute_iff

theorem commute_iff : Relation.Commute (· ~[s] ·) (· ~[r] ·) ↔
    WCommute (reflTransGen (star s)) (reflTransGen r) := by
  rw [Relation.Commute, reflTransGen_eq, reflTransGen_eq, ← star_reflTransGen]
  exact diamondCommute_iff

theorem confluent_iff : Relation.Confluent (· ~[r] ·) ↔
    WCommute (reflTransGen (star r)) (reflTransGen r) :=
  commute_iff

theorem semiCommute_iff : Relation.SemiCommute (· ~[s] ·) (· ~[r] ·) ↔
    star s * reflTransGen r ⊆ reflTransGen r * reflTransGen (star s) := by
  simp [Relation.SemiCommute, reflTransGen_eq, Set.subset_def, ← star_reflTransGen, join₂_iff]
  grind

theorem semiConfluent_iff : Relation.SemiConfluent (· ~[r] ·) ↔
    star r * reflTransGen r ⊆ reflTransGen r * reflTransGen (star r) :=
  semiCommute_iff

theorem churchRosser_iff : Relation.ChurchRosser (· ~[r] ·) ↔
    reflTransGen (symmGen r) ⊆ reflTransGen r * reflTransGen (star r) := by
  simp [Relation.ChurchRosser, ← Relation.reflTransGen_symmGen, Set.subset_def, Relation.Join,
    reflTransGen_eq, ← symmGen_eq, ← star_reflTransGen]

theorem locallyCommute_iff : Relation.LocallyCommute (· ~[s] ·) (· ~[r] ·) ↔
    star s * r ⊆ reflTransGen r * reflTransGen (star s) := by
  simp [Relation.LocallyCommute, reflTransGen_eq, join₂_iff, Set.subset_def]
  grind

theorem locallyConfluent_iff : Relation.LocallyConfluent (· ~[r] ·) ↔
    star r * r ⊆ reflTransGen r * reflTransGen (star r) :=
  locallyCommute_iff

theorem stronglyCommute_iff : Relation.StronglyCommute (· ~[s] ·) (· ~[r] ·) ↔
    star s * r ⊆ reflGen r * reflTransGen (star s) := by
  simp [Relation.StronglyCommute, reflGen_eq, reflTransGen_eq, Set.subset_def, ← star_reflTransGen]
  grind

theorem stronglyConfluent_iff : Relation.StronglyConfluent (· ~[r] ·) ↔
    star r * r ⊆ reflGen r * reflTransGen (star r) :=
  stronglyCommute_iff

end SetRel
