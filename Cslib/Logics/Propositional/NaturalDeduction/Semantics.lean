/-
Copyright (c) 2026 Thomas Waring. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Waring
-/
module

public import Cslib.Logics.Propositional.NaturalDeduction.Lemmas
public import Cslib.Logics.Propositional.Semantics.Modal
public import Mathlib.Order.Heyting.Basic

/-! # Semantic soundness and completeness of natural deduction

This file proves soundness and completeness for natural deduction with respect to Heyting-algebra
and Kripke semantics.

## Main Results

* `Cslib.Logic.PL.NaturalDeduction.valid_of_derivableIn` : derivable sequents are valid in Heyting
  algebras (soundness).
* `Cslib.Logic.PL.NaturalDeduction.Lindenbaum.derivableIn_of_valid` : sequents valid in the
  Lindenbaum algebra are derivable (completeness).
* `Cslib.Logic.PL.NaturalDeduction.derivableIn_iff_forall_valid` : a sequent is derivable if and
  only iff it is valid for all valuations into Heyting algebras.
* `Cslib.Logic.PL.NaturalDeduction.derivableIn_cpl_iff_forall_valid_bool` : valuations into `Bool`
  are complete for classical propositional logic.
* `Cslib.Logic.PL.NaturalDeduction.satisfies_toModal_of_derivableIn` : the modal translation is
  sound: derivable sequents are satisfied.
* `Cslib.Logic.PL.NaturalDeduction.derivableIn_nd_iff_forall_satisfies_toModal` : the modal
  translation is complete: a sequent is derivable if and only if it is satisfied in any
  frame.

## References

* [Sorensen & Urzyczyn, *Lectures on the Curry-Howard Isomorphism*][SorensenUrzyczyn2006]
-/

@[expose] public section

namespace Cslib.Logic.PL

open Proposition InferenceSystem DerivableIn NaturalDeduction Derivation IsIntuitionistic
    IsClassical

universe u

variable {Atom : Type u} [DecidableEq Atom] {T : Set (Proposition Atom)} {H : Type*}
  [HeytingAlgebra H] {v : Valuation Atom H}

namespace NaturalDeduction

/-! ### Algebraic (Heyting algebra) semantics -/

/-- The **soundness theorem** for natural deduction: for any derivable sequent `A₁, ..., Aₙ ⊢ B`,
and any valuation `v` into a Heyting algebra `H`, `v.interp A₁ ⊓ ... ⊓ v.interp Aₙ ≤ v.interp B`. -/
theorem valid_of_derivableIn (hv : ∀ B ∈ T, v.interp B = ⊤)
    {Γ : Ctx Atom} {A : Proposition Atom} (h : DerivableIn (ND T) (Γ ⊢ A)) :
    v.Valid (Γ ⊢ A) := by
  obtain ⟨D : Derivation T Γ A⟩ := h
  induction D with
  | ax hA => simp [hv _ hA]
  | ass hA => exact Finset.inf_le hA
  | efq _ _ ih => exact ih.trans bot_le
  | andI _ _ ihA ihB => exact le_inf ihA ihB
  | andE₁ _ ih => exact ih.trans inf_le_left
  | andE₂ _ ih => exact ih.trans inf_le_right
  | orI₁ _ ih => exact ih.trans le_sup_left
  | orI₂ _ ih => exact ih.trans le_sup_right
  | orE _ _ _ ih ihA ihB =>
    rw [v.valid_iff, ← inf_of_le_right ih]
    simpa [inf_sup_right] using (⟨ihA, ihB⟩ : _ ∧ _)
  | impI _ _ ih => simpa [inf_comm] using ih
  | impE _ _ ih ih' => exact (le_inf ih ih').trans himp_inf_le

theorem interp_eq_top_of_derivableIn (hv : ∀ B ∈ T, v.interp B = ⊤)
    {A : Proposition Atom} (h : DerivableIn (ND₁ T) A) : v.interp A = ⊤ :=
  eq_top_iff.mpr (valid_of_derivableIn hv h)

theorem valid_of_derivableIn_ipl {Γ : Ctx Atom}
    {A : Proposition Atom} (h : DerivableIn (ND <| IPL Atom) (Γ ⊢ A)) :
    v.Valid (Γ ⊢ A) := valid_of_derivableIn (by simp) h

theorem isConsistent_nd₁_ipl : IsConsistent (ND₁ <| IPL Atom) (Proposition Atom) := by
  rw [isConsistent_iff_not_derivableIn_bot]
  intro h
  simpa using valid_of_derivableIn_ipl h (v := fun _ ↦ True)

theorem isConsistent_nd_ipl : IsConsistent (ND <| IPL Atom) (Sequent (Atom := Atom)) := by
  use ∅ ⊢ ⊥
  intro h
  simpa using valid_of_derivableIn_ipl h (v := fun _ ↦ True)

theorem valid_of_derivableIn_cpl {H : Type*} [BooleanAlgebra H]
    {v : Valuation Atom H} {Γ : Ctx Atom} {A : Proposition Atom}
    (h : DerivableIn (ND <| CPL Atom) (Γ ⊢ A)) : v.Valid (Γ ⊢ A) :=
  valid_of_derivableIn (by simp) h

theorem isConsistent_nd₁_cpl : IsConsistent (ND₁ <| CPL Atom) (Proposition Atom) := by
  rw [isConsistent_iff_not_derivableIn_bot]
  intro h
  simpa using valid_of_derivableIn_cpl h (v := fun _ ↦ True)

theorem isConsistent_nd_cpl : IsConsistent (ND <| CPL Atom) (Sequent (Atom := Atom)) := by
  use ∅ ⊢ ⊥
  intro h
  simpa using valid_of_derivableIn_cpl h (v := fun _ ↦ True)

/-- The Lindenbaum algebra of propositions modulo `T`-equivalence. -/
def Lindenbaum (T : Set (Proposition Atom)) := Quotient (NaturalDeduction.propositionSetoid T)

instance Lindenbaum.partialOrder : PartialOrder (Lindenbaum T) where
  le := Quotient.lift₂ (fun A B ↦ DerivableIn (ND T) ({A} ⊢ B)) <| by
    intro A B A' B' (eA : A ≡[T] A') (eB : B ≡[T] B')
    ext
    exact (equiv_iff_equiv_derivableIn.mp eB {A}).trans <|
      equiv_iff_equiv_derivableIn_hypothesis.mp eA ∅ B'
  le_refl := Quotient.ind fun A ↦ ⟨refl A⟩
  le_trans := Quotient.ind₂ fun _ _ ↦ Quotient.ind fun _ ↦ derivableIn_trans
  le_antisymm := Quotient.ind₂ fun _ _ h h' ↦ Quotient.sound ⟨h.some, h'.some⟩

instance Lindenbaum.lattice : Lattice (Lindenbaum T) where
  inf := Quotient.map₂ (· ∧ ·) fun _ _ hA _ _ hB ↦ hA.and hB
  inf_le_left := Quotient.ind₂ fun A B ↦ ⟨leftOfAnd A B⟩
  inf_le_right := Quotient.ind₂ fun A B ↦ ⟨rightOfAnd A B⟩
  le_inf := Quotient.ind₂ fun _ _ ↦ Quotient.ind fun _ ⟨D⟩ ⟨D'⟩ ↦ ⟨D.andI D'⟩
  sup := Quotient.map₂ (· ∨ ·) fun _ _ hA _ _ hB ↦ hA.or hB
  le_sup_left := Quotient.ind₂ fun A B ↦ ⟨orOfLeft A B⟩
  le_sup_right := Quotient.ind₂ fun A B ↦ ⟨orOfRight A B⟩
  sup_le := Quotient.ind₂ fun A B ↦ Quotient.ind fun _ ⟨D⟩ ⟨D'⟩ ↦
    ⟨(Derivation.refl <| A ∨ B).orE D.weakenCtx D'.weakenCtx⟩

instance Lindenbaum.boundedOrder : BoundedOrder (Lindenbaum T) where
  bot := ⟦⊥⟧
  bot_le := Quotient.ind fun A ↦ ⟨efq A <| .refl ⊥⟩
  top := ⟦⊤⟧
  le_top := Quotient.ind fun _ ↦ ⟨derivationTop.weakenCtx⟩

instance Lindenbaum.heytingAlgebra : HeytingAlgebra (Lindenbaum T) where
  himp := Quotient.map₂ (· → ·) fun _ _ hA _ _ hB ↦ hA.imp hB
  le_himp_iff := Quotient.ind₂ fun _ _ ↦ Quotient.ind fun _ ↦
    derivableIn_imp_iff_insert_and (Γ := ∅)
  compl := Quotient.map (¬·) fun _ _ hA ↦ hA.not
  himp_bot := Quotient.ind fun _ ↦ rfl

instance Lidenbaum.booleanAlgebra [IsClassical (ND₁ T) (Proposition Atom)] :
    BooleanAlgebra (Lindenbaum T) where
  le_top _ := le_top
  bot_le _ := bot_le
  inf_compl_le_bot _ := inf_compl_eq_bot.le
  top_le_sup_compl := Quotient.ind fun A ↦ ⟨(lem A).weakenCtx⟩
  himp_eq := Quotient.ind₂ fun A B ↦ Quotient.sound (imp_equiv_or_not A B)

/-- The canonical valuation into the Lindenbaum algebra of a set of axioms. -/
def Lindenbaum.val (T : Set (Proposition Atom)) : Valuation Atom (Lindenbaum T) := fun x ↦ ⟦atom x⟧

theorem Lindenbaum.val_spec (A : Proposition Atom) : (Lindenbaum.val T).interp A = ⟦A⟧ := by
  induction A with
  | atom => rfl
  | falsum => rfl
  | and A B ihA ihB => simp [Valuation.interp, ihA, ihB]; rfl
  | or A B ihA ihB => simp [Valuation.interp, ihA, ihB]; rfl
  | imp A B ihA ihB => simp [Valuation.interp, ihA, ihB]; rfl

theorem Lindenbaum.val_interp_of_mem (A : Proposition Atom) (hA : A ∈ T) :
    (Lindenbaum.val T).interp A = ⊤ := by
  rw [eq_top_iff, Lindenbaum.val_spec]
  exact ⟨ax hA⟩

/-- The **completeness theorem** for the Lindenbaum algebra of `T`: any proposition whose
interpretation for the canonical valuation is the top element is derivable. -/
theorem Lindenbaum.derivableIn_of_interp_eq_top {A : Proposition Atom} (h : (val T).interp A = ⊤) :
    DerivableIn (ND₁ T) A := by
  rw [val_spec] at h
  exact (derivable_iff_equiv_top A).mpr <| Quotient.exact h

/-- The **strong completeness theorem** for the Lindenbaum algebra of `T`: if a sequent is valid
for the canonical valuation, it is derivable. -/
theorem Lindenbaum.derivableIn_of_valid {Γ : Ctx Atom} {A : Proposition Atom}
    (h : (val T).Valid (Γ ⊢ A)) : DerivableIn (ND T) (Γ ⊢ A) := by
  obtain ⟨Γ, -, rfl⟩ := Γ.exists_list_nodup_eq
  rw [derivableIn_toFinset_iff_finiteAnd_imp]
  apply Lindenbaum.derivableIn_of_interp_eq_top
  simpa

/-- Natural deduction is sound and complete for valuations into Heyting algebras. -/
theorem derivableIn_iff_forall_interp_eq_top {A : Proposition Atom} :
    DerivableIn (ND₁ T) A ↔ ∀ {H : Type u} [HeytingAlgebra H] {v : Valuation Atom H},
      (∀ B ∈ T, v.interp B = ⊤) → v.interp A = ⊤ :=
  ⟨fun h _ _ _ hv ↦ interp_eq_top_of_derivableIn hv h,
    fun h ↦ Lindenbaum.derivableIn_of_interp_eq_top <| h Lindenbaum.val_interp_of_mem⟩

/-- Natural deduction is strongly sound and complete for valuations into Heyting algebras. -/
theorem derivableIn_iff_forall_valid {Γ : Ctx Atom} {A : Proposition Atom} :
    DerivableIn (ND T) (Γ ⊢ A) ↔ ∀ {H : Type u} [HeytingAlgebra H] {v : Valuation Atom H},
      (∀ B ∈ T, v.interp B = ⊤) → Γ.inf v.interp ≤ v.interp A :=
  ⟨fun h _ _ _ hv ↦ valid_of_derivableIn hv h,
    fun h ↦ Lindenbaum.derivableIn_of_valid <| h Lindenbaum.val_interp_of_mem⟩

theorem derivableIn_ipl_iff_forall_valid {Γ : Ctx Atom} {A : Proposition Atom} :
    DerivableIn (ND <| IPL Atom) (Γ ⊢ A) ↔
      ∀ {H : Type u} [HeytingAlgebra H] (v : Valuation Atom H), v.Valid (Γ ⊢ A) :=
  ⟨fun h _ _ _ ↦ valid_of_derivableIn_ipl h,
    fun h ↦ Lindenbaum.derivableIn_of_valid <| h (Lindenbaum.val <| IPL Atom)⟩

theorem derivableIn_cpl_iff_forall_valid {Γ : Ctx Atom} {A : Proposition Atom} :
    DerivableIn (ND <| CPL Atom) (Γ ⊢ A) ↔
      ∀ {H : Type u} [BooleanAlgebra H] (v : Valuation Atom H), v.Valid (Γ ⊢ A) :=
  ⟨fun h _ _ _ ↦ valid_of_derivableIn_cpl h,
    fun h ↦ Lindenbaum.derivableIn_of_valid <| h (Lindenbaum.val <| CPL Atom)⟩

/-- The reverse direction of `derivableIn_cpl_iff_forall_valid` can be strengthened to quantify
only over valuations with codomain `Bool`. -/
theorem derivableIn_cpl_iff_forall_valid_bool {Γ : Ctx Atom} {A : Proposition Atom} :
    DerivableIn (ND <| CPL Atom) (Γ ⊢ A) ↔ ∀ (v : Valuation Atom Bool), v.Valid (Γ ⊢ A) :=
  ⟨fun h _ ↦ valid_of_derivableIn_cpl h,
    fun h ↦ Lindenbaum.derivableIn_of_valid <| Valuation.valid_booleanAlgebra_of_bool h _⟩

/-- More refined methods (such as those based on semantic tableux) compute, given a sequent,
either a proof or an explicit countermodel in the Boolean algebra `Bool`. -/
def_wanted derivationOrValuationNotValid (Γ : Ctx Atom) (A : Proposition Atom) :
    (ND <| CPL Atom)⇓(Γ ⊢ A) ⊕ {v : Valuation Atom Bool // ¬ v.Valid (Γ ⊢ A)}

open Modal Order

/-! ### Modal (Kripke) semantics -/

/-- The **soundness theorem** for the modal translation: derivable sequents are satisfied. -/
theorem satisfies_toModal_of_derivableIn {World : Type*}
    {Γ : Ctx Atom} {B : Proposition Atom} (h : DerivableIn (ND T) (Γ ⊢ B))
    (m : Model World .y.{1, 1} Atom) [Std.Refl m.rel] [IsTrans World m.rel] {w : World}
    (hT : ∀ A ∈ T, ⇓Modal[m,w ⊨ A.toModal]) (hΓ : ∀ A ∈ Γ, ⇓Modal[m,w ⊨ A.toModal]) :
    ⇓Modal[m,w ⊨ B.toModal] := by
  rcases h with ⟨D : Derivation T Γ B⟩
  induction D generalizing w with
  | ax hA => exact hT _ hA
  | ass hA => exact hΓ _ hA
  | efq _ _ ih => exact (ih hT hΓ).elim
  | andI | andE₁ | andE₂ => grind [satisfies_toModal_and_iff]
  | orI₁ | orI₂ | orE => grind [satisfies_toModal_or_iff]
  | impI _ _ ih => grind [satisfies_toModal_imp_iff, satisfies_of_rel]
  | impE _ _ ih ih' =>
    simp_rw [satisfies_toModal_imp_iff] at ih
    exact ih hT hΓ w (refl w) <| ih' hT hΓ

/-- The **completeness theorem** for the modal translation: a proposition is derivable if and
only if its modal translation satisfied in any frame. -/
theorem derivableIn_nd₁_iff_forall_satisfies_toModal {Atom : Type u} [DecidableEq Atom]
    {T : Set (Proposition Atom)} {A : Proposition Atom} :
    DerivableIn (ND₁ T) A ↔
      ∀ {World : Type u} (m : Model World .y.{1, 1} Atom) [Std.Refl m.rel] [IsTrans World m.rel]
      (w : World), (∀ B ∈ T, ⇓Modal[m,w ⊨ B.toModal]) → ⇓Modal[m,w ⊨ A.toModal] := by
  constructor
  · intro h World m _ _ w hT
    exact satisfies_toModal_of_derivableIn h m hT (by simp)
  · apply_rw [← Lindenbaum.derivableIn_of_interp_eq_top, ← forall_satisfies_pfilterModel_iff.mp]
    intro h F hF
    apply h (pfilterModel (Lindenbaum.val T)) ⟨F, hF⟩
    simp +contextual [pfilterModel_satisfies_toModal_iff, Lindenbaum.val_interp_of_mem]

/-- The **completeness theorem** for the modal translation: a sequent is derivable if and
only if its modal translation satisfied in any frame. -/
theorem derivableIn_nd_iff_forall_satisfies_toModal {Atom : Type u} [DecidableEq Atom]
    {T : Set (Proposition Atom)} {Γ : Ctx Atom} {A : Proposition Atom} :
    DerivableIn (ND T) (Γ ⊢ A) ↔
      ∀ {World : Type u} (m : Model World .y.{1, 1} Atom) [Std.Refl m.rel] [IsTrans World m.rel]
      (w : World), (∀ B ∈ T, ⇓Modal[m,w ⊨ B.toModal]) → (∀ B ∈ Γ, ⇓Modal[m,w ⊨ B.toModal]) →
      ⇓Modal[m,w ⊨ A.toModal] := by
  rw [← Γ.empty_union, ← derivableIn_union_ax_iff_ctx, ← derivableIn_nd₁_iff_derivableIn_nd_empty,
    derivableIn_nd₁_iff_forall_satisfies_toModal]
  grind

end Cslib.Logic.PL.NaturalDeduction
