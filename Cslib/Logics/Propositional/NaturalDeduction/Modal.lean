/-
Copyright (c) 2025 Thomas Waring. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Waring
-/

module

public import Cslib.Logics.Modal.Unimodal.Basic
public import Cslib.Logics.Propositional.NaturalDeduction.Basic

/-!-/

@[expose] public section

universe u

namespace Cslib.Logic.PL

open Proposition InferenceSystem DerivableIn

open Modal hiding Proposition

variable {Atom : Type u} {τ : PFunctor} [τ.Unary] [Unique τ.A] {A B : Proposition Atom}

namespace Proposition

/-- Call-by-value translation of propositional logic into modal logic. -/
def toModal (τ : PFunctor) [τ.Unary] [Unique τ.A] :
    Proposition Atom → Modal.Proposition τ Atom
  | atom x => □(.atom x)
  | falsum => ⊥
  | and A B => A.toModal τ ∧ B.toModal τ
  | or A B => A.toModal τ ∨ B.toModal τ
  | imp A B => □(A.toModal τ → B.toModal τ)

@[simp] lemma toModal_atom {x : Atom} : (atom x).toModal τ = (□(.atom x)) := rfl
@[simp] lemma toModal_bot : (⊥ : Proposition Atom).toModal τ = ⊥ := rfl
@[simp] lemma toModal_and :
  (A ∧ B).toModal τ = (A.toModal τ ∧ B.toModal τ) := rfl
@[simp] lemma toModal_or :
  (A ∨ B).toModal τ = (A.toModal τ ∨ B.toModal τ) := rfl
@[simp] lemma toModal_imp :
  (A → B).toModal τ = (□(A.toModal τ → B.toModal τ)) := rfl

variable {World : Type*} {m : Model World τ Atom} {w : World}

lemma satisfies_toModal_atom_iff {x : Atom} :
    ⇓Modal[m,w ⊨ (atom x).toModal τ] ↔ ∀ w', m.rel w w' → m.v w' x :=
  Satisfies.box_iff_forall

lemma not_satisfies_toModal_bot : ¬⇓Modal[m,w ⊨ (⊥ : Proposition Atom).toModal τ] := by simp

lemma satisfies_toModal_and_iff :
    ⇓Modal[m,w ⊨ (A ∧ B).toModal τ] ↔ ⇓Modal[m,w ⊨ A.toModal τ] ∧ ⇓Modal[m,w ⊨ B.toModal τ] :=
  Satisfies.and_iff_and

lemma satisfies_toModal_or_iff :
  ⇓Modal[m,w ⊨ (A ∨ B).toModal τ] ↔ ⇓Modal[m,w ⊨ A.toModal τ] ∨ ⇓Modal[m,w ⊨ B.toModal τ] := .rfl

lemma satisfies_toModal_imp_iff : ⇓Modal[m,w ⊨ (A → B).toModal τ] ↔
    ∀ w', m.rel w w' → ⇓Modal[m,w' ⊨ A.toModal τ] → ⇓Modal[m,w' ⊨ B.toModal τ] := by
  simp_rw [toModal_imp, Satisfies.box_iff_forall, Satisfies.imp_iff_imp]

lemma satisfies_toModal_not_iff :
    ⇓Modal[m,w ⊨ (¬ A).toModal τ] ↔ ∀ w', m.rel w w' → ¬ ⇓Modal[m,w' ⊨ A.toModal τ] := by
  simp_rw [← A.not_eq, toModal_imp, Satisfies.box_iff_forall, Satisfies.imp_iff_imp,
    not_satisfies_toModal_bot]

lemma satisfies_of_rel [IsTrans World m.rel] {w w' : World} (h : ⇓Modal[m,w ⊨ A.toModal τ])
    (hrel : m.rel w w') : ⇓Modal[m,w' ⊨ A.toModal τ] := by
  induction A generalizing w w' with
  | atom =>
    rw [satisfies_toModal_atom_iff] at h ⊢
    exact fun w'' hrel' ↦ h w'' (_root_.trans hrel hrel')
  | falsum => exact h
  | and A B aih bih => grind [satisfies_toModal_and_iff]
  | or A B aih bih => grind [satisfies_toModal_or_iff]
  | imp A B aih bih =>
    rw [imp_eq, satisfies_toModal_imp_iff] at h ⊢
    exact fun w'' hrel' hA ↦ h w'' (_root_.trans hrel hrel') hA

end Proposition

namespace NaturalDeduction

variable {Atom : Type u} [DecidableEq Atom] {T : Set (Proposition Atom)}
  {τ : PFunctor} [τ.Unary] [Unique τ.A] {World : Type*}

theorem satisfies_toModal_of_derivableIn
    {Γ : Ctx Atom} {B : Proposition Atom} (h : DerivableIn (ND T) (Γ ⊢ B))
    (m : Model World τ Atom) [Std.Refl m.rel] [IsTrans World m.rel] {w : World}
    (hT : ∀ A ∈ T, ⇓Modal[m,w ⊨ A.toModal τ]) (hΓ : ∀ A ∈ Γ, ⇓Modal[m,w ⊨ A.toModal τ]) :
    ⇓Modal[m,w ⊨ B.toModal τ] := by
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

end Cslib.Logic.PL.NaturalDeduction
