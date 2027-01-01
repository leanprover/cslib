/-
Copyright (c) 2026 Thomas Waring. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Waring
-/

module

public import Cslib.Foundations.Order.PFilter
public import Cslib.Logics.Modal.Unimodal.Basic
public import Cslib.Logics.Propositional.Semantics.Algebraic

/-! # Translation of (intuitionistic) propositional logic into (S4) modal logic

This file implements the call-by-value translation of propositional into modal logic given in
§9.2 of [Troelstra2000]. As shown by the lemmas `satisfies_toModal_*_iff`, the semantics of this
translation are exactly the conventional ones for Kripke frames (here the conditional that the
valuation be monotonic on atoms is ensured by enclosing them in a box).

## Main definitions

* `Cslib.Logic.PL.Proposition.toModal` : translate a `PL.Proposition` into a modal one over the
  `PFunctor` `y` (a canonical choice for `{τ : PFunctor} [τ.Unary] [Unique τ.A]`).
* `Cslib.Logic.PL.pfilterModel` : the modal model corresponding to a valuation into a Heyting
  algebra.

## Main results

* `Cslib.Logic.PL.Proposition.satisfies_toModal_*_iff` : the semantics of the translation correspond
  to the conventional definitions for Kripke frames.
* `Cslib.Logic.PL.pfilterModel_satisfies_toModal_iff` : the model `pfilterModel` faithfully
  reproduces the algebraic semantics.

## References

* [Troelstra & Schwichtenberg, *Basic Proof Theory*, §9.2][Troelstra2000]
* [Sorensen & Urzyczyn, *Lectures on the Curry-Howard Isomorphism*, §2][SorensenUrzyczyn2006]
-/

@[expose] public section

universe u

namespace Cslib.Logic.PL

open Proposition InferenceSystem DerivableIn

open Modal hiding Proposition

variable {Atom : Type u} {A B : Proposition Atom}

namespace Proposition

/-- Call-by-value translation of propositional logic into modal logic. -/
def toModal : Proposition Atom → Modal.Proposition PFunctor.y.{1, 1} Atom
  | atom x => □(.atom x)
  | falsum => ⊥
  | and A B => A.toModal ∧ B.toModal
  | or A B => A.toModal ∨ B.toModal
  | imp A B => □(A.toModal → B.toModal)

@[simp] lemma toModal_atom {x : Atom} : (atom x).toModal = (□(.atom x)) := rfl
@[simp] lemma toModal_bot : (⊥ : Proposition Atom).toModal = ⊥ := rfl
@[simp] lemma toModal_and : (A ∧ B).toModal = (A.toModal ∧ B.toModal) := rfl
@[simp] lemma toModal_or : (A ∨ B).toModal = (A.toModal ∨ B.toModal) := rfl
@[simp] lemma toModal_imp : (A → B).toModal = (□(A.toModal → B.toModal)) := rfl

variable {World : Type*} {m : Model World .y.{1, 1} Atom} {w : World}

lemma satisfies_toModal_atom_iff {x : Atom} :
    ⇓Modal[m,w ⊨ (atom x).toModal] ↔ ∀ w', m.rel w w' → m.v w' x :=
  Satisfies.box_iff_forall

lemma not_satisfies_toModal_bot : ¬⇓Modal[m,w ⊨ (⊥ : Proposition Atom).toModal] := by simp

lemma satisfies_toModal_and_iff :
    ⇓Modal[m,w ⊨ (A ∧ B).toModal] ↔ ⇓Modal[m,w ⊨ A.toModal] ∧ ⇓Modal[m,w ⊨ B.toModal] :=
  Satisfies.and_iff_and

lemma satisfies_toModal_or_iff :
  ⇓Modal[m,w ⊨ (A ∨ B).toModal] ↔ ⇓Modal[m,w ⊨ A.toModal] ∨ ⇓Modal[m,w ⊨ B.toModal] := .rfl

lemma satisfies_toModal_imp_iff : ⇓Modal[m,w ⊨ (A → B).toModal] ↔
    ∀ w', m.rel w w' → ⇓Modal[m,w' ⊨ A.toModal] → ⇓Modal[m,w' ⊨ B.toModal] := by
  simp_rw [toModal_imp, Satisfies.box_iff_forall, Satisfies.imp_iff_imp]

lemma satisfies_toModal_not_iff :
    ⇓Modal[m,w ⊨ (¬ A).toModal] ↔ ∀ w', m.rel w w' → ¬ ⇓Modal[m,w' ⊨ A.toModal] := by
  simp_rw [← A.not_def, toModal_imp, Satisfies.box_iff_forall, Satisfies.imp_iff_imp,
    not_satisfies_toModal_bot]

lemma satisfies_toModal_top : ⇓Modal[m,w ⊨ (⊤ : Proposition Atom).toModal] := by
  simp_rw [show (⊤ : Proposition Atom) = (⊥ → ⊥ : Proposition Atom) from rfl,
    satisfies_toModal_imp_iff]
  exact fun _ _ h ↦ h

lemma satisfies_toModal_finiteAnd {Γ : List (Proposition Atom)} :
    ⇓Modal[m,w ⊨ (⋀Γ).toModal] ↔ ∀ A ∈ Γ, ⇓Modal[m,w ⊨ A.toModal] := by
  induction Γ with
  | nil => simpa using satisfies_toModal_top
  | cons => simp_all [Satisfies.and_iff_and]

lemma satisfies_toModal_finiteOr {Γ : List (Proposition Atom)} :
    ⇓Modal[m,w ⊨ (⋁Γ).toModal] ↔ ∃ A ∈ Γ, ⇓Modal[m,w ⊨ A.toModal] := by
  induction Γ with
  | nil => simp
  | cons => simp_all [Satisfies.or_iff_or]

lemma satisfies_of_rel [IsTrans World m.rel] {w w' : World} (h : ⇓Modal[m,w ⊨ A.toModal])
    (hrel : m.rel w w') : ⇓Modal[m,w' ⊨ A.toModal] := by
  induction A generalizing w w' with
  | atom =>
    rw [satisfies_toModal_atom_iff] at h ⊢
    exact fun w'' hrel' ↦ h w'' (_root_.trans hrel hrel')
  | falsum => exact h
  | and A B aih bih => grind [satisfies_toModal_and_iff]
  | or A B aih bih => grind [satisfies_toModal_or_iff]
  | imp A B aih bih =>
    rw [imp_def, satisfies_toModal_imp_iff] at h ⊢
    exact fun w'' hrel' hA ↦ h w'' (_root_.trans hrel hrel') hA

end Proposition

open Order PFilter

/-- The modal model induced by a valuation: the worlds are prime filters ordered by inclusion, and
an atom is valid at a filter if its valuation belongs to that filter. -/
def pfilterModel {Atom H : Type*} [Preorder H] (v : Valuation Atom H) :
    Model {F : PFilter H // F.IsPrime} .y.{1, 1} Atom where
  r _ F Fs := F ≤ (Fs default)
  v F x := v x ∈ (F : PFilter H)

@[simp]
lemma pfilterModel_rel_iff {Atom H : Type*} [Preorder H] (v : Valuation Atom H) {F G : PFilter H}
    (hF : F.IsPrime) (hG : G.IsPrime) : (pfilterModel v).rel ⟨F, hF⟩ ⟨G, hG⟩ ↔ F ≤ G := .rfl

variable {Atom H : Type*} [HeytingAlgebra H] {v : Valuation Atom H} {F : PFilter H} {hF : F.IsPrime}

instance (v : Valuation Atom H) : Std.Refl (pfilterModel v).rel :=
    inferInstanceAs (Std.Refl (· ≤ ·))

instance (v : Valuation Atom H) : IsTrans _ (pfilterModel v).rel :=
    inferInstanceAs (IsTrans _ (· ≤ ·))

/-- The modal model `pfilterModel v` faithfully encodes the algebraic semantics defined by `v`:
satisfaction in that model is characterised by the interpretation under `v`. -/
theorem pfilterModel_satisfies_toModal_iff {A : Proposition Atom} :
    ⇓Modal[pfilterModel v,⟨F, hF⟩ ⊨ A.toModal] ↔ v.interp A ∈ F := by
  induction A generalizing F with
  | atom =>
    rw [satisfies_toModal_atom_iff]
    exact ⟨(· ⟨F, hF⟩ le_rfl), fun h _ hle ↦ F.mem_of_mem_of_le h hle⟩
  | falsum => simpa [falsum_def] using hF.bot_notMem
  | and A B aih bih =>
    rw [and_def, satisfies_toModal_and_iff, v.interp_and, F.inf_mem_iff, aih, bih]
  | or A B aih bih => rw [or_def, satisfies_toModal_or_iff, v.interp_or, hF.sup_mem_iff, aih, bih]
  | imp A B aih bih =>
    simp_rw [imp_def, satisfies_toModal_imp_iff, v.interp_imp, aih, bih, Subtype.forall,
      pfilterModel_rel_iff, GeneralizedHeytingAlgebra.himp_mem_pfilter_iff]

theorem forall_satisfies_pfilterModel_iff {A : Proposition Atom} :
    (∀ (F : PFilter H) (hF : F.IsPrime), ⇓Modal[pfilterModel v,⟨F, hF⟩ ⊨ A.toModal]) ↔
      v.interp A = ⊤ := by
  simp_rw [pfilterModel_satisfies_toModal_iff]
  exact ⟨DistribLattice.eq_top_of_forall_pfilter_isPrime_mem, fun hA F _ ↦ hA ▸ F.top_mem⟩

end Cslib.Logic.PL
