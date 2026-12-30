/-
Copyright (c) 2026 Thomas Waring. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Waring
-/

module

public import Cslib.Foundations.Order.PFilter
public import Cslib.Logics.Modal.Unimodal.Basic
public import Cslib.Logics.Propositional.NaturalDeduction.Semantics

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

end NaturalDeduction

open Order

def pfilterFrame (H : Type*) [Preorder H] (τ : PFunctor) [τ.Unary] :
    Frame {F : PFilter H // F.IsPrime} τ := .ofRelation (· ≤ ·)

def pfilterModel {Atom H : Type*} [Preorder H] (τ : PFunctor) [τ.Unary] (v : Valuation Atom H) :
    Model {F : PFilter H // F.IsPrime} τ Atom where
  r _ F Fs := F ≤ (Fs default)
  v F x := v x ∈ (F : PFilter H)

variable {Atom H : Type*} [HeytingAlgebra H] {τ : PFunctor} [τ.Unary] [Unique τ.A]
    {v : Valuation Atom H} {F : PFilter H} {hF : F.IsPrime}

instance (v : Valuation Atom H) : Std.Refl (pfilterModel τ v).rel :=
    inferInstanceAs (Std.Refl (· ≤ ·))

instance (v : Valuation Atom H) : IsTrans _ (pfilterModel τ v).rel :=
    inferInstanceAs (IsTrans _ (· ≤ ·))

theorem pfilterModel_satisfies_toModal_iff {A : Proposition Atom} :
    ⇓Modal[pfilterModel τ v,⟨F, hF⟩ ⊨ A.toModal τ] ↔ v.interp A ∈ F := by
  induction A generalizing F with
  | atom =>
    rw [satisfies_toModal_atom_iff]
    exact ⟨(· ⟨F, hF⟩ le_rfl), fun h _ hle ↦ F.mem_of_mem_of_le h hle⟩
  | falsum => simpa [falsum_eq] using hF.bot_notMem
  | and A B aih bih => rw [and_eq, satisfies_toModal_and_iff, v.interp_and, F.inf_mem_iff, aih, bih]
  | or A B aih bih => rw [or_eq, satisfies_toModal_or_iff, v.interp_or, hF.sup_mem_iff, aih, bih]
  | imp A B aih bih =>
    rw [imp_eq, satisfies_toModal_imp_iff, v.interp_imp]
    constructor
    · intro h
      by_contra hmem
      have : v.interp B ∉ F ⊔ PFilter.principal (v.interp A) := by
        simp_rw [F.mem_sup_principal, ← le_himp_iff]
        grind [F.mem_of_le]
      obtain ⟨G, hG, hle, hB⟩ := DistribLattice.exists_pfilter_isPrime_notMem this
      apply hB
      apply_rw [← (@bih _ hG).mp, ← h ⟨G, hG⟩ (le_sup_left.trans hle), ← aih.mpr]
      exact PFilter.mem_of_mem_of_le (PFilter.mem_principal_self _) (le_sup_right.trans hle)
    · intro h ⟨G, hG⟩ (hle : F ≤ G) hA
      apply_rw [← bih.mpr, ← G.mem_of_le (inf_himp_le (a := v.interp A)), ← G.inf_mem_iff.mpr]
      exact ⟨aih.mp hA, F.mem_of_mem_of_le h hle⟩

theorem NaturalDeduction.derivableIn_iff_forall_satisfies_toModal {Atom : Type u} [DecidableEq Atom]
    {T : Set (Proposition Atom)} {A : Proposition Atom} {τ : PFunctor} [τ.Unary] [Unique τ.A] :
    DerivableIn (ND₁ T) A ↔
      ∀ {World : Type u} (m : Model World τ Atom) [Std.Refl m.rel] [IsTrans World m.rel]
      (w : World), (∀ B ∈ T, ⇓Modal[m,w ⊨ B.toModal τ]) → ⇓Modal[m,w ⊨ A.toModal τ] := by
  constructor
  · intro h World m _ _ w hT
    exact satisfies_toModal_of_derivableIn h m hT (by simp)
  · intro h
    specialize h (pfilterModel τ (Lindenbaum.val T))
    apply Lindenbaum.derivableIn_of_interp_eq_top
    contrapose! h
    simp_rw [Subtype.exists, pfilterModel_satisfies_toModal_iff]
    have hdisj : (Lindenbaum.val T).interp A ∉ (⊥ : PFilter _) := h ∘ PFilter.mem_bot_iff.mp
    obtain ⟨G, hG, hle, hA⟩ := DistribLattice.exists_pfilter_isPrime_notMem hdisj
    exact ⟨G, hG, (Lindenbaum.val_interp_of_mem · · ▸ G.top_mem), hA⟩

end Cslib.Logic.PL
