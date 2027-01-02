/-
Copyright (c) 2026 Thomas Waring. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Waring
-/
module

public import Cslib.Logics.Propositional.Defs
public import Mathlib.Order.Heyting.Hom

import Cslib.Foundations.Order.PFilter

/-! # Interpretation of propositional logic in Heyting algebras

## References

* [Sorensen & Urzyczyn, *Lectures on the Curry-Howard Isomorphism*][SorensenUrzyczyn2006]
-/

@[expose] public section

namespace Cslib.Logic.PL

open Proposition

universe u

variable {Atom : Type u} [DecidableEq Atom] {T : Set (Proposition Atom)}

/-- A valution of propositional atoms into a type, intended to be a Heyting algebra. -/
abbrev Valuation (Atom H : Type*) := Atom → H

variable {H H' : Type*} [HeytingAlgebra H] [HeytingAlgebra H'] {v : Valuation Atom H}

namespace Valuation

omit [DecidableEq Atom]

/-- Extend the valuation `v : Atom → H` to all propositions using the Heyting algebra operations on
`H`. -/
def interp (v : Valuation Atom H) : Proposition Atom → H
  | atom x => v x
  | falsum => ⊥
  | .and A B => v.interp A ⊓ v.interp B
  | .or A B => v.interp A ⊔ v.interp B
  | .imp A B => v.interp A ⇨ v.interp B

@[simp] lemma interp_atom {x} : v.interp (atom x) = v x := rfl
@[simp] lemma interp_bot : v.interp ⊥ = ⊥ := rfl
@[simp] lemma interp_top : v.interp ⊤ = ⊤ := himp_self
@[simp] lemma interp_and {A B} : v.interp (A ∧ B) = v.interp A ⊓ v.interp B := rfl
@[simp] lemma interp_or {A B} : v.interp (A ∨ B) = v.interp A ⊔ v.interp B := rfl
@[simp] lemma interp_imp {A B} : v.interp (A → B) = v.interp A ⇨ v.interp B := rfl
@[simp] lemma interp_not {A} : v.interp (¬A) = (v.interp A)ᶜ := himp_bot (v.interp A)

@[simp] lemma interp_finiteAnd [DecidableEq Atom] {Γ : List (Proposition Atom)} :
    v.interp ⋀Γ = Γ.toFinset.inf v.interp := by
  induction Γ <;> simp_all

@[simp] lemma interp_finiteOr [DecidableEq Atom] {Γ : List (Proposition Atom)} :
    v.interp ⋁Γ = Γ.toFinset.sup v.interp := by
  induction Γ <;> simp_all

/-- A sequent is valid if the `inf` of the interpretations of its premises are not larger than the
interpretation of its conclusion. -/
def Valid (v : Valuation Atom H) : @Sequent Atom → Prop
  | ⟨Γ, A⟩ => Γ.inf v.interp ≤ v.interp A

@[simp] lemma valid_iff {Γ : Ctx Atom} {A : Proposition Atom} :
    v.Valid (Γ ⊢ A) ↔ Γ.inf v.interp ≤ v.interp A := .rfl

@[simp]
theorem interp_comp_heytingHom (v : Valuation Atom H) (f : HeytingHom H H') (A : Proposition Atom) :
    Valuation.interp (f ∘ v) A = f (v.interp A) := by
  induction A <;> simp_all

private lemma finsetInf_interp_comp_heytingHom {v : Valuation Atom H} (f : HeytingHom H H')
    {Γ : Ctx Atom} : Γ.inf (interp (f ∘ v)) = f (Γ.inf v.interp) := by
  induction Γ using Finset.cons_induction <;> simp_all

theorem valid_comp_heytingHom {v : Valuation Atom H} (f : HeytingHom H H') {Γ : Ctx Atom}
    {A : Proposition Atom} (h : v.Valid (Γ ⊢ A)) : Valuation.Valid (f ∘ v) (Γ ⊢ A) := by
  rw [valid_iff, finsetInf_interp_comp_heytingHom, interp_comp_heytingHom]
  exact OrderHomClass.mono f h

@[push]
lemma not_valid_bool_iff {v : Valuation Atom Bool} {Γ : Ctx Atom} {A : Proposition Atom} :
    ¬ v.Valid (Γ ⊢ A) ↔ Γ.inf v.interp = true ∧ v.interp A = false := by
  contrapose!
  simpa [valid_iff, ne_eq, Bool.not_eq_false] using Bool.le_iff_imp

theorem valid_booleanAlgebra_of_bool {B : Type*} [BooleanAlgebra B] {Γ : Ctx Atom}
    {A : Proposition Atom} (h : ∀ v' : Valuation Atom Bool, v'.Valid (Γ ⊢ A))
    (v : Valuation Atom B) : v.Valid (Γ ⊢ A) := by
  contrapose! h
  rw [valid_iff, DistribLattice.not_le_iff_exists_pfilter_isPrime] at h
  obtain ⟨F, hF, hΓ, hA⟩ := h
  use (HeytingHom.ofClass <| hF.boundedLatticeHomBool) ∘ v
  rw [finsetInf_interp_comp_heytingHom, interp_comp_heytingHom, HeytingHom.coe_ofClass,
    hF.boundedLatticeHomBool_eq_true, hF.boundedLatticeHomBool_eq_false]
  exact ⟨hΓ, hA⟩

end Cslib.Logic.PL.Valuation
