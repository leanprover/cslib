/-
Copyright (c) 2026 Fabrizio Montesi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Montesi, Marianna Girlando
-/

module

public import Cslib.Logics.Modal.Unimodal.Basic

import Cslib.Foundations.Relation.Euclidean

/-! # Modal Logic Cube

This module formalises the Modal Cube for basic modal logic, including all the 15 foundational modal
logics and their relationships.

Each logic is the set of propositions valid in all models whose accessibility relation satisfies
the frame conditions of the logic. Models range over all types of worlds in the universe of `Atom`.
Fixing just one type of worlds can validate extra formulas. For instance, every formula
is vacuously valid on an empty frame, and `p → □p` holds on every one-world frame but
fails when a world satisfying `p` can see another world where `p` is false.
Use `logic` directly to restrict validity to a particular class of models.

## References

* [P. Blackburn, M. de Rijke, Y. Venema, *Modal Logic*][Blackburn2001]

-/

@[expose] public section

namespace Cslib.Logic.Modal.Unimodal

universe u

/-- The modal logic K. -/
@[scoped grind =]
def K (Atom : Type u) : Set (Proposition Atom) :=
  {φ | ∀ World : Type u, φ ∈ logic (Set.univ (α := Model World Atom))}

/-- The modal logic T. -/
@[scoped grind =]
def T (Atom : Type u) : Set (Proposition Atom) :=
  {φ | ∀ World : Type u, φ ∈ logic {m : Model World Atom | Std.Refl m.rel}}

/-- The modal logic B. -/
@[scoped grind =]
def B (Atom : Type u) : Set (Proposition Atom) :=
  {φ | ∀ World : Type u, φ ∈ logic {m : Model World Atom | Std.Symm m.rel}}

/-- The modal logic 4. -/
@[scoped grind =]
def Four (Atom : Type u) : Set (Proposition Atom) :=
  {φ | ∀ World : Type u, φ ∈ logic {m : Model World Atom | IsTrans World m.rel}}

/-- The modal logic 5. -/
@[scoped grind =]
def Five (Atom : Type u) : Set (Proposition Atom) :=
  {φ | ∀ World : Type u, φ ∈ logic {m : Model World Atom | Relation.RightEuclidean m.rel}}

/-- The modal logic K45. -/
@[scoped grind =]
def K45 (Atom : Type u) : Set (Proposition Atom) :=
  {φ | ∀ World : Type u, φ ∈ logic {m : Model World Atom |
    IsTrans World m.rel ∧ Relation.RightEuclidean m.rel}}

/-- The modal logic D. -/
@[scoped grind =]
def D (Atom : Type u) : Set (Proposition Atom) :=
  {φ | ∀ World : Type u, φ ∈ logic {m : Model World Atom | Relation.Serial m.rel}}

/-- The modal logic D4. -/
@[scoped grind =]
def D4 (Atom : Type u) : Set (Proposition Atom) :=
  {φ | ∀ World : Type u, φ ∈ logic {m : Model World Atom |
    Relation.Serial m.rel ∧ IsTrans World m.rel}}

/-- The modal logic D5. -/
@[scoped grind =]
def D5 (Atom : Type u) : Set (Proposition Atom) :=
  {φ | ∀ World : Type u, φ ∈ logic {m : Model World Atom |
    Relation.Serial m.rel ∧ Relation.RightEuclidean m.rel}}

/-- The modal logic D45. -/
@[scoped grind =]
def D45 (Atom : Type u) : Set (Proposition Atom) :=
  {φ | ∀ World : Type u, φ ∈ logic {m : Model World Atom |
    Relation.Serial m.rel ∧ IsTrans World m.rel ∧ Relation.RightEuclidean m.rel}}

/-- The modal logic DB. -/
@[scoped grind =]
def DB (Atom : Type u) : Set (Proposition Atom) :=
  {φ | ∀ World : Type u, φ ∈ logic {m : Model World Atom | Relation.Serial m.rel ∧ Std.Symm m.rel}}

/-- The modal logic TB. -/
@[scoped grind =]
def TB (Atom : Type u) : Set (Proposition Atom) :=
  {φ | ∀ World : Type u, φ ∈ logic {m : Model World Atom | Std.Refl m.rel ∧ Std.Symm m.rel}}

/-- The modal logic KB5. -/
@[scoped grind =]
def KB5 (Atom : Type u) : Set (Proposition Atom) :=
  {φ | ∀ World : Type u, φ ∈ logic {m : Model World Atom |
    Std.Symm m.rel ∧ Relation.RightEuclidean m.rel}}

/-- The modal logic S4. -/
@[scoped grind =]
def S4 (Atom : Type u) : Set (Proposition Atom) :=
  {φ | ∀ World : Type u, φ ∈ logic {m : Model World Atom | Std.Refl m.rel ∧ IsTrans World m.rel}}

/-- The modal logic S5. -/
@[scoped grind =]
def S5 (Atom : Type u) : Set (Proposition Atom) :=
  {φ | ∀ World : Type u, φ ∈ logic {m : Model World Atom |
    Std.Refl m.rel ∧ IsTrans World m.rel ∧ Relation.RightEuclidean m.rel}}

section Order

/-! ## Ordering of Modal Logics

This section proves the essential inclusions of modal logics. Inclusions among compound logics
follow by forgetting frame conditions in their defining model classes.
-/

open scoped Proposition
open Set

theorem k_subset_d : K Atom ⊆ D Atom := by
  grind only [subset_def, D, K, = ofPred_true, = logic, mem_ofPred_eq, = Proposition.valid]

theorem k_subset_b : K Atom ⊆ B Atom := by
  grind only [subset_def, B, K, = ofPred_true, = logic, mem_ofPred_eq, = Proposition.valid]

theorem k_subset_four : K Atom ⊆ Four Atom := by
  grind only [subset_def, Four, K, = ofPred_true, = logic, mem_ofPred_eq, = Proposition.valid]

theorem k_subset_five : K Atom ⊆ Five Atom := by
  grind only [subset_def, Five, K, = ofPred_true, = logic, mem_ofPred_eq, = Proposition.valid]

open scoped Relation in
theorem d_subset_t : D Atom ⊆ T Atom := by
  grind

theorem k_subset_t : (K Atom ⊆ T Atom) := by
  calc
    K Atom ⊆ D Atom := k_subset_d
    D Atom ⊆ T Atom := d_subset_t

end Order

section Validity

/-! ## Validity

This section showcases how to prove the expected validities in the different modal logics.
-/

open InferenceSystem

open scoped Satisfies

/-- The axiom K is valid in the logic K. -/
theorem K.k_valid : (□(φ₁ → φ₂) → (□φ₁ → □φ₂) : Proposition Atom) ∈ K Atom := by
  open scoped Proposition in grind

/-- The axiom T is valid in the logic T. -/
theorem T.t_valid : (φ → ◇φ : Proposition Atom) ∈ T Atom := by
  intro _ _ h
  grind [Satisfies.unimodal_t (instRefl := h)]

end Validity

end Cslib.Logic.Modal.Unimodal
