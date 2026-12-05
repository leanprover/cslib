/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import Cslib.Logics.Modal.Unimodal.Cube

namespace Cslib.Logic.Modal.Unimodal

open scoped Proposition

variable {Atom : Type*} {φ : Proposition Atom}

-- A single world cannot refute this formula. Two worlds with different valuations can.
private abbrev p : Proposition Unit := .atom ()

example : (p → □p : Proposition Unit) ∉ K Unit := by
  let m : Model Bool Unit := ⟨Frame.ofRelation fun _ _ => True, fun w _ => w = true⟩
  intro h
  have hbox := Satisfies.imp_iff_imp.mp (h Bool m (Set.mem_univ _) true) rfl
  exact Bool.false_ne_true (Satisfies.box_iff_forall.mp hbox false trivial)

-- Compound modal logics contain conjunctions of the axioms validated by their combined frame
-- conditions. Defining them as unions of the individual logics loses these conjunctions.

example : ((◇◇φ → ◇φ) ∧ (◇φ → □◇φ) : Proposition Atom) ∈ K45 Atom := by
  intro World m h w
  let : IsTrans World m.rel := h.1
  let : Relation.RightEuclidean m.rel := h.2
  apply Satisfies.and_iff_and.mpr
  exact ⟨Satisfies.unimodal_four _ φ _ _, Satisfies.unimodal_five _ φ _ _⟩

example : ((□φ → ◇φ) ∧ (◇◇φ → ◇φ) : Proposition Atom) ∈ D4 Atom := by
  intro World m h w
  let : Relation.Serial m.rel := h.1
  let : IsTrans World m.rel := h.2
  apply Satisfies.and_iff_and.mpr
  exact ⟨Satisfies.d _ φ _ _, Satisfies.unimodal_four _ φ _ _⟩

example : ((□φ → ◇φ) ∧ (◇φ → □◇φ) : Proposition Atom) ∈ D5 Atom := by
  intro World m h w
  let : Relation.Serial m.rel := h.1
  let : Relation.RightEuclidean m.rel := h.2
  apply Satisfies.and_iff_and.mpr
  exact ⟨Satisfies.d _ φ _ _, Satisfies.unimodal_five _ φ _ _⟩

example :
    Proposition.and (□φ → ◇φ) (Proposition.and (◇◇φ → ◇φ) (◇φ → □◇φ)) ∈
      D45 Atom := by
  intro World m h w
  let : Relation.Serial m.rel := h.1
  let : IsTrans World m.rel := h.2.1
  let : Relation.RightEuclidean m.rel := h.2.2
  simp only [Proposition.and_def, Satisfies.and_iff_and]
  exact ⟨Satisfies.d _ φ _ _, Satisfies.unimodal_four _ φ _ _, Satisfies.unimodal_five _ φ _ _⟩

example : ((□φ → ◇φ) ∧ (φ → □◇φ) : Proposition Atom) ∈ DB Atom := by
  intro World m h w
  let : Relation.Serial m.rel := h.1
  let : Std.Symm m.rel := h.2
  apply Satisfies.and_iff_and.mpr
  exact ⟨Satisfies.d _ φ _ _, Satisfies.unimodal_b _ φ _ _⟩

example : ((φ → ◇φ) ∧ (φ → □◇φ) : Proposition Atom) ∈ TB Atom := by
  intro World m h w
  let : Std.Refl m.rel := h.1
  let : Std.Symm m.rel := h.2
  apply Satisfies.and_iff_and.mpr
  exact ⟨Satisfies.t _ φ _ _, Satisfies.unimodal_b _ φ _ _⟩

example : ((φ → □◇φ) ∧ (◇φ → □◇φ) : Proposition Atom) ∈ KB5 Atom := by
  intro World m h w
  let : Std.Symm m.rel := h.1
  let : Relation.RightEuclidean m.rel := h.2
  apply Satisfies.and_iff_and.mpr
  exact ⟨Satisfies.unimodal_b _ φ _ _, Satisfies.unimodal_five _ φ _ _⟩

example : ((φ → ◇φ) ∧ (◇◇φ → ◇φ) : Proposition Atom) ∈ S4 Atom := by
  intro World m h w
  let : Std.Refl m.rel := h.1
  let : IsTrans World m.rel := h.2
  apply Satisfies.and_iff_and.mpr
  exact ⟨Satisfies.t _ φ _ _, Satisfies.unimodal_four _ φ _ _⟩

example :
    Proposition.and (φ → ◇φ) (Proposition.and (◇◇φ → ◇φ) (◇φ → □◇φ)) ∈
      S5 Atom := by
  intro World m h w
  let : Std.Refl m.rel := h.1
  let : IsTrans World m.rel := h.2.1
  let : Relation.RightEuclidean m.rel := h.2.2
  simp only [Proposition.and_def, Satisfies.and_iff_and]
  exact ⟨Satisfies.t _ φ _ _, Satisfies.unimodal_four _ φ _ _, Satisfies.unimodal_five _ φ _ _⟩

end Cslib.Logic.Modal.Unimodal
