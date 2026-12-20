/-
Copyright (c) 2026 Luis Henrique Costa Neto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luis Henrique Costa Neto
-/

module

public import Cslib.Languages.PetriNet.Basic
public import Mathlib.Algebra.Group.Finsupp
public import Mathlib.Data.Finsupp.Multiset

/-!
# Markings as multisets

A marking `Marking P := P → ℕ` is the multiplicity function of a multiset of places.
When the set of places is finite, this file makes the correspondence with Mathlib's
`Multiset P` explicit.

## Main definitions

- `Marking.equivMultiset`: for finitely many places, markings and multisets of places are
  equivalent as additive monoids.

## Main statements

- `Marking.count_equivMultiset`: the multiplicity of `p` in the multiset is `M p`.
- `Marking.equivMultiset_le_iff`: the equivalence preserves and reflects the order.

## References

* [T. Murata, *Petri Nets: Properties, Analysis and Applications*][Murata1989]
-/

@[expose] public section

namespace Cslib.PetriNet

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- For finitely many places, a marking is a multiset of places: `M p` is the
multiplicity of `p`. -/
noncomputable def Marking.equivMultiset : Marking P ≃+ Multiset P :=
  Finsupp.addEquivFunOnFinite.symm.trans Multiset.toFinsupp.symm

@[simp]
theorem Marking.count_equivMultiset (M : Marking P) (p : P) :
    (Marking.equivMultiset M).count p = M p := by
  rw [← Multiset.toFinsupp_apply]
  simp [Marking.equivMultiset]
  rfl

theorem Marking.equivMultiset_le_iff {M M' : Marking P} :
    Marking.equivMultiset M ≤ Marking.equivMultiset M' ↔ M ≤ M' := by
  simp [Multiset.le_iff_count, Pi.le_def]

end Cslib.PetriNet
