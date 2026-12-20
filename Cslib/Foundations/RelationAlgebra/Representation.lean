/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Cslib.Foundations.RelationAlgebra.Integral
public import Cslib.Foundations.RelationAlgebra.Pi
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Representable relation algebras

One of the primary notions of interest in the study of relation algebras is the notion of
*representation* by a relation algebra of concrete relations.

Recall Stone's representation for Boolean algebras which (at a low level of
generality) states that every Boolean algebra has an isomorphism into a particular "field of sets".
Tarski's hope was that an analogous property would hold for abstract relation algebras, with the
isomorphism desired being into a relation algebra of concrete relations. This turns out to be false,
with the classification and conditions for the representation of a relation algebra thus being a
matter of much interest.

## References

* [S. Givant, *Advanced Topics in Relation Algebras*][Givant2017b], Theorem 18.15 and
  Corollary 18.31
* [R. Maddux, *Nonfinite axiomatizability results for cylindric and relation algebras*][Maddux1989]
-/

@[expose] public section

universe u₁ u₂ v w

namespace Cslib.RelationAlgebra

variable {α α₁ : Type u₁} {α₂ : Type u₂} [RelationAlgebra α] [RelationAlgebra α₁]
  [RelationAlgebra α₂] {ι : Type v} {β : ι → Type w}

variable (α ι β) in
/-- A representation of a relation algebra is an injective morphism into a product of relations. -/
structure Representation where
  /-- A `RelationAlgebraHom` into a product of relations. -/
  hom : RelationAlgebraHom α (∀ i, SetRel (β i) (β i))
  injective : Function.Injective hom

variable (α) in
/-- A relation algebra is representable if a `Representation` exists. -/
def Representable : Prop := ∃ (ι : Type u₁) (β : ι → Type u₁), Nonempty (Representation α ι β)

/-- A relation algebra is representable iff homomorphisms into full set relation algebras
separate distinct elements. See the product construction in [Givant2017b], Theorem 18.15. -/
theorem representable_iff_separates :
    Representable α ↔ ∀ x y : α, x ≠ y →
      ∃ (X : Type u₁) (f : RelationAlgebraHom α (SetRel X X)), f x ≠ f y := by
  constructor
  · rintro ⟨ι, β, ⟨r⟩⟩ x y hxy
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (r.injective.ne hxy)
    exact ⟨β i, (RelationAlgebraHom.eval (fun j => SetRel (β j) (β j)) i).comp r.hom, hi⟩
  · intro h
    let I := {p : α × α // p.1 ≠ p.2}
    choose X f hf using fun p : I => h p.val.1 p.val.2 p.property
    refine ⟨I, X, ⟨.pi f, fun {x y} e => ?_⟩⟩
    by_contra hxy
    exact hf ⟨(x, y), hxy⟩ (congrFun e _)

/-- A simple relation algebra is representable iff it admits a homomorphism into the
relations on a single nonempty base. Any such homomorphism is automatically injective.
See [Givant2017b], Corollary 18.31. -/
theorem IsSimple.representable_iff [IsSimple α] :
    Representable α ↔ ∃ X : Type u₁, Nonempty X ∧ Nonempty (RelationAlgebraHom α (SetRel X X)) := by
  rw [representable_iff_separates]
  constructor
  · intro sep
    obtain ⟨X, f, hf⟩ := sep ⊥ ⊤ bot_ne_top
    refine ⟨X, ?_, ⟨f⟩⟩
    by_contra! hX
    exact hf (Subsingleton.elim _ _)
  · rintro ⟨X, hX, ⟨f⟩⟩ x y hxy
    exact ⟨X, f, (IsSimple.injective f).ne hxy⟩

/-- An integral relation algebra is representable iff it admits a homomorphism into the
relations on a single nonempty base. -/
theorem IsIntegral.representable_iff [IsIntegral α] :
    Representable α ↔ ∃ X : Type u₁, Nonempty X ∧ Nonempty (RelationAlgebraHom α (SetRel X X)) :=
  IsSimple.representable_iff

/-- Representations can be precomposed with injective homomorphisms. -/
def Representation.compInjective (r : Representation α₂ ι β) (f : RelationAlgebraHom α₁ α₂)
    (hf : Function.Injective f) : Representation α₁ ι β where
  hom := r.hom.comp f
  injective := r.injective.comp hf

/-- Representations can be precomposed with equivalences. -/
def Representation.compEquiv (r : Representation α₂ ι β) (e : RelationAlgebraEquiv α₁ α₂) :
    Representation α₁ ι β := r.compInjective e.toHom e.toHom_injective

/-- A relation algebra that embeds into a representable relation algebra is representable. -/
theorem Representable.of_injective (f : RelationAlgebraHom α α₁) (hf : Function.Injective f)
    (h : Representable α₁) : Representable α :=
  let ⟨ι, β, ⟨r⟩⟩ := h
  ⟨ι, β, ⟨r.compInjective f hf⟩⟩

/-- Representability is preserved by equivalence. -/
theorem Representable.of_equiv (e : RelationAlgebraEquiv α α₁) (h : Representable α₁) :
    Representable α :=
  h.of_injective e.toHom e.toHom_injective

theorem _root_.Cslib.RelationAlgebraEquiv.representable_iff (e : RelationAlgebraEquiv α α₁) :
    Representable α ↔ Representable α₁ :=
  ⟨fun h ↦ h.of_equiv e.symm, fun h ↦ h.of_equiv e⟩

open Filter in
/-- A finite cover of the off-diagonal pairs on an infinite set contains a triangle in
one of its relations. The relations need not be symmetric or pairwise disjoint. -/
theorem exists_triangle_of_finite_cover {X C : Type*} [Infinite X] [Finite C]
    (R : C → X → X → Prop) (cover : ∀ x y, x ≠ y → ∃ b, R b x y) :
    ∃ b x y z, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ R b x y ∧ R b y z ∧ R b x z := by
  let u := hyperfilter X
  -- One relation covers almost every outgoing edge at almost every vertex.
  have row (x : X) : ∃ b, ∀ᶠ y in u, x ≠ y ∧ R b x y := by
    apply Ultrafilter.eventually_exists_iff.mp
    filter_upwards [(eventually_cofinite_ne x).filter_mono hyperfilter_le_cofinite] with y hy
    obtain ⟨b, hb⟩ := cover x y hy.symm
    exact ⟨b, hy.symm, hb⟩
  obtain ⟨b, hb⟩ : ∃ b, ∀ᶠ x in u, ∀ᶠ y in u, x ≠ y ∧ R b x y :=
    Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall row)
  obtain ⟨x, hx⟩ := hb.exists
  obtain ⟨y, ⟨xy, hxy⟩, hy⟩ := (hx.and hb).exists
  obtain ⟨z, ⟨xz, hxz⟩, yz, hyz⟩ := (hx.and hy).exists
  exact ⟨b, x, y, z, xy, yz, xz, hxy, hyz, hxz⟩

/-- If finitely many triangle-free elements cover diversity in a simple representable
relation algebra, then the algebra is finite. This adapts the Ramsey argument in
[Maddux1989], Theorem 12(vi), to an infinite base. -/
theorem Representable.finite_of_finite_cover [IsSimple α] {C : Type*} [Fintype C]
    (hr : Representable α) (B : C → α) (cover : 1 ⊔ Finset.univ.sup B = ⊤)
    (avoid : ∀ b, Disjoint (B b * B b) (B b)) : Finite α := by
  obtain ⟨X, hX, ⟨f⟩⟩ := IsSimple.representable_iff.mp hr
  suffices Finite X from Finite.of_injective f (IsSimple.injective f)
  by_contra! h
  have edge (x y : X) (hne : x ≠ y) : ∃ b, (x, y) ∈ f (B b) := by
    have e : (x, y) ∈ f ⊤ := by rw [map_top]; trivial
    rw [← cover, map_sup, map_one, map_finset_sup, Finset.sup_eq_iSup] at e
    simpa [Set.iSup_eq_iUnion] using Or.resolve_left e hne
  obtain ⟨b, x, y, z, _, _, _, xy, yz, xz⟩ :=
    exists_triangle_of_finite_cover (fun b x y => (x, y) ∈ f (B b)) edge
  have e : (x, z) ∈ f (B b * B b ⊓ B b) := by
    rw [map_inf, map_mul]
    exact ⟨SetRel.mem_mul.mpr ⟨y, xy, yz⟩, xz⟩
  rw [disjoint_iff.mp (avoid b), map_bot] at e
  exact e

/-- A `Representation α ι β` in arbitrary universes can be contracted to the universe of `α`. -/
proof_wanted representable_univ (r : Representation α ι β) : Representable α

end Cslib.RelationAlgebra
