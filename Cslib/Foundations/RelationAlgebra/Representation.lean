/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Cslib.Foundations.RelationAlgebra.Pi
import Cslib.Foundations.Combinatorics.InfiniteGraphRamsey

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

* [S. Givant, *Advanced Topics in Relation Algebras*][Givant2017b], Sections 18.3 and 18.5
* [R. D. Maddux, *Nonfinite axiomatizability results for cylindric and relation
  algebras*][Maddux1989]
* [R. Hirsch and I. Hodkinson, *Strongly representable atom structures of relation
  algebras*][HirschHodkinson2002], proof of Theorem 10, p. 1826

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

/-- An injective morphism into a single full relation algebra as a representation. -/
def Representation.single {X : Type*} (f : RelationAlgebraHom α (SetRel X X))
    (hf : Function.Injective f) : Representation α PUnit (fun _ => X) where
  hom := .pi fun _ => f
  injective := fun _ _ h => hf (congrFun h PUnit.unit)

@[simp]
theorem Representation.eval_comp_single {X : Type*} (f : RelationAlgebraHom α (SetRel X X))
    (hf : Function.Injective f) :
    (RelationAlgebraHom.eval _ PUnit.unit).comp (Representation.single f hf).hom = f := rfl

variable (α) in
/-- A relation algebra is representable if a `Representation` exists. -/
def Representable : Prop := ∃ (ι : Type u₁) (β : ι → Type u₁), Nonempty (Representation α ι β)

theorem representable_iff_forall_exists_map_ne_bot :
    Representable α ↔ ∀ a : α, a ≠ ⊥ →
      ∃ (X : Type u₁) (f : RelationAlgebraHom α (SetRel X X)), f a ≠ ⊥ := by
  constructor
  · rintro ⟨ι, β, ⟨r⟩⟩ a ha
    let f := (RelationAlgebraHom.piEquiv α _).symm r.hom
    obtain ⟨i, hi⟩ := (RelationAlgebraHom.injective_pi_iff f).mp r.injective a ha
    exact ⟨β i, f i, hi⟩
  · intro h
    choose X f hf using fun a : {a : α // a ≠ ⊥} => h a a.property
    refine ⟨_, X, ⟨.pi f, (RelationAlgebraHom.injective_pi_iff f).mpr ?_⟩⟩
    exact fun a ha => ⟨⟨a, ha⟩, hf _⟩

theorem representable_iff_forall_map_eq_bot :
    Representable α ↔
      ∀ a : α, (∀ (X : Type u₁) (f : RelationAlgebraHom α (SetRel X X)), f a = ⊥) → a = ⊥ := by
  simp only [representable_iff_forall_exists_map_ne_bot, ne_eq, ← not_forall, not_imp_not]

theorem Representable.exists_hom [Nontrivial α] (hr : Representable α) :
    ∃ X : Type u₁, Nonempty X ∧ Nonempty (RelationAlgebraHom α (SetRel X X)) := by
  obtain ⟨X, f, hf⟩ := representable_iff_forall_exists_map_ne_bot.mp hr ⊤ top_ne_bot
  obtain ⟨⟨x, _⟩, _⟩ := Set.ne_empty_iff_nonempty.mp hf
  exact ⟨X, ⟨x⟩, ⟨f⟩⟩

theorem IsSimple.representable_of_hom [IsSimple α] {X : Type u₁} [Nonempty X]
    (f : RelationAlgebraHom α (SetRel X X)) : Representable α :=
  ⟨_, _, ⟨Representation.single f (IsSimple.injective f)⟩⟩

/-- A simple relation algebra is representable if and only if it admits a homomorphism
into a full relation algebra on a nonempty set. -/
theorem IsSimple.representable_iff [IsSimple α] :
    Representable α ↔ ∃ X : Type u₁, Nonempty X ∧ Nonempty (RelationAlgebraHom α (SetRel X X)) :=
  ⟨Representable.exists_hom, fun ⟨_, _, ⟨f⟩⟩ => IsSimple.representable_of_hom f⟩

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

section FiniteCover

variable {X C : Type*} [Fintype C]

/-- If `1ᶜ ≤ Finset.univ.sup B`, every ordered pair `(x, y)` of distinct points in `X`
has at least one color `b : C`, meaning `(x, y) ∈ f (B b)`. -/
theorem _root_.Cslib.RelationAlgebraHom.pairwise_of_finite_cover
    (f : RelationAlgebraHom α (SetRel X X)) (B : C → α) (cover : 1ᶜ ≤ Finset.univ.sup B) :
    Pairwise fun x y ↦ ∃ b, (x, y) ∈ f (B b) := by
  intro x y hxy
  have h : (x, y) ∈ f (1ᶜ : α) := by simpa [map_compl'] using hxy
  simpa using OrderHomClass.mono f cover h

/-- If finitely many colors cover all ordered pairs of distinct points without
a monochromatic triangle, then `X` is finite. -/
theorem _root_.Cslib.RelationAlgebraHom.finite_base_of_finite_cover
    (f : RelationAlgebraHom α (SetRel X X)) (B : C → α)
    (cover : 1ᶜ ≤ Finset.univ.sup B) (avoid : ∀ b, Disjoint (B b * B b) (B b)) : Finite X := by
  by_contra!
  obtain ⟨b, v, hv⟩ := infinite_graph_ramsey_of_finite_cover (f.pairwise_of_finite_cover B cover)
  have hd := (avoid b).map f
  rw [map_mul, Set.disjoint_right] at hd
  exact hd (hv zero_lt_two) ⟨v 1, hv zero_lt_one, hv one_lt_two⟩

/-- A simple representable relation algebra is finite if, in a square representation,
finitely many colors cover all ordered pairs of distinct points without a
monochromatic triangle. -/
theorem Representable.finite_of_finite_cover [IsSimple α] (hr : Representable α) (B : C → α)
    (cover : 1ᶜ ≤ Finset.univ.sup B) (avoid : ∀ b, Disjoint (B b * B b) (B b)) : Finite α := by
  obtain ⟨X, hX, ⟨f⟩⟩ := hr.exists_hom
  have := f.finite_base_of_finite_cover B cover avoid
  exact Finite.of_injective f (IsSimple.injective f)

end FiniteCover

/-- A `Representation α ι β` in arbitrary universes can be contracted to the universe of `α`. -/
proof_wanted representable_univ (r : Representation α ι β) : Representable α

end Cslib.RelationAlgebra
