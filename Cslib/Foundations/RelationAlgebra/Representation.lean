/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Cslib.Foundations.RelationAlgebra.Pi
public import Mathlib.Basic.Countable.Small
public import Mathlib.Logic.Small.Set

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

/-! ### Contracting a representation to the universe of `α` -/

section Universe

open SetRel

variable {X : Type w} {Y : Type*} (f : RelationAlgebraHom α (SetRel X X))

/-- Restricting a homomorphism into the relations on `X` along an injective map `e : Y → X` gives a
homomorphism, provided that the range of `e` contains a witness for every composition between two
of its points. -/
def _root_.Cslib.RelationAlgebraHom.restrict (e : Y → X) (he : e.Injective)
    (hcomp : ∀ u v a b, e u ~[f a * f b] e v → ∃ w, e u ~[f a] e w ∧ e w ~[f b] e v) :
    RelationAlgebraHom α (SetRel Y Y) where
  toFun a := {p | e p.1 ~[f a] e p.2}
  map_sup' a b := by ext; simp [map_sup]
  map_inf' a b := by ext; simp [map_inf]
  map_top' := by ext; simp [map_top]
  map_bot' := by ext; simp
  map_one' := by ext ⟨u, v⟩; simp [map_one, he.eq_iff]
  map_mul' a b := by
    ext ⟨u, v⟩
    simp only [map_mul, Set.mem_ofPred_eq, mem_mul]
    refine ⟨fun h => hcomp u v a b h, ?_⟩
    rintro ⟨w, huw, hwv⟩
    exact ⟨e w, huw, hwv⟩
  map_star' a := by ext ⟨u, v⟩; simp [map_star]

@[simp]
theorem _root_.Cslib.RelationAlgebraHom.mem_restrict {e : Y → X} {he : e.Injective} {hcomp}
    {a : α} {u v : Y} :
    u ~[f.restrict e he hcomp a] v ↔ e u ~[f a] e v :=
  .rfl

open Classical in
/-- A chosen point witnessing that the first two components are related by the composition of the
images of the last two components, if such a point exists. -/
private noncomputable def witness (p : X × X × α × α) : X :=
  if h : ∃ w, p.1 ~[f p.2.2.1] w ∧ w ~[f p.2.2.2] p.2.1 then h.choose else p.1

/-- Adds the chosen witnesses for all pairs of points of `s` and all pairs of elements of `α`. -/
private noncomputable def witnessStep (s : Set X) : Set X :=
  s ∪ Set.range fun q : s × s × α × α => witness f (q.1, q.2.1, q.2.2)

/-- The points reachable from `x` and `y` by repeatedly adding chosen witnesses. -/
private noncomputable def witnessClosure (x y : X) : Set X :=
  ⋃ n, (witnessStep f)^[n] {x, y}

private theorem small_iterate_witnessStep (s : Set X) [Small.{u₁} s] (n : ℕ) :
    Small.{u₁} ((witnessStep f)^[n] s) := by
  induction n with
  | zero => assumption
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact small_union ..

private instance (x y : X) : Small.{u₁} (witnessClosure f x y) :=
  have := small_pair.{u₁} x y
  have := small_iterate_witnessStep f {x, y}
  small_iUnion _

private theorem monotone_iterate_witnessStep (s : Set X) :
    Monotone fun n => (witnessStep f)^[n] s :=
  monotone_nat_of_le_succ fun n => by
    simp only [Function.iterate_succ_apply']
    exact Set.subset_union_left

private theorem witnessClosure_comp {x y u v : X} (hu : u ∈ witnessClosure f x y)
    (hv : v ∈ witnessClosure f x y) {a b : α} (h : u ~[f a * f b] v) :
    ∃ w ∈ witnessClosure f x y, u ~[f a] w ∧ w ~[f b] v := by
  obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hu
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hv
  have hu' := monotone_iterate_witnessStep f {x, y} (le_max_left m n) hm
  have hv' := monotone_iterate_witnessStep f {x, y} (le_max_right m n) hn
  have hex : ∃ w, u ~[f a] w ∧ w ~[f b] v := h
  refine ⟨witness f (u, v, a, b), Set.mem_iUnion.mpr ⟨max m n + 1, ?_⟩, ?_⟩
  · rw [Function.iterate_succ_apply']
    exact Or.inr ⟨(⟨u, hu'⟩, ⟨v, hv'⟩, a, b), rfl⟩
  · simpa [witness, hex] using hex.choose_spec

/-- A homomorphism into the relations on a type in an arbitrary universe can be replaced by a
homomorphism into the relations on a type in the universe of `α`, while keeping the relationship
between any two given points. This is a downward Löwenheim–Skolem argument: we only keep the points
reachable from the two given points by repeatedly choosing witnesses for compositions. -/
private theorem exists_small_hom (x y : X) :
    ∃ (Z : Type u₁) (g : RelationAlgebraHom α (SetRel Z Z)) (x' y' : Z),
      ∀ a, x' ~[g a] y' ↔ x ~[f a] y := by
  let s := witnessClosure f x y
  let e : Shrink.{u₁} s → X := fun z => ((equivShrink s).symm z).val
  have he : e.Injective := Subtype.val_injective.comp (equivShrink s).symm.injective
  have hmem (z : X) (hz : z ∈ s) : e (equivShrink s ⟨z, hz⟩) = z := by simp [e]
  refine ⟨Shrink.{u₁} s, f.restrict e he ?_, equivShrink s ⟨x, ?_⟩, equivShrink s ⟨y, ?_⟩, ?_⟩
  · intro u v a b h
    obtain ⟨w, hw, huw, hwv⟩ := witnessClosure_comp f ((equivShrink s).symm u).property
      ((equivShrink s).symm v).property h
    exact ⟨equivShrink s ⟨w, hw⟩, by simpa [hmem w hw] using huw, by simpa [hmem w hw] using hwv⟩
  · exact Set.mem_iUnion.mpr ⟨0, by simp⟩
  · exact Set.mem_iUnion.mpr ⟨0, by simp⟩
  · intro a
    simp [e]

/-- A `Representation α ι β` in arbitrary universes can be contracted to the universe of `α`. -/
theorem representable_univ (r : Representation α ι β) : Representable α := by
  have key (a b : α) (hab : a ≠ b) :
      ∃ (Y : Type u₁) (g : RelationAlgebraHom α (SetRel Y Y)), g a ≠ g b := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (r.injective.ne hab)
    obtain ⟨⟨x, y⟩, hxy⟩ := not_forall.mp (mt Set.ext hi)
    obtain ⟨Y, g, x', y', hg⟩ :=
      exists_small_hom ((RelationAlgebraHom.eval (fun i => SetRel (β i) (β i)) i).comp r.hom) x y
    refine ⟨Y, g, fun h => hxy ?_⟩
    simpa [hg] using Set.ext_iff.mp h (x', y')
  choose Y g hg using key
  refine ⟨{p : α × α // p.1 ≠ p.2}, fun p => Y _ _ p.property,
    ⟨RelationAlgebraHom.pi fun p => g _ _ p.property, fun a b h => ?_⟩⟩
  by_contra hab
  exact hg a b hab (congrFun h ⟨(a, b), hab⟩)

end Universe

end Cslib.RelationAlgebra
