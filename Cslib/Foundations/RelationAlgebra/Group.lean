/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Cslib.Foundations.RelationAlgebra.AtomStructure
public import Cslib.Foundations.RelationAlgebra.Representation
public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
public import Mathlib.Algebra.Group.Action.Prod
public import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Group relation algebras

Every group forms an atom structure (and thus a complex algebra) by defining composition as
`X * Y = {f * g | f ∈ X, g ∈ Y}` and inheriting the inverse and (set containing) identity. These
are some of the most common ways of constructing the representation of a relation algebra, so we
also provide a predicate for being representable by a group and the data of the Cayley
representation.

## References

* [Steven Givant, *Introduction to Relation Algebras*][Givant2017a], Sections 3.5, 7.6
* [J. D. Monk, *On representable relation algebras*][Monk1964]

-/

@[expose] public section

universe u

namespace Cslib.RelationAlgebra

namespace AtomStructure

variable {G : Type*} [Group G]

variable (G) in
/-- The atom structure of a group. -/
def ofGroup : AtomStructure G where
  conv g := g⁻¹
  id := {1}
  cycles := {(f, g, h) | f * g = h}

@[simp]
theorem ofGroup_conv (g : G) : (ofGroup G).conv g = g⁻¹ := rfl

@[simp]
theorem mem_ofGroup_id {g : G} : g ∈ (ofGroup G).id ↔ g = 1 := .rfl

@[simp]
theorem mem_ofGroup_cycles {f g h : G} : (f, g, h) ∈ (ofGroup G).cycles ↔ f * g = h := .rfl

instance : LawfulAtomStructure (ofGroup G) where
  assoc := by simp +contextual [mul_assoc]
  id_cycle_right := by simp
  exists_id_cycle_right r := by simp
  cycle_left := by simp

variable (G) in
/-- TODO -/
def cayleyHom : (pair G).BoundedHom (ofGroup G) where
  toFun := fun (g, h) => g⁻¹ * h
  map_conv' := by simp
  map_mem_id' := by simp [Prod.forall, inv_mul_eq_one]
  mem_id_of_map' := by simp [Prod.forall, inv_mul_eq_one]
  map_cycles' := by simp +contextual [Prod.forall, mul_assoc]
  exists_cycle' := by
    rintro r s ⟨g, h⟩ hc
    exact ⟨(g, g * r), (g * r, h), by simp,
      by simp [← mem_ofGroup_cycles.mp hc, mul_assoc], by simp⟩

end AtomStructure

open AtomStructure

namespace ComplexAlgebra

variable {G : Type*} [Group G]

instance isIntegral_ofGroup : IsIntegral (ComplexAlgebra (ofGroup G)) :=
  (isIntegral_iff _).mpr ⟨1, rfl⟩

lemma ofGroup_isRelRefl_iff (x : ComplexAlgebra (ofGroup G)) : IsRelRefl x ↔ 1 ∈ x := by
  simp [isRelRefl_iff, le_iff_mem_imp_mem]

lemma ofGroup_isRelSymm_iff (x : ComplexAlgebra (ofGroup G)) :
  IsRelSymm x ↔ ∀ {g : G}, g ∈ x → g⁻¹ ∈ x := ComplexAlgebra.isRelSymm_iff x

lemma ofGroup_isRelTrans_iff (x : ComplexAlgebra (ofGroup G)) :
    IsRelTrans x ↔ ∀ {g₁ g₂ : G}, g₁ ∈ x → g₂ ∈ x → g₁ * g₂ ∈ x := by
  simp [ComplexAlgebra.isRelTrans_iff]

theorem ofGroup_carrier_eq_subgroup (x : ComplexAlgebra (ofGroup G)) :
    IsRelRefl x ∧ IsRelSymm x ∧ IsRelTrans x ↔ ∃ H : Subgroup G, (x : Set G) = H := by
  rw [ofGroup_isRelRefl_iff, ofGroup_isRelSymm_iff, ofGroup_isRelTrans_iff]
  constructor
  · intro ⟨one_mem', inv_mem', mul_mem'⟩
    exact ⟨{carrier := x, mul_mem', one_mem', inv_mem'}, rfl⟩
  · cases x
    rintro ⟨H, rfl⟩
    simp +contextual [H.mul_mem]

variable (G) in
/-- The Cayley representation of the complex algebra of a group. -/
def cayley : RelationAlgebraHom (ComplexAlgebra (ofGroup G)) (SetRel G G) :=
  (pairEquiv G).toHom.comp (comap (cayleyHom G))

@[simp]
theorem mem_cayley {x : ComplexAlgebra (ofGroup G)} {g h : G} :
    (g, h) ∈ cayley G x ↔ g⁻¹ * h ∈ x := .rfl

theorem cayley_injective : Function.Injective (cayley G) :=
  IsSimple.injective _

theorem mem_range_cayley {r : SetRel G G} :
    r ∈ Set.range (cayley G) ↔ ∀ g h k : G, (g, h) ∈ r → (k * g, k * h) ∈ r := by
  constructor
  · rintro ⟨x, rfl⟩
    simp
  · intro hinv
    use ⟨{k | (1, k) ∈ r}⟩
    ext ⟨g, h⟩
    constructor
    · simpa using hinv 1 (g⁻¹ * h) g
    · simpa using hinv g h g⁻¹

open scoped Pointwise in
theorem _root_.MulAction.set_mem_fixedPoints_iff {G α : Type*} [Group G] [MulAction G α]
    {s : Set α} : s ∈ MulAction.fixedPoints G (Set α) ↔ ∀ g : G, g • s ⊆ s :=
  ⟨fun h g => (h g).subset, fun h g => (h g).antisymm (Set.subset_smul_set_iff.mpr (h g⁻¹))⟩

open scoped Pointwise in
/-- `cayley` represents `ComplexAlgebra (ofGroup G)` by the left-invariant relations on `G`. -/
theorem range_cayley : Set.range (cayley G) = MulAction.fixedPoints G (SetRel G G) := by
  ext
  simp [↓mem_range_cayley, ↓MulAction.set_mem_fixedPoints_iff, Set.smul_set_subset_iff]
  grind

theorem representable_ofGroup (G : Type u) [Group G] : Representable (ComplexAlgebra (ofGroup G)) :=
  IsSimple.representable_of_hom (cayley G)

end ComplexAlgebra

/-- A relation algebra is `GroupRepresentable` if it embeds into the complex algebra of a group. -/
def GroupRepresentable (α : Type u) [RelationAlgebra α] : Prop :=
  ∃ (G : Type u) (_ : Group G) (f : RelationAlgebraHom α (ComplexAlgebra (ofGroup G))),
    Function.Injective f

namespace GroupRepresentable

variable {α α' : Type u} [RelationAlgebra α] [RelationAlgebra α']

/-- A relation algebra that embeds into an algebra representable over a group is itself
representable over a group. -/
theorem of_injective (f : RelationAlgebraHom α α') (hf : Function.Injective f) :
    GroupRepresentable α' → GroupRepresentable α :=
  fun ⟨G, _, g, hg⟩ => ⟨G, inferInstance, g.comp f, hg.comp hf⟩

/-- A relation algebra representable over a group is representable. -/
theorem representable : GroupRepresentable α → Representable α :=
  fun ⟨G, _, f, hf⟩ => (ComplexAlgebra.representable_ofGroup G).of_injective f hf

/-- A relation algebra representable over a group is integral. -/
theorem isIntegral : GroupRepresentable α → IsIntegral α :=
  fun ⟨_, _, f, hf⟩ => f.isIntegral_of_injective hf

end GroupRepresentable

end Cslib.RelationAlgebra
