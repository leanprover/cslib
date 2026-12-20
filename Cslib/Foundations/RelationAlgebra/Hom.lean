/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Cslib.Foundations.Data.SetRel
public import Cslib.Foundations.RelationAlgebra.Basic
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.Algebra.Star.MonoidHom

/-!
# Morphisms and isomorphisms of relation algebras

-/

@[expose] public section

namespace Cslib

theorem injective_iff_map_eq_bot {α β F : Type*} [BooleanAlgebra α] [BooleanAlgebra β]
    [FunLike F α β] [BoundedLatticeHomClass F α β] (f : F) :
    Function.Injective f ↔ ∀ a : α, f a = ⊥ → a = ⊥ :=
  injective_iff_map_eq_zero (BoundedLatticeHom.ofClass f).asBoolRing

theorem injective_iff_map_ne_bot {α β F : Type*} [BooleanAlgebra α] [BooleanAlgebra β]
    [FunLike F α β] [BoundedLatticeHomClass F α β] (f : F) :
    Function.Injective f ↔ ∀ a : α, a ≠ ⊥ → f a ≠ ⊥ :=
  (injective_iff_map_eq_bot f).trans congr(∀ _, $(not_imp_not.symm))

/-- The type of relation algebra homomorphisms from `α` to `β`, preserving both the Boolean algebra
  and composition operations -/
structure RelationAlgebraHom (α β : Type*) [RelationAlgebra α] [RelationAlgebra β]
    extends BoundedLatticeHom α β, StarMonoidHom α β

open RelationAlgebraHom in
attribute [nolint docBlame] toStarMonoidHom toBoundedLatticeHom

/-- The type of relation algebra equivalence from `α` to `β`, preserving both the Boolean algebra
  and composition operations -/
structure RelationAlgebraEquiv (α β : Type*) [RelationAlgebra α] [RelationAlgebra β]
    extends toOrderIso : OrderIso α β, StarMulEquiv α β

attribute [nolint docBlame] RelationAlgebraEquiv.toStarMulEquiv

namespace RelationAlgebraHom

variable {α β γ : Type*} [RelationAlgebra α] [RelationAlgebra β] [RelationAlgebra γ]

instance : FunLike (RelationAlgebraHom α β) α β where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; simp_all

instance : BoundedLatticeHomClass (RelationAlgebraHom α β) α β where
  map_sup f := f.map_sup'
  map_inf f := f.map_inf'
  map_top f := f.map_top'
  map_bot f := f.map_bot'

instance : MonoidHomClass (RelationAlgebraHom α β) α β where
  map_mul f := f.map_mul'
  map_one f := f.map_one'

instance : StarHomClass (RelationAlgebraHom α β) α β where
  map_star f := f.map_star'

/-- See Note [custom simps projection]. -/
def Simps.apply (f : RelationAlgebraHom α β) : α → β := f

initialize_simps_projections RelationAlgebraHom (toFun → apply)

@[ext]
theorem ext {f g : RelationAlgebraHom α β} (h : ∀ a, f a = g a) : f = g :=
  DFunLike.ext _ _ h

protected theorem mono (f : RelationAlgebraHom α β) : Monotone f := OrderHomClass.mono f

/-- The relation algebra morphism of a function that preserves the relation algebra operations. -/
@[simps!]
def ofTarski (f : α → β)
    (map_sup : ∀ x y, f (x ⊔ y) = f x ⊔ f y) (map_compl : ∀ x, f xᶜ = (f x)ᶜ)
    (map_mul : ∀ x y, f (x * y) = f x * f y) (map_one : f 1 = 1)
    (map_star : ∀ x, f (star x) = star (f x)) : RelationAlgebraHom α β :=
  have map_top : f ⊤ = ⊤ := by simpa [map_compl] using map_sup 1 1ᶜ
  { toFun := f
    map_sup' := map_sup
    map_inf' x y := by simpa [map_sup, map_compl] using map_compl (xᶜ ⊔ yᶜ)
    map_top' := map_top
    map_bot' := by simpa [map_top] using map_compl ⊤
    map_mul' := map_mul
    map_one' := map_one
    map_star' := map_star }

/-- `id` as a `RelationAlgebraHom` -/
protected def id (α : Type*) [RelationAlgebra α] : RelationAlgebraHom α α :=
  { BoundedLatticeHom.id α, StarMonoidHom.id α with }

/-- Composition of `RelationAlgebraHom` -/
def comp (f : RelationAlgebraHom β γ) (g : RelationAlgebraHom α β) : RelationAlgebraHom α γ :=
  { f.toBoundedLatticeHom.comp g.toBoundedLatticeHom,
    f.toStarMonoidHom.comp g.toStarMonoidHom with }

@[simp]
theorem id_apply (a : α) : RelationAlgebraHom.id α a = a := rfl

@[simp]
theorem comp_apply (f : RelationAlgebraHom β γ) (g : RelationAlgebraHom α β) (a : α) :
    f.comp g a = f (g a) := rfl

theorem isIntegral_of_injective [RelationAlgebra.IsIntegral β] (f : RelationAlgebraHom α β)
    (hf : Function.Injective f) : RelationAlgebra.IsIntegral α where
  isAtom_one := by
    apply (orderEmbeddingOfInjective f hf).isAtom_of_map_bot_of_image (map_bot f)
    change IsAtom (f 1)
    rw [map_one]
    exact RelationAlgebra.IsIntegral.isAtom_one

/-- TODO -/
theorem isAtomic_of_atoms_in_range [IsAtomic β] (f : RelationAlgebraHom α β)
    (hf : Function.Injective f) (h : ∀ b, IsAtom b → b ∈ Set.range f) : IsAtomic α where
  eq_bot_or_exists_atom_le x := by
    rcases eq_bot_or_exists_atom_le (f x) with hx | ⟨b, hb, hbx⟩
    · exact Or.inl (hf (hx.trans (map_bot f).symm))
    obtain ⟨a, rfl⟩ := h b hb
    let e := orderEmbeddingOfInjective f hf
    exact Or.inr ⟨a, e.isAtom_of_map_bot_of_image (map_bot f) hb, e.le_iff_le.mp hbx⟩

/-- TODO -/
theorem trivialStar_of_injective [TrivialStar β] (f : RelationAlgebraHom α β)
    (hf : Function.Injective f) : TrivialStar α where
  star_trivial a := hf (by rw [map_star, star_trivial])

end RelationAlgebraHom

namespace RelationAlgebra

variable {α β : Type*} [RelationAlgebra α] [RelationAlgebra β] [Nontrivial β]

theorem IsSimple.injective [IsSimple α] (f : RelationAlgebraHom α β) : Function.Injective f := by
  rw [injective_iff_map_ne_bot]
  intro a hne ha
  simpa [ha] using congr(f $(top_mul_mul_top hne))

theorem IsIntegral.injective [IsIntegral α] (f : RelationAlgebraHom α β) : Function.Injective f :=
  IsSimple.injective f

end RelationAlgebra

namespace RelationAlgebraEquiv

variable {α β γ : Type*} [RelationAlgebra α] [RelationAlgebra β] [RelationAlgebra γ]

instance : EquivLike (RelationAlgebraEquiv α β) α β where
  coe f := f.toFun
  inv f := f.invFun
  left_inv f := f.left_inv
  right_inv f := f.right_inv
  coe_injective' f g h := by cases f; cases g; simp_all

instance : OrderIsoClass (RelationAlgebraEquiv α β) α β where
  map_le_map_iff f := f.map_rel_iff'

instance : MulEquivClass (RelationAlgebraEquiv α β) α β where
  map_mul f := f.map_mul'

instance : StarHomClass (RelationAlgebraEquiv α β) α β where
  map_star f := f.map_star'

@[ext]
theorem ext {f g : RelationAlgebraEquiv α β} (h : ∀ a, f a = g a) : f = g :=
  DFunLike.ext _ _ h

/-- The symmetric `RelationAlgebraEquiv` -/
def symm (f : RelationAlgebraEquiv α β) : RelationAlgebraEquiv β α :=
  { f.toOrderIso.symm, f.toStarMulEquiv.symm with }

/-- See Note [custom simps projection]. -/
def Simps.apply (e : RelationAlgebraEquiv α β) : α → β := e

/-- See Note [custom simps projection]. -/
def Simps.symm_apply (e : RelationAlgebraEquiv α β) : β → α := e.symm

initialize_simps_projections RelationAlgebraEquiv (toFun → apply, invFun → symm_apply)

/-- The reflexive `RelationAlgebraEquiv` -/
@[simps!]
protected def refl (α : Type*) [RelationAlgebra α] : RelationAlgebraEquiv α α :=
  { OrderIso.refl α, StarMulEquiv.refl α with }

/-- The transitive `RelationAlgebraEquiv` -/
@[simps!]
def trans (f : RelationAlgebraEquiv α β) (g : RelationAlgebraEquiv β γ) :
    RelationAlgebraEquiv α γ :=
  { f.toOrderIso.trans g.toOrderIso, f.toStarMulEquiv.trans g.toStarMulEquiv with
    toFun a := g (f a), invFun c := f.symm (g.symm c)}

/-- The `RelationAlgebraHom` underlying an `RelationAlgebraEquiv` -/
@[simps]
def toHom (f : RelationAlgebraEquiv α β) : RelationAlgebraHom α β :=
  { OrderIso.toBoundedLatticeHom f.toOrderIso, f.toStarMulEquiv.toStarMonoidHom with
    toFun := f}

@[simp]
theorem symm_apply_apply (f : RelationAlgebraEquiv α β) (a : α) : f.symm (f a) = a :=
  f.left_inv a

@[simp]
theorem apply_symm_apply (f : RelationAlgebraEquiv α β) (b : β) : f (f.symm b) = b :=
  f.right_inv b

/-- Promote a bijective homomorphism to an equivalence. -/
@[simps apply]
noncomputable def ofBijective {f : RelationAlgebraHom α β} (hf : Function.Bijective f) :
    RelationAlgebraEquiv α β where
  toFun := f
  __ := StarMulEquiv.ofBijective f.toStarMonoidHom hf
  map_rel_iff' {_ _} := by
    refine ⟨fun h ↦ ?_, (f.mono ·)⟩
    rwa [← sup_eq_right, ← hf.injective.eq_iff, map_sup f, sup_eq_right]

lemma toHom_bijective (e : RelationAlgebraEquiv α β) : Function.Bijective e.toHom :=
  EquivLike.bijective e

lemma toHom_injective (e : RelationAlgebraEquiv α β) : Function.Injective e.toHom :=
  EquivLike.injective e

lemma inj {e : RelationAlgebraEquiv α β} {x y : α} : e x = e y ↔ x = y :=
  (EquivLike.injective e).eq_iff

lemma toHom_surjective (e : RelationAlgebraEquiv α β) : Function.Surjective e.toHom :=
  EquivLike.surjective e

/-- Construct an equivalence from a homomorphism and an inverse. -/
@[simps!]
def ofHomInv (f : RelationAlgebraHom α β) (g : RelationAlgebraHom β α)
    (hfg : ∀ b : β, f (g b) = b) (hgf : ∀ a : α, g (f a) = a) : RelationAlgebraEquiv α β where
  __ := OrderIso.ofHomInv (.ofClass f) (.ofClass g) (by ext x; exact hfg x) (by ext x; exact hgf x)
  map_mul' := map_mul f
  map_star' := map_star f

@[simp]
theorem isAtom_apply_iff (e : RelationAlgebraEquiv α β) : IsAtom (e a) ↔ IsAtom a :=
  OrderIso.isAtom_iff e.toOrderIso a

@[simp]
theorem star_apply_eq_iff (e : RelationAlgebraEquiv α β) : star (e a) = e a ↔ star a = a := by
  simp [← map_star]

@[simp]
theorem apply_le_compl_one_iff (e : RelationAlgebraEquiv α β) {a : α} : e a ≤ 1ᶜ ↔ a ≤ 1ᶜ := by
  rw [← map_one e, ← map_compl' e, map_le_map_iff]

@[simp]
theorem apply_le_one_iff (e : RelationAlgebraEquiv α β) {a : α} : e a ≤ 1 ↔ a ≤ 1 := by
  rw [← map_one e, map_le_map_iff]

open RelationAlgebra

@[simp]
theorem apply_mem_identityAtoms_iff (e : RelationAlgebraEquiv α β) {a : α} :
    e a ∈ identityAtoms β ↔ a ∈ identityAtoms α := by
  simp [identityAtoms]

@[simp]
theorem apply_mem_symmetricDiversityAtoms_iff (e : RelationAlgebraEquiv α β) {a : α} :
    e a ∈ symmetricDiversityAtoms β ↔ a ∈ symmetricDiversityAtoms α := by
  simp [symmetricDiversityAtoms]

@[simp]
theorem apply_mem_nonsymmetricDiversityAtoms_iff (e : RelationAlgebraEquiv α β) {a : α} :
    e a ∈ nonsymmetricDiversityAtoms β ↔ a ∈ nonsymmetricDiversityAtoms α := by
  simp [nonsymmetricDiversityAtoms]

theorem ncard_identityAtoms (e : RelationAlgebraEquiv α β) :
    (identityAtoms α).ncard = (identityAtoms β).ncard :=
  Nat.card_congr (e.toEquiv.subtypeEquiv fun _ => e.apply_mem_identityAtoms_iff.symm)

theorem ncard_symmetricDiversityAtoms (e : RelationAlgebraEquiv α β) :
    (symmetricDiversityAtoms α).ncard = (symmetricDiversityAtoms β).ncard :=
  Nat.card_congr (e.toEquiv.subtypeEquiv fun _ => e.apply_mem_symmetricDiversityAtoms_iff.symm)

theorem ncard_nonsymmetricDiversityAtoms (e : RelationAlgebraEquiv α β) :
    (nonsymmetricDiversityAtoms α).ncard = (nonsymmetricDiversityAtoms β).ncard :=
  Nat.card_congr (e.toEquiv.subtypeEquiv fun _ => e.apply_mem_nonsymmetricDiversityAtoms_iff.symm)

omit [RelationAlgebra α] [RelationAlgebra β] in
/-- An equivalence between types lifts to an equivalence between their algebras of relations. -/
@[simps!]
def setRelOfEquiv (e : α ≃ β) : RelationAlgebraEquiv (SetRel α α) (SetRel β β) where
  __ := SetRel.mapEquiv e e
  map_rel_iff' := SetRel.map_subset_map_iff e.injective e.injective
  map_mul' _ _ := SetRel.map_comp_of_injective e.injective
  map_star' _ := SetRel.map_inv.symm

end RelationAlgebraEquiv

end Cslib
