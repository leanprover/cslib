/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Cslib.Foundations.RelationAlgebra.Hom
public import Cslib.Foundations.RelationAlgebra.SpecialElements

/-!
# Atom structures

This module defines atom structures and their complex relation algebras. It also constructs the
atom structure of an atomic relation algebra and reconstructs a complete atomic relation algebra
from its atom structure.

## References

* [Steven Givant, *Advanced Topics in Relation Algebras*][Givant2017b]

-/

@[expose] public section

namespace Cslib.RelationAlgebra

/-- The data of an atom structure. -/
structure AtomStructure (α : Type*) where
  /-- The converse operation, presented as a function for stating the cycle rules. -/
  conv : α → α
  /-- The set of identity atoms. -/
  id : Set α
  /-- The set of atom cycles, where `(r, s, t)` represents `t ≤ r * s`. -/
  cycles : Set (α × α × α)

/-- `LawfulAtomStructure` asserts the cycles of an atom structure follow associativity, converse,
and identity conditions, so that its complex algebra is a relation algebra. -/
class LawfulAtomStructure {α : Type*} (A : AtomStructure α) : Prop where
  assoc : (r, q, p) ∈ A.cycles → (s, t, q) ∈ A.cycles →
    ∃ q', (q', t, p) ∈ A.cycles ∧ (r, s, q') ∈ A.cycles
  id_cycle_right : s ∈ A.id → (r, s, p) ∈ A.cycles → p = r
  exists_id_cycle_right (r) : ∃ s ∈ A.id, (r, s, r) ∈ A.cycles
  cycle_left : (r, s, t) ∈ A.cycles → (A.conv r, t, s) ∈ A.cycles

namespace AtomStructure

variable {α : Type*} (A : AtomStructure α) [LawfulAtomStructure A]

theorem assoc {r q p s t : α} (h₁ : (r, q, p) ∈ A.cycles) (h₂ : (s, t, q) ∈ A.cycles) :
    ∃ q', (q', t, p) ∈ A.cycles ∧ (r, s, q') ∈ A.cycles :=
  LawfulAtomStructure.assoc h₁ h₂

theorem id_cycle_right {s r p : α} (hs : s ∈ A.id) (h : (r, s, p) ∈ A.cycles) : p = r :=
  LawfulAtomStructure.id_cycle_right hs h

theorem exists_id_cycle_right (r : α) : ∃ s ∈ A.id, (r, s, r) ∈ A.cycles :=
  LawfulAtomStructure.exists_id_cycle_right r

theorem cycle_left {r s t : α} (h : (r, s, t) ∈ A.cycles) : (A.conv r, t, s) ∈ A.cycles :=
  LawfulAtomStructure.cycle_left h

@[simp, grind =]
theorem conv_conv (r : α) : A.conv (A.conv r) = r := by
  grind [A.id_cycle_right, => A.cycle_left, A.exists_id_cycle_right r]

theorem conv_cycles {r s t : α} (h : (r, s, t) ∈ A.cycles) :
    (A.conv s, A.conv r, A.conv t) ∈ A.cycles := by
  obtain ⟨e, he, hs⟩ := A.exists_id_cycle_right s
  obtain ⟨q, hq, hsq⟩ := A.assoc (A.cycle_left hs) (A.cycle_left h)
  grind [A.id_cycle_right he (A.cycle_left hq)]

theorem assoc_symm {r s t p q : α} (h₁ : (q, t, p) ∈ A.cycles) (h₂ : (r, s, q) ∈ A.cycles) :
    ∃ q', (r, q', p) ∈ A.cycles ∧ (s, t, q') ∈ A.cycles := by
  obtain ⟨u, hu₁, hu₂⟩ := A.assoc (A.conv_cycles h₁) (A.conv_cycles h₂)
  exact ⟨A.conv u, by simpa using A.conv_cycles hu₁, by simpa using A.conv_cycles hu₂⟩

theorem conv_eq_self_of_mem_id {r : α} (hr : r ∈ A.id) : A.conv r = r := by
  grind [A.id_cycle_right, => A.cycle_left, A.exists_id_cycle_right r, A.conv_cycles]

theorem id_cycle_left {s r p : α} (hs : s ∈ A.id) (h : (s, r, p) ∈ A.cycles) : p = r :=
  Function.Involutive.injective A.conv_conv <|
    A.id_cycle_right hs (A.conv_eq_self_of_mem_id hs ▸ A.conv_cycles h)

theorem exists_id_cycle_left (r : α) : ∃ s ∈ A.id, (s, r, r) ∈ A.cycles := by
  obtain ⟨s, hs, h⟩ := A.exists_id_cycle_right (A.conv r)
  exact ⟨s, hs, by simpa [A.conv_eq_self_of_mem_id hs] using A.conv_cycles h⟩

end AtomStructure

/-- TODO -/
structure AtomStructure.Hom {α β : Type*} (A : AtomStructure α) (B : AtomStructure β) where
  /-- TODO -/
  toFun : α → β
  map_conv' (a : α) : toFun (A.conv a) = B.conv (toFun a)
  map_mem_id' {a : α} : a ∈ A.id → toFun a ∈ B.id
  map_cycles' {r s t : α} : (r, s, t) ∈ A.cycles → (toFun r, toFun s, toFun t) ∈ B.cycles

/-- TODO -/
structure AtomStructure.BoundedHom {α β : Type*} (A : AtomStructure α) (B : AtomStructure β)
    extends A.Hom B where
  mem_id_of_map' {a : α} : toFun a ∈ B.id → a ∈ A.id
  exists_cycle' {r s : β} {t : α} : (r, s, toFun t) ∈ B.cycles →
    ∃ r' s', toFun r' = r ∧ toFun s' = s ∧ (r', s', t) ∈ A.cycles

/-- TODO -/
structure AtomStructure.Equiv {α β : Type*} (A : AtomStructure α) (B : AtomStructure β)
    extends α ≃ β where
  map_conv' (a : α) : toFun (A.conv a) = B.conv (toFun a)
  map_mem_id' {a : α} : toFun a ∈ B.id ↔ a ∈ A.id
  map_cycles' {r s t : α} : (toFun r, toFun s, toFun t) ∈ B.cycles ↔ (r, s, t) ∈ A.cycles

attribute [nolint docBlame] AtomStructure.BoundedHom.toHom AtomStructure.Equiv.toEquiv

namespace AtomStructure

variable {α β γ : Type*} {A : AtomStructure α} {B : AtomStructure β} {C : AtomStructure γ}

namespace Hom

instance : FunLike (A.Hom B) α β where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext]
theorem ext {f g : A.Hom B} (h : ∀ a, f a = g a) : f = g := DFunLike.ext _ _ h

@[simp]
theorem map_conv (f : A.Hom B) (a : α) : f (A.conv a) = B.conv (f a) := f.map_conv' a

theorem map_mem_id (f : A.Hom B) {a : α} (h : a ∈ A.id) : f a ∈ B.id := f.map_mem_id' h

theorem map_cycles (f : A.Hom B) {r s t : α} (h : (r, s, t) ∈ A.cycles) :
    (f r, f s, f t) ∈ B.cycles :=
  f.map_cycles' h

/-- TODO -/
protected def id (A : AtomStructure α) : A.Hom A where
  toFun a := a
  map_conv' _ := rfl
  map_mem_id' h := h
  map_cycles' h := h

/-- TODO -/
def comp (g : B.Hom C) (f : A.Hom B) : A.Hom C where
  toFun := g ∘ f
  map_conv' a := (congrArg g (f.map_conv a)).trans (g.map_conv (f a))
  map_mem_id' h := g.map_mem_id (f.map_mem_id h)
  map_cycles' h := g.map_cycles (f.map_cycles h)

@[simp]
theorem id_apply (a : α) : Hom.id A a = a := rfl

@[simp]
theorem comp_apply (g : B.Hom C) (f : A.Hom B) (a : α) : g.comp f a = g (f a) := rfl

end Hom

namespace BoundedHom

instance : FunLike (A.BoundedHom B) α β where
  coe f := f.toFun
  coe_injective f g h := by
    obtain ⟨⟨_, _, _, _⟩, _, _⟩ := f
    obtain ⟨⟨_, _, _, _⟩, _, _⟩ := g
    congr

@[ext]
theorem ext {f g : A.BoundedHom B} (h : ∀ a, f a = g a) : f = g := DFunLike.ext _ _ h

@[simp]
theorem coe_toHom (f : A.BoundedHom B) : ⇑f.toHom = f := rfl

@[simp]
theorem map_conv (f : A.BoundedHom B) (a : α) : f (A.conv a) = B.conv (f a) := f.map_conv' a

theorem map_mem_id (f : A.BoundedHom B) {a : α} (h : a ∈ A.id) : f a ∈ B.id := f.map_mem_id' h

@[simp]
theorem map_mem_id_iff (f : A.BoundedHom B) {a : α} : f a ∈ B.id ↔ a ∈ A.id :=
  ⟨f.mem_id_of_map', f.map_mem_id'⟩

theorem map_cycles (f : A.BoundedHom B) {r s t : α} (h : (r, s, t) ∈ A.cycles) :
    (f r, f s, f t) ∈ B.cycles :=
  f.map_cycles' h

theorem exists_cycle (f : A.BoundedHom B) {r s : β} {t : α} (h : (r, s, f t) ∈ B.cycles) :
    ∃ r' s', f r' = r ∧ f s' = s ∧ (r', s', t) ∈ A.cycles :=
  f.exists_cycle' h

/-- TODO -/
protected def id (A : AtomStructure α) : A.BoundedHom A where
  __ := Hom.id A
  mem_id_of_map' h := h
  exists_cycle' h := ⟨_, _, rfl, rfl, h⟩

/-- TODO -/
def comp (g : B.BoundedHom C) (f : A.BoundedHom B) : A.BoundedHom C where
  __ := g.toHom.comp f.toHom
  mem_id_of_map' h := f.mem_id_of_map' (g.mem_id_of_map' h)
  exists_cycle' h := by
    obtain ⟨r', s', rfl, rfl, h'⟩ := g.exists_cycle h
    obtain ⟨r'', s'', rfl, rfl, h''⟩ := f.exists_cycle h'
    exact ⟨r'', s'', rfl, rfl, h''⟩

@[simp]
theorem id_apply (a : α) : BoundedHom.id A a = a := rfl

@[simp]
theorem comp_apply (g : B.BoundedHom C) (f : A.BoundedHom B) (a : α) : g.comp f a = g (f a) := rfl

end BoundedHom

namespace Equiv

instance : EquivLike (A.Equiv B) α β where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e f h₁ h₂ := by
    obtain ⟨⟨_, _, _, _⟩, _, _, _⟩ := e
    obtain ⟨⟨_, _, _, _⟩, _, _, _⟩ := f
    congr

@[ext]
theorem ext {e f : A.Equiv B} (h : ∀ a, e a = f a) : e = f := DFunLike.ext _ _ h

@[simp]
theorem map_conv (e : A.Equiv B) (a : α) : e (A.conv a) = B.conv (e a) := e.map_conv' a

@[simp]
theorem map_mem_id_iff (e : A.Equiv B) {a : α} : e a ∈ B.id ↔ a ∈ A.id := e.map_mem_id'

@[simp]
theorem map_cycles_iff (e : A.Equiv B) {r s t : α} :
    (e r, e s, e t) ∈ B.cycles ↔ (r, s, t) ∈ A.cycles :=
  e.map_cycles'

/-- TODO -/
protected def refl (A : AtomStructure α) : A.Equiv A where
  toEquiv := _root_.Equiv.refl α
  map_conv' _ := rfl
  map_mem_id' := .rfl
  map_cycles' := .rfl

/-- TODO -/
def symm (e : A.Equiv B) : B.Equiv A where
  toEquiv := e.toEquiv.symm
  map_conv' b := e.toEquiv.symm_apply_eq.mpr
    ((e.map_conv' _).trans (congrArg B.conv (e.toEquiv.apply_symm_apply b))).symm
  map_mem_id' {b} := by simpa using (e.map_mem_id' (a := e.toEquiv.symm b)).symm
  map_cycles' {r s t} := by
    simpa using (e.map_cycles' (r := e.toEquiv.symm r) (s := e.toEquiv.symm s)
      (t := e.toEquiv.symm t)).symm

@[simp]
theorem apply_symm_apply (e : A.Equiv B) (b : β) : e (e.symm b) = b := e.right_inv b

@[simp]
theorem symm_apply_apply (e : A.Equiv B) (a : α) : e.symm (e a) = a := e.left_inv a

/-- TODO -/
def trans (e : A.Equiv B) (f : B.Equiv C) : A.Equiv C where
  toEquiv := e.toEquiv.trans f.toEquiv
  map_conv' a := (congrArg f.toFun (e.map_conv' a)).trans (f.map_conv' _)
  map_mem_id' := f.map_mem_id'.trans e.map_mem_id'
  map_cycles' := f.map_cycles'.trans e.map_cycles'

/-- TODO -/
def toBoundedHom (e : A.Equiv B) : A.BoundedHom B where
  toFun := e.toFun
  map_conv' := e.map_conv'
  map_mem_id' := e.map_mem_id'.mpr
  map_cycles' := e.map_cycles'.mpr
  mem_id_of_map' := e.map_mem_id'.mp
  exists_cycle' {r s t} h := by
    have hr : e.toFun (e.invFun r) = r := e.right_inv r
    have hs : e.toFun (e.invFun s) = s := e.right_inv s
    exact ⟨e.invFun r, e.invFun s, hr, hs, e.map_cycles'.mp (by rw [hr, hs]; exact h)⟩

@[simp]
theorem coe_toBoundedHom (e : A.Equiv B) : ⇑e.toBoundedHom = e := rfl

/-- TODO -/
noncomputable def ofBijective (f : A.BoundedHom B) (hf : Function.Bijective f) : A.Equiv B where
  toEquiv := _root_.Equiv.ofBijective f hf
  map_conv' := f.map_conv
  map_mem_id' := f.map_mem_id_iff
  map_cycles' {r s t} := by
    refine ⟨fun h => ?_, f.map_cycles⟩
    obtain ⟨r', s', hr, hs, h⟩ := f.exists_cycle h
    exact hf.1 hr ▸ hf.1 hs ▸ h

@[simp]
theorem ofBijective_apply (f : A.BoundedHom B) (hf : Function.Bijective f) (a : α) :
    ofBijective f hf a = f a := rfl

end Equiv

theorem _root_.Cslib.RelationAlgebra.LawfulAtomStructure.of_equiv (e : A.Equiv B)
    [LawfulAtomStructure B] : LawfulAtomStructure A where
  assoc h₁ h₂ := by
    obtain ⟨q', hq₁, hq₂⟩ := B.assoc (e.map_cycles_iff.mpr h₁) (e.map_cycles_iff.mpr h₂)
    obtain ⟨q', rfl⟩ := EquivLike.surjective e q'
    exact ⟨q', e.map_cycles_iff.mp hq₁, e.map_cycles_iff.mp hq₂⟩
  id_cycle_right hs h := EquivLike.injective e
    (B.id_cycle_right (e.map_mem_id_iff.mpr hs) (e.map_cycles_iff.mpr h))
  exists_id_cycle_right r := by
    obtain ⟨s, hs, h⟩ := B.exists_id_cycle_right (e r)
    obtain ⟨s, rfl⟩ := EquivLike.surjective e s
    exact ⟨s, e.map_mem_id_iff.mp hs, e.map_cycles_iff.mp h⟩
  cycle_left h := e.map_cycles_iff.mp (by
    rw [e.map_conv]
    exact B.cycle_left (e.map_cycles_iff.mpr h))

/-- TODO -/
def pair (X : Type*) : AtomStructure (X × X) where
  conv := Prod.swap
  id := {(x, y) | x = y}
  cycles := {((x, z), (z', y), (x', y')) | x = x' ∧ z = z' ∧ y = y'}

@[simp]
theorem pair_conv {X : Type*} (p : X × X) : (pair X).conv p = p.swap := rfl

@[simp]
theorem mem_pair_id {X : Type*} {x y : X} : (x, y) ∈ (pair X).id ↔ x = y := .rfl

@[simp]
theorem mem_pair_cycles {X : Type*} {x y z x' y' z' : X} :
    ((x, z), (z', y), (x', y')) ∈ (pair X).cycles ↔ x = x' ∧ z = z' ∧ y = y' := .rfl

instance (X : Type*) : LawfulAtomStructure (pair X) where
  assoc := by simp +contextual [Prod.forall]
  id_cycle_right := by simp +contextual [Prod.forall]
  exists_id_cycle_right := by simp [Prod.forall]
  cycle_left := by simp +contextual [Prod.forall]

/-- TODO -/
def BoundedHom.ofLabel {X : Type*} (l : X → X → α) (conv : ∀ x y, l y x = A.conv (l x y))
    (id : ∀ x y, l x y ∈ A.id ↔ x = y) (cycle : ∀ x y z, (l x z, l z y, l x y) ∈ A.cycles)
    (extend : ∀ x y r s, (r, s, l x y) ∈ A.cycles → ∃ z, l x z = r ∧ l z y = s) :
    (pair X).BoundedHom A where
  toFun p := l p.1 p.2
  map_conv' p := conv p.1 p.2
  map_mem_id' {p} h := (id p.1 p.2).mpr h
  mem_id_of_map' {p} h := (id p.1 p.2).mp h
  map_cycles' := by
    rintro ⟨x, z⟩ ⟨_, y⟩ ⟨_, _⟩ ⟨rfl, rfl, rfl⟩
    exact cycle x y z
  exists_cycle' := by
    rintro r s ⟨x, y⟩ h
    obtain ⟨z, rfl, rfl⟩ := extend x y r s h
    exact ⟨(x, z), (z, y), rfl, rfl, rfl, rfl, rfl⟩

@[simp]
theorem BoundedHom.ofLabel_apply {X : Type*} (l : X → X → α) (conv : ∀ x y, l y x = A.conv (l x y))
    (id : ∀ x y, l x y ∈ A.id ↔ x = y) (cycle : ∀ x y z, (l x z, l z y, l x y) ∈ A.cycles)
    (extend : ∀ x y r s, (r, s, l x y) ∈ A.cycles → ∃ z, l x z = r ∧ l z y = s) (x y : X) :
    BoundedHom.ofLabel l conv id cycle extend (x, y) = l x y := rfl

end AtomStructure

/-- The complex relation algebra of an atom structure. "Complex" here means a subset of atoms. -/
structure ComplexAlgebra {α : Type*} (A : AtomStructure α) where
  /-- The underlying set. -/
  carrier : Set α

namespace ComplexAlgebra

variable {α : Type*} (A : AtomStructure α)

/-- Equivalence with the powerset of the atom type. -/
def equivSet : ComplexAlgebra A ≃ Set α where
  toFun := carrier
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

instance : SetLike (ComplexAlgebra A) α where
  coe := carrier
  coe_injective := (equivSet A).injective

instance : CompleteAtomicBooleanAlgebra (ComplexAlgebra A) :=
  (equivSet A).completeAtomicBooleanAlgebra

instance : IsMemLE (ComplexAlgebra A) α where
  le_iff_mem_imp_mem := .rfl

instance [Finite α] : Finite (ComplexAlgebra A) := Finite.of_equiv (Set α) (equivSet A).symm

/-- Order isomorphism with the powerset of the atom type. -/
def orderIsoSet : ComplexAlgebra A ≃o Set α where
  toEquiv := equivSet A
  map_rel_iff' := Iff.rfl

instance : One (ComplexAlgebra A) where
  one := ⟨A.id⟩

instance : Mul (ComplexAlgebra A) where
  mul x y := ⟨{t | ∃ r ∈ x, ∃ s ∈ y, (r, s, t) ∈ A.cycles}⟩

instance : Star (ComplexAlgebra A) where
  star x := ⟨A.conv '' x.carrier⟩

instance : Singleton α (ComplexAlgebra A) where
  singleton a := ⟨{a}⟩

section

variable {A} {x y : ComplexAlgebra A} {a : α}

@[ext]
theorem ext (h : ∀ a, a ∈ x ↔ a ∈ y) : x = y := SetLike.ext h

@[simp]
theorem mem_mk {s : Set α} : a ∈ (⟨s⟩ : ComplexAlgebra A) ↔ a ∈ s := .rfl

theorem mem_carrier : a ∈ x.carrier ↔ a ∈ x := .rfl

@[simp, grind =]
theorem mem_sup : a ∈ x ⊔ y ↔ a ∈ x ∨ a ∈ y := .rfl

@[simp, grind =]
theorem mem_compl : a ∈ xᶜ ↔ a ∉ x := .rfl

@[simp, grind =]
theorem mem_one : a ∈ (1 : ComplexAlgebra A) ↔ a ∈ A.id := .rfl

@[grind =]
theorem mem_mul : a ∈ x * y ↔ ∃ r ∈ x, ∃ s ∈ y, (r, s, a) ∈ A.cycles := .rfl

@[simp, grind =]
theorem mem_star [LawfulAtomStructure A] : a ∈ star x ↔ A.conv a ∈ x :=
  Set.mem_image_iff_of_inverse A.conv_conv A.conv_conv

protected theorem isRelRefl_iff (x : ComplexAlgebra A) : IsRelRefl x ↔ A.id ⊆ x := by
  simp [isRelRefl_iff, le_iff_mem_imp_mem]

protected theorem isRelSymm_iff [LawfulAtomStructure A] (x : ComplexAlgebra A) :
    IsRelSymm x ↔ ∀ {a : α}, a ∈ x → A.conv a ∈ x := by
  simp_rw [isRelSymm_iff, SetLike.ext_iff, mem_star]
  refine ⟨fun h a ↦ (h a).mpr, fun h a ↦ ⟨?_, h⟩⟩
  simpa using @h (A.conv a)

protected theorem isRelTrans_iff (x : ComplexAlgebra A) :
    IsRelTrans x ↔ ∀ {a b c : α}, a ∈ x → b ∈ x → (a, b, c) ∈ A.cycles → c ∈ x := by
  simp [isRelTrans_iff, le_iff_mem_imp_mem, mem_mul]
  grind

@[simp, norm_cast]
theorem coe_singleton : (({a} : ComplexAlgebra A) : Set α) = {a} := rfl

@[simp, grind =]
theorem mem_singleton {b : α} : b ∈ ({a} : ComplexAlgebra A) ↔ b = a := .rfl

variable (A) in
theorem singleton_injective : Function.Injective (singleton : α → ComplexAlgebra A) :=
  fun _ _ h => Set.singleton_injective congr(carrier $h)

@[simp]
theorem singleton_inj {b : α} : ({a} : ComplexAlgebra A) = {b} ↔ a = b :=
  (singleton_injective A).eq_iff

@[simp]
theorem singleton_le_iff : {a} ≤ x ↔ a ∈ x := Set.singleton_subset_iff

@[simp]
theorem star_singleton : star ({a} : ComplexAlgebra A) = {A.conv a} :=
  congr(mk $(Set.image_singleton ..))

theorem isAtom_iff : IsAtom x ↔ ∃ a, x = {a} :=
  ((orderIsoSet A).isAtom_iff x).symm.trans <|
    Set.isAtom_iff.trans <| exists_congr fun _ => (equivSet A).eq_symm_apply.symm

@[simp]
theorem isAtom_singleton : IsAtom ({a} : ComplexAlgebra A) := isAtom_iff.mpr ⟨a, rfl⟩

theorem ncard_preimage_singleton {S : Set (ComplexAlgebra A)} (hS : ∀ x ∈ S, IsAtom x) :
    (singleton ⁻¹' S).ncard = S.ncard :=
  Set.ncard_preimage_of_injective_subset_range (singleton_injective A)
    fun x hx => (isAtom_iff.mp (hS x hx)).imp fun _ => Eq.symm

instance [DecidableEq α] {b : α} : Decidable (b ∈ ({a} : ComplexAlgebra A)) :=
  inferInstanceAs (Decidable (b = a))

instance : Decidable (a ∈ (⊥ : ComplexAlgebra A)) := isFalse id

instance : Decidable (a ∈ (⊤ : ComplexAlgebra A)) := isTrue trivial

instance [Decidable (a ∈ x)] [Decidable (a ∈ y)] : Decidable (a ∈ x ⊔ y) :=
  inferInstanceAs (Decidable (a ∈ x ∨ a ∈ y))

instance [Decidable (a ∈ x)] [Decidable (a ∈ y)] : Decidable (a ∈ x ⊓ y) :=
  inferInstanceAs (Decidable (a ∈ x ∧ a ∈ y))

instance [Decidable (a ∈ x)] : Decidable (a ∈ xᶜ) :=
  inferInstanceAs (Decidable (a ∉ x))

instance [Decidable (a ∈ A.id)] : Decidable (a ∈ (1 : ComplexAlgebra A)) :=
  inferInstanceAs (Decidable (a ∈ A.id))

instance [Fintype α] [DecidablePred (· ∈ x)] [DecidablePred (· ∈ y)]
    [DecidablePred (· ∈ A.cycles)] : Decidable (a ∈ x * y) :=
  decidable_of_iff _ mem_mul.symm

instance [LawfulAtomStructure A] [DecidablePred (· ∈ x)] : Decidable (a ∈ star x) :=
  decidable_of_iff _ mem_star.symm

instance [Fintype α] [DecidablePred (· ∈ x)] [DecidablePred (· ∈ y)] : Decidable (x ≤ y) :=
  inferInstanceAs (Decidable (∀ a, a ∈ x → a ∈ y))

instance [Fintype α] [DecidablePred (· ∈ x)] [DecidablePred (· ∈ y)] : Decidable (x = y) :=
  decidable_of_iff (∀ a, a ∈ x ↔ a ∈ y) SetLike.ext_iff.symm

instance [Fintype α] [DecidablePred (· ∈ x)] [DecidablePred (· ∈ y)] : Decidable (Disjoint x y) :=
  decidable_of_iff (∀ a, a ∈ x → a ∉ y) <|
    Set.disjoint_left.symm.trans (disjoint_map_orderIso_iff (f := orderIsoSet A))

end

variable [LawfulAtomStructure A]

set_option linter.tacticAnalysis.mergeWithGrind false in
instance : RelationAlgebra (ComplexAlgebra A) where
  mul_assoc a b c := by ext p; grind [A.assoc, A.assoc_symm]
  one_mul x := by ext t; grind [A.id_cycle_left, A.exists_id_cycle_left t]
  mul_one x := by ext t; grind [A.id_cycle_right, A.exists_id_cycle_right t]
  star_involutive x := by ext; simp
  star_mul x y := by ext; grind [=> A.conv_cycles]
  sup_mul a b c := by ext; grind
  star_sup a b := by ext; simp
  tarski x y := by grind [le_iff_mem_imp_mem, => A.cycle_left]

instance : CompleteAtomicRelationAlgebra (ComplexAlgebra A) where

/-- A complex algebra is integral exactly when its identity set is a singleton. -/
theorem isIntegral_iff : IsIntegral (ComplexAlgebra A) ↔ ∃ a, A.id = {a} := by
  rw [isIntegral_iff_isAtom_one, ← (orderIsoSet A).isAtom_iff]
  exact Set.isAtom_iff

variable {A} {a : α}

@[simp]
theorem singleton_mem_symmetricDiversityAtoms_iff :
    {a} ∈ symmetricDiversityAtoms (ComplexAlgebra A) ↔ a ∉ A.id ∧ A.conv a = a := by
  simp [symmetricDiversityAtoms]

@[simp]
theorem singleton_mem_nonsymmetricDiversityAtoms_iff :
    {a} ∈ nonsymmetricDiversityAtoms (ComplexAlgebra A) ↔ A.conv a ≠ a := by
  simp [nonsymmetricDiversityAtoms]

/-- TODO -/
def comap {β : Type*} {B : AtomStructure β} [LawfulAtomStructure B] (f : A.BoundedHom B) :
    RelationAlgebraHom (ComplexAlgebra B) (ComplexAlgebra A) where
  toFun s := ⟨f ⁻¹' s⟩
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl
  map_one' := by
    ext a
    exact f.map_mem_id_iff
  map_mul' s t := by
    ext a
    simp only [mem_mk, Set.mem_preimage, SetLike.mem_coe, mem_mul]
    grind [f.map_cycles, f.exists_cycle]
  map_star' s := by
    ext a
    simp

@[simp]
theorem mem_comap {β : Type*} {B : AtomStructure β} [LawfulAtomStructure B] {f : A.BoundedHom B}
    {s : ComplexAlgebra B} : a ∈ comap f s ↔ f a ∈ s := .rfl

theorem comap_injective {β : Type*} {B : AtomStructure β} [LawfulAtomStructure B]
    (f : A.BoundedHom B) (hf : Function.Surjective f) : Function.Injective (comap f) := by
  intro s t h
  ext b
  obtain ⟨a, rfl⟩ := hf b
  exact SetLike.ext_iff.mp h a

@[simp]
theorem comap_id : comap (AtomStructure.BoundedHom.id A) = RelationAlgebraHom.id _ := rfl

theorem comap_comp {β γ : Type*} {B : AtomStructure β} {C : AtomStructure γ}
    [LawfulAtomStructure B] [LawfulAtomStructure C] (g : B.BoundedHom C) (f : A.BoundedHom B) :
    comap (g.comp f) = (comap f).comp (comap g) := rfl

/-- TODO -/
def comapEquiv {β : Type*} {B : AtomStructure β} [LawfulAtomStructure B] (e : A.Equiv B) :
    RelationAlgebraEquiv (ComplexAlgebra B) (ComplexAlgebra A) :=
  .ofHomInv (comap e.toBoundedHom) (comap e.symm.toBoundedHom)
    (fun s => by ext a; exact iff_of_eq (congrArg (· ∈ s) (e.toEquiv.symm_apply_apply a)))
    (fun s => by ext b; exact iff_of_eq (congrArg (· ∈ s) (e.toEquiv.apply_symm_apply b)))

@[simp]
theorem mem_comapEquiv {β : Type*} {B : AtomStructure β} [LawfulAtomStructure B] {e : A.Equiv B}
    {s : ComplexAlgebra B} : a ∈ comapEquiv e s ↔ e a ∈ s := .rfl

/-- TODO -/
def pairEquiv (X : Type*) :
    RelationAlgebraEquiv (ComplexAlgebra (AtomStructure.pair X)) (SetRel X X) where
  toEquiv := equivSet _
  map_rel_iff' := .rfl
  map_mul' s t := by
    ext ⟨x, y⟩
    change (x, y) ∈ s * t ↔ ∃ z, (x, z) ∈ s ∧ (z, y) ∈ t
    simp only [mem_mul, AtomStructure.mem_pair_cycles, Prod.exists]
    grind
  map_star' s := by
    ext ⟨x, y⟩
    change (x, y) ∈ star s ↔ (y, x) ∈ s
    simp

/-- TODO -/
def ofPair {X : Type*} (f : (AtomStructure.pair X).BoundedHom A) :
    RelationAlgebraHom (ComplexAlgebra A) (SetRel X X) :=
  (pairEquiv X).toHom.comp (comap f)

@[simp]
theorem mem_ofPair {X : Type*} {f : (AtomStructure.pair X).BoundedHom A} {s : ComplexAlgebra A}
    {x y : X} : (x, y) ∈ ofPair f s ↔ f (x, y) ∈ s := .rfl

end ComplexAlgebra

/-- The atom structure formed by the atoms of an atomic relation algebra. -/
def atomStructure (α : Type*) [RelationAlgebra α] : AtomStructure {a : α // IsAtom a} where
  conv a := ⟨star a.val, isAtom_star_iff.mpr a.property⟩
  id := {a | a.val ≤ 1}
  cycles := {(r, s, t) | (t : α) ≤ r * s}

instance {α : Type*} [RelationAlgebra α] [IsAtomic α] : LawfulAtomStructure (atomStructure α) where
  assoc {r q p s t} h₁ h₂ := by
    have hp : (p : α) ≤ r * s * t := by
      rw [mul_assoc]
      exact h₁.trans (mul_le_mul_right h₂ _)
    obtain ⟨q', hq', hq'rs, hpq'⟩ := exists_atom_le_mul_left p.property hp
    exact ⟨⟨q', hq'⟩, hpq', hq'rs⟩
  id_cycle_right {s r p} hs h := by
    ext
    apply (r.property.le_iff_eq p.property.ne_bot).mp
    simpa using h.trans (mul_le_mul_right hs _)
  exists_id_cycle_right r := by
    obtain ⟨s, hs, hs1, hrs⟩ := exists_atom_le_mul_right r.property (le_of_eq (mul_one r.val).symm)
    exact ⟨⟨s, hs⟩, hs1, hrs⟩
  cycle_left {r s t} h := atom_cycle_left s.property t.property.ne_bot h

/-- The isomorphism from a complete atomic relation algebra to the complex algebra of its
atom structure. -/
noncomputable def complexAlgebraEquiv {α : Type*} [CompleteAtomicRelationAlgebra α] :
    RelationAlgebraEquiv α (ComplexAlgebra (atomStructure α)) where
  toOrderIso := CompleteAtomicBooleanAlgebra.toSetOfIsAtom.trans
    (ComplexAlgebra.orderIsoSet (atomStructure α)).symm
  map_mul' x y := by
    ext p
    rw [ComplexAlgebra.mem_mul]
    constructor
    · intro hp
      obtain ⟨r, hr, hrx, hpr⟩ := exists_atom_le_mul_left p.property hp
      obtain ⟨s, hs, hsy, hps⟩ := exists_atom_le_mul_right p.property hpr
      exact ⟨⟨r, hr⟩, hrx, ⟨s, hs⟩, hsy, hps⟩
    · rintro ⟨r, hr, s, hs, h⟩
      exact h.trans (mul_le_mul' hr hs)
  map_star' x := by
    ext p
    rw [ComplexAlgebra.mem_star]
    exact le_star_iff

theorem complexAlgebraEquiv_apply {α : Type*} [CompleteAtomicRelationAlgebra α] (x : α) :
    complexAlgebraEquiv x = ⟨{a | a.val ≤ x}⟩ := rfl

end Cslib.RelationAlgebra
