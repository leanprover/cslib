/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Cslib.Foundations.RelationAlgebra.AtomStructure
public import Cslib.Foundations.RelationAlgebra.Representation
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.ModelTheory.Complexity
public import Mathlib.ModelTheory.Ultraproducts

import Mathlib.Data.Fin.Tuple.Reflection

/-!

# The first-order theory of relation algebras

This module defines the first-order language and theory of relation algebras. Following
Tarski and Givant, we take five function symbols as primitive.

* `FunctionSymbol.sup` denotes join (`⊔`).
* `FunctionSymbol.compl` denotes complement (`ᶜ`).
* `FunctionSymbol.mul` denotes composition (`*`).
* `FunctionSymbol.star` denotes converse (`star`).
* `FunctionSymbol.one` denotes the identity for composition (`1`).

Meet (`⊓`) and the Boolean bottom and top (`⊥` and `⊤`) are derived from these primitives.

We express the theory of relation algebras (`Cslib.RelationAlgebra.theory`) using exactly
Tarski's axioms and prove that its models agree with `RelationAlgebra`.

`Cslib.RelationAlgebra.representableTheory` is also defined, comprising all first-order sentences
true in every representable relation algebra.

## References

* [S. Givant, *Introduction to Relation Algebras*][Givant2017a], Sections 2.1 and 2.4
* [S. Givant, *Advanced Topics in Relation Algebras*][Givant2017b], Section 18.1

-/

@[expose] public section

universe u

namespace Cslib.RelationAlgebra

/-- The function symbols of relation algebras. -/
inductive FunctionSymbol : ℕ → Type
  | sup : FunctionSymbol 2
  | compl : FunctionSymbol 1
  | mul : FunctionSymbol 2
  | star : FunctionSymbol 1
  | one : FunctionSymbol 0
  deriving DecidableEq

/-- The first-order language of relation algebras. -/
def language : FirstOrder.Language where
  Functions := FunctionSymbol
  Relations := fun _ => Empty
  deriving FirstOrder.Language.IsAlgebraic

instance instStructureLanguage (α : Type*) [RelationAlgebra α] : language.Structure α where
  funMap
  | .sup, v => v 0 ⊔ v 1
  | .compl, v => (v 0)ᶜ
  | .mul, v => v 0 * v 1
  | .star, v => star (v 0)
  | .one, _ => 1

open FirstOrder FirstOrder.Language Structure

section Terms

variable {α : Type*}

instance : Max (language.Term α) := ⟨Functions.apply₂ .sup⟩
instance : Compl (language.Term α) := ⟨Functions.apply₁ .compl⟩
instance : Min (language.Term α) := ⟨fun x y => (xᶜ ⊔ yᶜ)ᶜ⟩
instance : Mul (language.Term α) := ⟨Functions.apply₂ .mul⟩
instance : One (language.Term α) := ⟨Constants.term .one⟩
instance : Star (language.Term α) := ⟨Functions.apply₁ .star⟩

variable {M : Type*} [language.Structure M] {v : α → M} {x y : language.Term α}

@[simp]
theorem realize_sup : (x ⊔ y).realize v = funMap (L := language) .sup ![x.realize v, y.realize v] :=
  Term.realize_functions_apply₂

@[simp]
theorem realize_compl : xᶜ.realize v = funMap (L := language) .compl ![x.realize v] :=
  Term.realize_functions_apply₁

@[simp]
theorem realize_inf {A : Type*} [RelationAlgebra A] {v : α → A} :
    (x ⊓ y).realize v = x.realize v ⊓ y.realize v := by
  change (xᶜ ⊔ yᶜ)ᶜ.realize v = _
  simp [funMap]

@[simp]
theorem realize_mul : (x * y).realize v = funMap (L := language) .mul ![x.realize v, y.realize v] :=
  Term.realize_functions_apply₂

@[simp]
theorem realize_one : (1 : language.Term α).realize v = funMap (L := language) .one ![] :=
  Term.realize_constants

@[simp]
theorem realize_star : (star x).realize v = funMap (L := language) .star ![x.realize v] :=
  Term.realize_functions_apply₁

end Terms

/-- An indexing type for Tarski's ten relation algebra axioms. The theory of relation algebras
is defined as the range of `Axiom.toSentence`. -/
inductive Axiom where
  /-- Tarski's R1 axiom. -/
  | supComm
  /-- Tarski's R2 axiom. -/
  | supAssoc
  /-- Tarski's R3 axiom. -/
  | huntington
  /-- Tarski's R4 axiom. -/
  | mulAssoc
  /-- Tarski's R5 axiom. -/
  | mulOne
  /-- Tarski's R6 axiom. -/
  | starInvolutive
  /-- Tarski's R7 axiom. -/
  | starMul
  /-- Tarski's R8 axiom. -/
  | supMul
  /-- Tarski's R9 axiom. -/
  | starSup
  /-- Tarski's R10 axiom. Note how this uses the equality formulation. -/
  | tarski
  deriving DecidableEq, Fintype

/-- The first-order sentence corresponding to each relation algebra axiom. -/
@[simp]
def Axiom.toSentence : Axiom → language.Sentence
  | .supComm => ∀' ∀' ((&0 ⊔ &1) =' (&1 ⊔ &0))
  | .supAssoc => ∀' ∀' ∀' (((&0 ⊔ &1) ⊔ &2) =' (&0 ⊔ (&1 ⊔ &2)))
  | .huntington => ∀' ∀' ((((&0)ᶜ ⊔ &1)ᶜ ⊔ ((&0)ᶜ ⊔ (&1)ᶜ)ᶜ) =' &0)
  | .mulAssoc => ∀' ∀' ∀' (((&0 * &1) * &2) =' (&0 * (&1 * &2)))
  | .mulOne => ∀' ((&0 * 1) =' &0)
  | .starInvolutive => ∀' (star (star &0) =' &0)
  | .starMul => ∀' ∀' (star (&0 * &1) =' (star &1 * star &0))
  | .supMul => ∀' ∀' ∀' (((&0 ⊔ &1) * &2) =' (&0 * &2 ⊔ &1 * &2))
  | .starSup => ∀' ∀' (star (&0 ⊔ &1) =' (star &0 ⊔ star &1))
  | .tarski => ∀' ∀' ((star &0 * (&0 * &1)ᶜ ⊔ (&1)ᶜ) =' (&1)ᶜ)

/-- The proposition on `M` corresponding to each relation algebra axiom. -/
@[simp]
def Axiom.toProp (M : Type*) [Max M] [Compl M] [Mul M] [One M] [Star M] : Axiom → Prop
  | .supComm => ∀ x y : M, x ⊔ y = y ⊔ x
  | .supAssoc => ∀ x y z : M, (x ⊔ y) ⊔ z = x ⊔ (y ⊔ z)
  | .huntington => ∀ x y : M, (xᶜ ⊔ y)ᶜ ⊔ (xᶜ ⊔ yᶜ)ᶜ = x
  | .mulAssoc => ∀ x y z : M, (x * y) * z = x * (y * z)
  | .mulOne => ∀ x : M, x * 1 = x
  | .starInvolutive => ∀ x : M, star (star x) = x
  | .starMul => ∀ x y : M, star (x * y) = star y * star x
  | .supMul => ∀ x y z : M, (x ⊔ y) * z = x * z ⊔ y * z
  | .starSup => ∀ x y : M, star (x ⊔ y) = star x ⊔ star y
  | .tarski => ∀ x y : M, star x * (x * y)ᶜ ⊔ yᶜ = yᶜ

/-- The first-order theory of relation algebras, following Tarski's axioms. -/
def theory : language.Theory := Set.range Axiom.toSentence

theorem theory_finite : theory.Finite := Set.finite_range _

open BoundedFormula in
instance : theory.IsUniversal where
  isUniversal_of_mem := by
    rintro _ ⟨a, rfl⟩
    cases a <;> apply_rules [IsUniversal.all, (IsAtomic.equal _ _).isUniversal]

instance (M : Type*) [RelationAlgebra M] : M ⊨ theory where
  realize_of_mem
    | _, ⟨.supComm, rfl⟩ => sup_comm
    | _, ⟨.supAssoc, rfl⟩ => sup_assoc
    | _, ⟨.huntington, rfl⟩ => BooleanAlgebra.huntington
    | _, ⟨.mulAssoc, rfl⟩ => mul_assoc
    | _, ⟨.mulOne, rfl⟩ => mul_one
    | _, ⟨.starInvolutive, rfl⟩ => star_star
    | _, ⟨.starMul, rfl⟩ => star_mul
    | _, ⟨.supMul, rfl⟩ => sup_mul
    | _, ⟨.starSup, rfl⟩ => star_sup
    | _, ⟨.tarski, rfl⟩ => fun x y => sup_of_le_right (tarski x y)

section

variable (M : Type*) [s : language.Structure M]

/-- The `Max` instance on `M` induced by the interpretation of `FunctionSymbol.sup`. -/
abbrev maxOfStructure : Max M where
  max x y := s.funMap .sup ![x, y]

/-- The `Compl` instance on `M` induced by the interpretation of `FunctionSymbol.compl`. -/
abbrev complOfStructure : Compl M where
  compl x := s.funMap .compl ![x]

/-- The `Mul` instance on `M` induced by the interpretation of `FunctionSymbol.mul`. -/
abbrev mulOfStructure : Mul M where
  mul x y := s.funMap .mul ![x, y]

/-- The `One` instance on `M` induced by the interpretation of `FunctionSymbol.one`. -/
abbrev oneOfStructure : One M where
  one := s.funMap .one ![]

/-- The `Star` instance on `M` induced by the interpretation of `FunctionSymbol.star`. -/
abbrev starOfStructure : Star M where
  star x := s.funMap .star ![x]

attribute [local instance] maxOfStructure complOfStructure mulOfStructure oneOfStructure
  starOfStructure

theorem Axiom.realize_toSentence_iff_toProp (a : Axiom) :
    M ⊨ a.toSentence ↔ a.toProp M := by
  cases a <;> simp [Sentence.Realize, Formula.Realize] <;> rfl

variable {M} in
theorem Axiom.toProp_of_model [M ⊨ theory] (a : Axiom) : a.toProp M :=
  (a.realize_toSentence_iff_toProp M).mp (theory.realize_sentence_of_mem (Set.mem_range_self a))

/-- Every model of `Cslib.RelationAlgebra.theory` carries a relation algebra structure. -/
@[instance_reducible]
def ofModel [M ⊨ theory] : RelationAlgebra M :=
  ofTarski
    Axiom.supComm.toProp_of_model
    Axiom.supAssoc.toProp_of_model
    Axiom.huntington.toProp_of_model
    Axiom.mulAssoc.toProp_of_model
    Axiom.mulOne.toProp_of_model
    Axiom.starInvolutive.toProp_of_model
    Axiom.starMul.toProp_of_model
    Axiom.supMul.toProp_of_model
    Axiom.starSup.toProp_of_model
    Axiom.tarski.toProp_of_model

end

/-- The first-order structure induced by `ofModel M` is the original structure on `M`. -/
theorem instStructureLanguage_ofModel (M : Type*) [s : language.Structure M] [M ⊨ theory] :
    @instStructureLanguage M (ofModel M) = s := by
  ext n f v <;> cases f <;> exact congr(s.funMap _ $(FinVec.etaExpand_eq v))

/-- `M` is a model of `Cslib.RelationAlgebra.theory` if and only if its first-order structure
is induced by a relation algebra structure on `M`. -/
theorem model_theory_iff {M : Type*} [s : language.Structure M] :
    M ⊨ theory ↔ ∃ r : RelationAlgebra M, @instStructureLanguage M r = s :=
  ⟨fun _ => ⟨ofModel M, instStructureLanguage_ofModel M⟩,
    fun ⟨_, h⟩ => h ▸ inferInstance⟩

instance {A B : Type*} [RelationAlgebra A] [RelationAlgebra B] :
    StrongHomClass language (RelationAlgebraHom A B) A B where
  map_fun _ _ a _ := by cases a <;> simp [funMap, map_compl', map_star]
  map_rel _ _ r := nomatch r

instance {A B : Type*} [RelationAlgebra A] [RelationAlgebra B] :
    StrongHomClass language (RelationAlgebraEquiv A B) A B where
  map_fun e := StrongHomClass.map_fun e.toHom
  map_rel _ _ r := nomatch r

/-- The relation algebra morphism corresponding to a first-order morphism. -/
@[simps!]
def _root_.Cslib.RelationAlgebraHom.ofFirstOrderHom {A B : Type*}
    [RelationAlgebra A] [RelationAlgebra B] (f : A →[language] B) : RelationAlgebraHom A B :=
  .ofTarski f
    (fun x y => f.map_fun .sup ![x, y])
    (fun x => f.map_fun .compl ![x])
    (fun x y => f.map_fun .mul ![x, y])
    (f.map_fun .one ![])
    (fun x => f.map_fun .star ![x])

/-- The first-order sentences of representable relation algebras. -/
def representableTheory : language.Theory :=
  {φ | ∀ (α : Type u) [RelationAlgebra α], Representable α → α ⊨ φ}

theorem subset_representableTheory_iff {T : language.Theory} :
    T ⊆ representableTheory.{u} ↔
      ∀ (α : Type u) [RelationAlgebra α], Representable α → α ⊨ T :=
  ⟨fun h α _ hr => (Theory.model_iff T).mpr fun _ hφ => h hφ α hr,
    fun h _ hφ α _ hr => (Theory.model_iff T).mp (h α hr) _ hφ⟩

theorem theory_subset_representableTheory : theory ⊆ representableTheory.{u} :=
  subset_representableTheory_iff.mpr fun _ _ _ => inferInstance

theorem Representable.model_representableTheory {α : Type u} [RelationAlgebra α]
    (h : Representable α) : α ⊨ representableTheory.{u} :=
  subset_representableTheory_iff.mp (Set.Subset.refl _) α h

theorem representableTheory.model_of_embedding {M B : Type u} [language.Structure M]
    [RelationAlgebra B] (f : M ↪[language] B) (h : Representable B) :
    M ⊨ representableTheory.{u} := by
  obtain ⟨r, rfl⟩ := model_theory_iff.mp (Theory.IsUniversal.models_of_embedding f)
  exact (h.of_injective (.ofFirstOrderHom f.toHom) f.injective).model_representableTheory

section Ultraproduct

open Filter

private theorem eventually_out {I : Type*} (u : Ultrafilter I) {B : I → Type*} (x : ∀ i, B i) :
    ∀ᶠ i in u, Quotient.out (↑x : (u : Filter I).Product B) i = x i :=
  Quotient.mk_out (s := (u : Filter I).productSetoid B) x

private theorem eventually_exists {I : Type*} (u : Ultrafilter I) {α : I → Type*}
    [∀ i, Nonempty (α i)] {p : ∀ i, α i → Prop} (h : ∀ᶠ i in u, ∃ a, p i a) :
    ∃ a : ∀ i, α i, ∀ᶠ i in u, p i (a i) :=
  ⟨fun i => Classical.epsilon (p i), h.mono fun _ hi => Classical.epsilon_spec hi⟩

namespace AtomStructure

variable {I : Type*} {α β : I → Type*} (u : Ultrafilter I)
  (A : ∀ i, AtomStructure (α i)) (B : ∀ i, AtomStructure (β i))

/-- TODO -/
def ultraproduct : AtomStructure ((u : Filter I).Product α) where
  conv := Quotient.map (fun x i => (A i).conv (x i)) fun _ _ h =>
    h.mono fun i e => congrArg (A i).conv e
  id := {x | ∀ᶠ i in u, Quotient.out x i ∈ (A i).id}
  cycles := {(x, y, z) | ∀ᶠ i in u,
    (Quotient.out x i, Quotient.out y i, Quotient.out z i) ∈ (A i).cycles}

@[simp]
theorem ultraproduct_conv_mk (x : ∀ i, α i) :
    (ultraproduct u A).conv (↑x) = ↑(fun i => (A i).conv (x i)) := rfl

@[simp]
theorem mk_mem_ultraproduct_id {x : ∀ i, α i} :
    (↑x : (u : Filter I).Product α) ∈ (ultraproduct u A).id ↔ ∀ᶠ i in u, x i ∈ (A i).id :=
  eventually_congr ((eventually_out u x).mono fun i e => by rw [e])

@[simp]
theorem mk_mem_ultraproduct_cycles {x y z : ∀ i, α i} :
    ((↑x, ↑y, ↑z) : _ × _ × (u : Filter I).Product α) ∈ (ultraproduct u A).cycles ↔
      ∀ᶠ i in u, (x i, y i, z i) ∈ (A i).cycles :=
  eventually_congr (((eventually_out u x).and ((eventually_out u y).and
    (eventually_out u z))).mono fun i ⟨e₁, e₂, e₃⟩ => by rw [e₁, e₂, e₃])

instance [∀ i, LawfulAtomStructure (A i)] : LawfulAtomStructure (ultraproduct u A) where
  assoc := by
    rintro ⟨r⟩ ⟨q⟩ ⟨p⟩ ⟨s⟩ ⟨t⟩ h₁ h₂
    have (i : I) : Nonempty (α i) := ⟨r i⟩
    obtain ⟨q', hq'⟩ := eventually_exists u
      ((((mk_mem_ultraproduct_cycles u A).mp h₁).and
        ((mk_mem_ultraproduct_cycles u A).mp h₂)).mono fun i h => (A i).assoc h.1 h.2)
    exact ⟨↑q', (mk_mem_ultraproduct_cycles u A).mpr (hq'.mono fun _ h => h.1),
      (mk_mem_ultraproduct_cycles u A).mpr (hq'.mono fun _ h => h.2)⟩
  id_cycle_right := by
    rintro ⟨s⟩ ⟨r⟩ ⟨p⟩ hs h
    exact Quotient.sound ((((mk_mem_ultraproduct_id u A).mp hs).and
      ((mk_mem_ultraproduct_cycles u A).mp h)).mono fun i h => (A i).id_cycle_right h.1 h.2)
  exists_id_cycle_right := by
    rintro ⟨r⟩
    have (i : I) : Nonempty (α i) := ⟨r i⟩
    obtain ⟨s, hs⟩ := eventually_exists u (.of_forall fun i => (A i).exists_id_cycle_right (r i))
    exact ⟨↑s, (mk_mem_ultraproduct_id u A).mpr (hs.mono fun _ h => h.1),
      (mk_mem_ultraproduct_cycles u A).mpr (hs.mono fun _ h => h.2)⟩
  cycle_left := by
    rintro ⟨r⟩ ⟨s⟩ ⟨t⟩ h
    exact (mk_mem_ultraproduct_cycles u A).mpr
      (((mk_mem_ultraproduct_cycles u A).mp h).mono fun i h => (A i).cycle_left h)

variable {A B}

/-- TODO -/
def Hom.ultraproduct (f : ∀ i, (A i).Hom (B i)) :
    (ultraproduct u A).Hom (ultraproduct u B) where
  toFun := Quotient.map (fun x i => f i (x i)) fun _ _ h => h.mono fun i e => congrArg (f i) e
  map_conv' := by
    rintro ⟨x⟩
    exact congrArg (fun y : ∀ i, β i => (↑y : (u : Filter I).Product β))
      (funext fun i => (f i).map_conv (x i))
  map_mem_id' := by
    rintro ⟨x⟩ h
    exact (mk_mem_ultraproduct_id u B).mpr
      (((mk_mem_ultraproduct_id u A).mp h).mono fun i h => (f i).map_mem_id h)
  map_cycles' := by
    rintro ⟨r⟩ ⟨s⟩ ⟨t⟩ h
    exact (mk_mem_ultraproduct_cycles u B).mpr
      (((mk_mem_ultraproduct_cycles u A).mp h).mono fun i h => (f i).map_cycles h)

/-- TODO -/
def BoundedHom.ultraproduct (f : ∀ i, (A i).BoundedHom (B i)) :
    (ultraproduct u A).BoundedHom (ultraproduct u B) where
  __ := Hom.ultraproduct u fun i => (f i).toHom
  mem_id_of_map' := by
    rintro ⟨x⟩ h
    exact (mk_mem_ultraproduct_id u A).mpr
      (((mk_mem_ultraproduct_id u B).mp h).mono fun i h => (f i).map_mem_id_iff.mp h)
  exists_cycle' := by
    rintro ⟨r⟩ ⟨s⟩ ⟨t⟩ h
    have (i : I) : Nonempty (α i × α i) := ⟨(t i, t i)⟩
    obtain ⟨w, hw⟩ := eventually_exists (α := fun i => α i × α i) u
      (p := fun i w => f i w.1 = r i ∧ f i w.2 = s i ∧ (w.1, w.2, t i) ∈ (A i).cycles)
      (((mk_mem_ultraproduct_cycles u B).mp h).mono fun i h => by
        obtain ⟨a, b, h⟩ := (f i).exists_cycle h
        exact ⟨(a, b), h⟩)
    exact ⟨↑(fun i => (w i).1), ↑(fun i => (w i).2), Quotient.sound (hw.mono fun _ h => h.1),
      Quotient.sound (hw.mono fun _ h => h.2.1),
      (mk_mem_ultraproduct_cycles u A).mpr (hw.mono fun _ h => h.2.2)⟩

end AtomStructure

namespace ComplexAlgebra

open AtomStructure

variable {I : Type*} {α : I → Type*} (u : Ultrafilter I) (A : ∀ i, AtomStructure (α i))

private theorem exists_out [∀ i, Nonempty (α i)] {p : ∀ i, α i → Prop} :
    (∀ᶠ i in u, ∃ a, p i a) ↔
      ∃ a : (u : Filter I).Product α, ∀ᶠ i in u, p i (Quotient.out a i) := by
  refine ⟨fun h => ?_, fun ⟨a, ha⟩ => ha.mono fun i hi => ⟨_, hi⟩⟩
  obtain ⟨f, hf⟩ := eventually_exists u h
  refine ⟨↑f, ?_⟩
  filter_upwards [hf, eventually_out u f] with i hi he
  rwa [he]

private theorem forall_out [∀ i, Nonempty (α i)] {p : ∀ i, α i → Prop} :
    (∀ᶠ i in u, ∀ a, p i a) ↔
      ∀ a : (u : Filter I).Product α, ∀ᶠ i in u, p i (Quotient.out a i) := by
  simp only [← not_exists_not, Ultrafilter.eventually_not, exists_out u]

/-- TODO -/
abbrev Ultraproduct := (u : Filter I).Product fun i => ComplexAlgebra (A i)

/-- TODO -/
noncomputable def ultraproductImage (x : Ultraproduct u A) :
    ComplexAlgebra (ultraproduct u A) :=
  ⟨{a | ∀ᶠ i in u, Quotient.out a i ∈ Quotient.out x i}⟩

private theorem mem_ultraproductImage (x : ∀ i, ComplexAlgebra (A i))
    (a : (u : Filter I).Product α) :
    a ∈ ultraproductImage u A (↑x) ↔ ∀ᶠ i in u, Quotient.out a i ∈ x i :=
  eventually_congr ((eventually_out u x).mono fun i e => by rw [e])

theorem ultraproductImage_singleton (a : (u : Filter I).Product α) :
    ultraproductImage u A (↑(fun i => ({Quotient.out a i} : ComplexAlgebra (A i)))) = {a} := by
  ext b
  rw [mem_ultraproductImage]
  exact Quotient.out_equiv_out (x := b)

theorem ultraproductImage_injective [∀ i, Nonempty (α i)] :
    Function.Injective (ultraproductImage u A) := by
  intro x y h
  apply Quotient.out_equiv_out.mp
  change ∀ᶠ i in u, Quotient.out x i = Quotient.out y i
  simp only [SetLike.ext_iff, forall_out u, iff_iff_implies_and_implies, eventually_and,
    Ultrafilter.eventually_imp]
  exact fun a => iff_iff_implies_and_implies.mp (SetLike.ext_iff.mp h a)

private theorem ultraproductImage_mul [∀ i, Nonempty (α i)] (x y : ∀ i, ComplexAlgebra (A i)) :
    ultraproductImage u A (↑(fun i => x i * y i)) =
      ultraproductImage u A (↑x) * ultraproductImage u A (↑y) := by
  ext d
  simp only [mem_ultraproductImage, mem_mul]
  simp only [exists_out u, eventually_and]
  rfl

/-- TODO -/
noncomputable def ultraproductEmbedding [∀ i, Nonempty (α i)] [∀ i, LawfulAtomStructure (A i)] :
    Ultraproduct u A ↪[language] ComplexAlgebra (ultraproduct u A) where
  toFun := ultraproductImage u A
  inj' := ultraproductImage_injective u A
  map_fun' f v := by
    refine Quotient.induction_on_fintype_pi v fun w =>
      (congrArg (ultraproductImage u A) (Ultraproduct.funMap_cast f w)).trans ?_
    change _ = Structure.funMap f (fun j => ultraproductImage u A (↑(w j)))
    cases f <;> dsimp only [Structure.funMap]
    case mul => exact ultraproductImage_mul u A (w 0) (w 1)
    all_goals
      ext a
      rw [mem_ultraproductImage]
    case sup =>
      simp only [mem_sup, mem_ultraproductImage, Ultrafilter.eventually_or]
    case compl =>
      simp only [mem_compl, mem_ultraproductImage, Ultrafilter.eventually_not]
    case star =>
      induction a using Quotient.inductionOn with | _ a
      simp only [mem_star]
      have hs : (⟦a⟧ : (u : Filter I).Product α) ∈ star (ultraproductImage u A (↑(w 0))) ↔
          (↑(fun i => (A i).conv (a i)) : (u : Filter I).Product α) ∈
            ultraproductImage u A (↑(w 0)) :=
        mem_star (A := ultraproduct u A)
      refine ((eventually_congr ?_).trans (mem_ultraproductImage u A (w 0) _).symm).trans hs.symm
      filter_upwards [eventually_out u a, eventually_out u fun i => (A i).conv (a i)]
        with i e₁ e₂
      change (A i).conv (Quotient.out (↑a : (u : Filter I).Product α) i) ∈ _ ↔ _
      rw [e₁, e₂]
    case one => rfl
  map_rel' r := nomatch r

@[simp]
theorem ultraproductEmbedding_apply [∀ i, Nonempty (α i)] [∀ i, LawfulAtomStructure (A i)]
    (x : Ultraproduct u A) : ultraproductEmbedding u A x = ultraproductImage u A x := rfl

end ComplexAlgebra

end Ultraproduct

end Cslib.RelationAlgebra
