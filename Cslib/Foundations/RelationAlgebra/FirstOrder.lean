/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Cslib.Foundations.RelationAlgebra.Representation
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.ModelTheory.Complexity

import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.Data.Set.Finite.Range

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

end Cslib.RelationAlgebra
