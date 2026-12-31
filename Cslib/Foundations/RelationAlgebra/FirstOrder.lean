/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Cslib.Foundations.RelationAlgebra.Representation
public import Mathlib.Data.Fin.Tuple.Reflection
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.ModelTheory.Semantics

import Mathlib.Data.Set.Finite.Range
import Mathlib.Tactic.DeriveFintype -- shake: keep

/-!

# The first-order theory of relation algebras

This module defines the first-order language and theory of relation algebras. Following
Tarski and Givant, we take five function symbols as primitive.

* `relationAlgebraFunc.sup` denotes join (`⊔`).
* `relationAlgebraFunc.compl` denotes complement (`ᶜ`).
* `relationAlgebraFunc.mul` denotes composition (`*`).
* `relationAlgebraFunc.star` denotes converse (`star`).
* `relationAlgebraFunc.one` denotes the identity for composition (`1`).

Meet (`⊓`) and the Boolean bottom and top (`⊥` and `⊤`) are derived from these primitives.

We express the theory of relation algebras (`FirstOrder.Language.Theory.relationAlgebra`) using
exactly Tarski's axioms and prove that its models agree with `RelationAlgebra`.

`FirstOrder.Language.Theory.representableRelationAlgebra` is also defined, comprising all
first-order sentences true in every representable relation algebra.

## References

* [S. Givant, *Introduction to Relation Algebras*][Givant2017a], Sections 2.1 and 2.4
* [S. Givant, *Advanced Topics in Relation Algebras*][Givant2017b], Section 18.1

-/

@[expose] public section

universe u

namespace Cslib.RelationAlgebra

/-- The function symbols of relation algebras. -/
inductive _root_.FirstOrder.relationAlgebraFunc : ℕ → Type
  | sup : FirstOrder.relationAlgebraFunc 2
  | compl : FirstOrder.relationAlgebraFunc 1
  | mul : FirstOrder.relationAlgebraFunc 2
  | star : FirstOrder.relationAlgebraFunc 1
  | one : FirstOrder.relationAlgebraFunc 0
  deriving DecidableEq

/-- The first-order language of relation algebras. -/
def _root_.FirstOrder.Language.relationAlgebra : FirstOrder.Language where
  Functions := FirstOrder.relationAlgebraFunc
  Relations := fun _ => Empty
  deriving FirstOrder.Language.IsAlgebraic

open FirstOrder FirstOrder.Language Structure

section Terms

variable {α : Type*}

instance : Max (Language.relationAlgebra.Term α) := ⟨Functions.apply₂ .sup⟩
instance : Compl (Language.relationAlgebra.Term α) := ⟨Functions.apply₁ .compl⟩
instance : Min (Language.relationAlgebra.Term α) := ⟨fun x y => (xᶜ ⊔ yᶜ)ᶜ⟩
instance : Mul (Language.relationAlgebra.Term α) := ⟨Functions.apply₂ .mul⟩
instance : One (Language.relationAlgebra.Term α) := ⟨Constants.term .one⟩
instance : Star (Language.relationAlgebra.Term α) := ⟨Functions.apply₁ .star⟩
instance : Top (Language.relationAlgebra.Term α) := ⟨1 ⊔ 1ᶜ⟩
instance : Bot (Language.relationAlgebra.Term α) := ⟨⊤ᶜ⟩

theorem _root_.FirstOrder.Language.relationAlgebra.inf_def (x y : Language.relationAlgebra.Term α) :
    x ⊓ y = (xᶜ ⊔ yᶜ)ᶜ := rfl

theorem _root_.FirstOrder.Language.relationAlgebra.top_def :
    (⊤ : Language.relationAlgebra.Term α) = 1 ⊔ 1ᶜ := rfl

theorem _root_.FirstOrder.Language.relationAlgebra.bot_def :
    (⊥ : Language.relationAlgebra.Term α) = ⊤ᶜ := rfl

end Terms

/--
A Type `M` is a `CompatibleRelationAlgebra` if it is a structure for the language of relation
algebras and this structure is the same as the structure already given on `M` by the classes
`Max`, `Compl` etc.

It is recommended to use this type class as a hypothesis to any theorem whose statement
requires a type to be both a `RelationAlgebra` and a `Language.relationAlgebra.Structure`
-/
/- This class does not extend `Max` etc, because this way it can be used in
combination with a `RelationAlgebra` instance without having multiple different
`Max` structures on the Type. -/
class CompatibleRelationAlgebra (M : Type*) [Max M] [Compl M] [Mul M] [One M] [Star M]
    extends Language.relationAlgebra.Structure M where
  /-- Join in the `Language.relationAlgebra.Structure` is the same as the join given by the
  `Max` instance -/
  funMap_sup : ∀ v, funMap relationAlgebraFunc.sup v = v 0 ⊔ v 1
  /-- Complement in the `Language.relationAlgebra.Structure` is the same as the complement given
  by the `Compl` instance -/
  funMap_compl : ∀ v, funMap relationAlgebraFunc.compl v = (v 0)ᶜ
  /-- Composition in the `Language.relationAlgebra.Structure` is the same as the composition
  given by the `Mul` instance -/
  funMap_mul : ∀ v, funMap relationAlgebraFunc.mul v = v 0 * v 1
  /-- Converse in the `Language.relationAlgebra.Structure` is the same as the converse given by the
  `Star` instance -/
  funMap_star : ∀ v, funMap relationAlgebraFunc.star v = star (v 0)
  /-- The constant `1` in the `Language.relationAlgebra.Structure` is the same as the constant
  given by the `One` instance -/
  funMap_one : ∀ v, funMap relationAlgebraFunc.one v = 1

open CompatibleRelationAlgebra

attribute [simp] funMap_sup funMap_compl funMap_mul funMap_star funMap_one

/--
Given a Type `M` with instances for each of the `RelationAlgebra` operations, make a
`Language.relationAlgebra.Structure M` instance, along with a proof that the operations given
by the `Language.relationAlgebra.Structure` are the same as those given by the `Max` or `Compl`
etc. instances.

This definition can be used when applying a theorem about the model theory of relation
algebras to a literal relation algebra `M`, by writing
`let _ := compatibleOfRelationAlgebra M`. After this, Lean will be able to find the instance
for `M ⊨ Theory.relationAlgebra`, and it will be possible to apply theorems about the model
theory of relation algebras.

This is a `def` and not an `instance`, because the path
`RelationAlgebra` => `Language.relationAlgebra.Structure` => `RelationAlgebra` cannot be made to
commute by definition
-/
@[instance_reducible]
def compatibleOfRelationAlgebra (M : Type*) [Max M] [Compl M] [Mul M] [One M] [Star M] :
    CompatibleRelationAlgebra M where
  funMap
  | .sup, v => v 0 ⊔ v 1
  | .compl, v => (v 0)ᶜ
  | .mul, v => v 0 * v 1
  | .star, v => star (v 0)
  | .one, _ => 1
  funMap_sup _ := rfl
  funMap_compl _ := rfl
  funMap_mul _ := rfl
  funMap_star _ := rfl
  funMap_one _ := rfl

section Realize

variable {α M : Type*} [Max M] [Compl M] [Mul M] [One M] [Star M] [CompatibleRelationAlgebra M]
  {v : α → M} {x y : Language.relationAlgebra.Term α}

@[simp]
theorem realize_sup : (x ⊔ y).realize v = x.realize v ⊔ y.realize v :=
  Term.realize_functions_apply₂.trans (funMap_sup _)

@[simp]
theorem realize_compl : xᶜ.realize v = (x.realize v)ᶜ :=
  Term.realize_functions_apply₁.trans (funMap_compl _)

@[simp]
theorem realize_inf {A : Type*} [RelationAlgebra A] [CompatibleRelationAlgebra A] {v : α → A} :
    (x ⊓ y).realize v = x.realize v ⊓ y.realize v := by
  simp [Language.relationAlgebra.inf_def]

@[simp]
theorem realize_top {A : Type*} [RelationAlgebra A] [CompatibleRelationAlgebra A] {v : α → A} :
    (⊤ : Language.relationAlgebra.Term α).realize v = ⊤ := by
  simp [Language.relationAlgebra.top_def]

@[simp]
theorem realize_bot {A : Type*} [RelationAlgebra A] [CompatibleRelationAlgebra A] {v : α → A} :
    (⊥ : Language.relationAlgebra.Term α).realize v = ⊥ := by
  simp [Language.relationAlgebra.bot_def]

@[simp]
theorem realize_mul : (x * y).realize v = x.realize v * y.realize v :=
  Term.realize_functions_apply₂.trans (funMap_mul _)

@[simp]
theorem realize_one : (1 : Language.relationAlgebra.Term α).realize v = 1 :=
  Term.realize_constants.trans (funMap_one _)

@[simp]
theorem realize_star : (star x).realize v = star (x.realize v) :=
  Term.realize_functions_apply₁.trans (funMap_star _)

end Realize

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
def Axiom.toSentence : Axiom → Language.relationAlgebra.Sentence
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
def _root_.FirstOrder.Language.Theory.relationAlgebra : Language.relationAlgebra.Theory :=
  Set.range Axiom.toSentence

theorem _root_.FirstOrder.Language.Theory.relationAlgebra_finite :
    Theory.relationAlgebra.Finite :=
  Set.finite_range _

section

variable {M : Type*} [Max M] [Compl M] [Mul M] [One M] [Star M] [CompatibleRelationAlgebra M]

theorem Axiom.realize_toSentence_iff_toProp (a : Axiom) : M ⊨ a.toSentence ↔ a.toProp M := by
  cases a <;> simp [Sentence.Realize, Formula.Realize, Fin.snoc]

theorem Axiom.toProp_of_model [M ⊨ Theory.relationAlgebra] (a : Axiom) : a.toProp M :=
  a.realize_toSentence_iff_toProp.mp
    (Theory.relationAlgebra.realize_sentence_of_mem (Set.mem_range_self a))

end

instance (M : Type*) [RelationAlgebra M] [CompatibleRelationAlgebra M] :
    M ⊨ Theory.relationAlgebra where
  realize_of_mem := Set.forall_mem_range.mpr fun a => a.realize_toSentence_iff_toProp.mpr <|
    match a with
    | .supComm => sup_comm
    | .supAssoc => sup_assoc
    | .huntington => BooleanAlgebra.huntington
    | .mulAssoc => mul_assoc
    | .mulOne => mul_one
    | .starInvolutive => star_star
    | .starMul => star_mul
    | .supMul => sup_mul
    | .starSup => star_sup
    | .tarski => fun x y => sup_of_le_right (tarski x y)

section

variable (M : Type*) [s : Language.relationAlgebra.Structure M]

/-- The `Max` instance on `M` induced by the interpretation of `relationAlgebraFunc.sup`. -/
abbrev maxOfStructure : Max M where
  max x y := s.funMap .sup ![x, y]

/-- The `Compl` instance on `M` induced by the interpretation of `relationAlgebraFunc.compl`. -/
abbrev complOfStructure : Compl M where
  compl x := s.funMap .compl ![x]

/-- The `Mul` instance on `M` induced by the interpretation of `relationAlgebraFunc.mul`. -/
abbrev mulOfStructure : Mul M where
  mul x y := s.funMap .mul ![x, y]

/-- The `One` instance on `M` induced by the interpretation of `relationAlgebraFunc.one`. -/
abbrev oneOfStructure : One M where
  one := s.funMap .one ![]

/-- The `Star` instance on `M` induced by the interpretation of `relationAlgebraFunc.star`. -/
abbrev starOfStructure : Star M where
  star x := s.funMap .star ![x]

attribute [local instance] maxOfStructure complOfStructure mulOfStructure oneOfStructure
  starOfStructure

/--
Given a Type `M` with a `Language.relationAlgebra.Structure M`, the instance given by
`maxOfStructure` etc. are compatible with the `Language.relationAlgebra.Structure` instance on `M`.

This definition is only to be used when `maxOfStructure`, `complOfStructure` etc
are local instances.
-/
abbrev compatibleOfStructure : CompatibleRelationAlgebra M where
  funMap_sup v := congrArg (s.funMap .sup) (FinVec.etaExpand_eq v).symm
  funMap_compl v := congrArg (s.funMap .compl) (FinVec.etaExpand_eq v).symm
  funMap_mul v := congrArg (s.funMap .mul) (FinVec.etaExpand_eq v).symm
  funMap_star v := congrArg (s.funMap .star) (FinVec.etaExpand_eq v).symm
  funMap_one v := congrArg (s.funMap .one) (FinVec.etaExpand_eq v).symm

/-- Every model of `FirstOrder.Language.Theory.relationAlgebra` carries a relation algebra
structure.

When this is used, it is almost always useful to also add locally the instance
`compatibleOfModel` afterwards. -/
@[instance_reducible]
def ofModel [M ⊨ Theory.relationAlgebra] : RelationAlgebra M :=
  letI := compatibleOfStructure M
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

section

attribute [local instance] ofModel

/--
The instances given by `ofModel` are compatible with the `Language.relationAlgebra.Structure`
instance on `M`. This instance is to be used on models for the language of relation algebras
that do not already have the relation algebra operations on the Type.

Always add `ofModel` as a local instance first before using this instance.
-/
abbrev compatibleOfModel (M : Type*) [Language.relationAlgebra.Structure M]
    [M ⊨ Theory.relationAlgebra] : CompatibleRelationAlgebra M :=
  compatibleOfStructure M

end

/-- The first-order sentences of representable relation algebras. -/
def _root_.FirstOrder.Language.Theory.representableRelationAlgebra :
    Language.relationAlgebra.Theory :=
  {φ | ∀ (α : Type u) [RelationAlgebra α] [CompatibleRelationAlgebra α], Representable α → α ⊨ φ}

theorem _root_.FirstOrder.Language.Theory.subset_representableRelationAlgebra_iff
    {T : Language.relationAlgebra.Theory} :
    T ⊆ Theory.representableRelationAlgebra.{u} ↔
      ∀ (α : Type u) [RelationAlgebra α] [CompatibleRelationAlgebra α], Representable α → α ⊨ T :=
  ⟨fun h α _ _ hr => (Theory.model_iff T).mpr fun _ hφ => h hφ α hr,
    fun h _ hφ α _ _ hr => (Theory.model_iff T).mp (h α hr) _ hφ⟩

theorem _root_.FirstOrder.Language.Theory.relationAlgebra_subset_representableRelationAlgebra :
    Theory.relationAlgebra ⊆ Theory.representableRelationAlgebra.{u} :=
  Theory.subset_representableRelationAlgebra_iff.mpr fun _ _ _ _ => inferInstance

theorem Representable.model_representableRelationAlgebra {α : Type u} [RelationAlgebra α]
    [CompatibleRelationAlgebra α] (h : Representable α) :
    α ⊨ Theory.representableRelationAlgebra.{u} :=
  Theory.subset_representableRelationAlgebra_iff.mp (Set.Subset.refl _) α h

end Cslib.RelationAlgebra
