/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Cslib.Foundations.RelationAlgebra.AtomStructure
public import Cslib.Foundations.RelationAlgebra.Representation
public import Mathlib.Data.Fin.Tuple.Reflection
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.ModelTheory.Semantics
public import Mathlib.ModelTheory.Ultraproducts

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
first-order sentences true in every representable relation algebra in `Type`, as justified by
`FirstOrder.Language.Theory.representableRelationAlgebra_model_iff`.

## References

* [S. Givant, *Introduction to Relation Algebras*][Givant2017a], Sections 2.1 and 2.4
* [S. Givant, *Advanced Topics in Relation Algebras*][Givant2017b], Section 18.1

-/

@[expose] public section

namespace FirstOrder

/-- The function symbols of relation algebras. -/
inductive relationAlgebraFunc : ℕ → Type
  | sup : relationAlgebraFunc 2
  | compl : relationAlgebraFunc 1
  | mul : relationAlgebraFunc 2
  | star : relationAlgebraFunc 1
  | one : relationAlgebraFunc 0
  deriving DecidableEq

/-- The first-order language of relation algebras. -/
def Language.relationAlgebra : Language where
  Functions := relationAlgebraFunc
  Relations := fun _ => Empty
  deriving Language.IsAlgebraic

namespace Language.relationAlgebra

/-- `relationAlgebraFunc.sup`, but with the defeq type `Language.relationAlgebra.Functions 2`
instead of `relationAlgebraFunc 2` -/
abbrev supFunc : Language.relationAlgebra.Functions 2 := relationAlgebraFunc.sup

/-- `relationAlgebraFunc.compl`, but with the defeq type `Language.relationAlgebra.Functions 1`
instead of `relationAlgebraFunc 1` -/
abbrev complFunc : Language.relationAlgebra.Functions 1 := relationAlgebraFunc.compl

/-- `relationAlgebraFunc.mul`, but with the defeq type `Language.relationAlgebra.Functions 2`
instead of `relationAlgebraFunc 2` -/
abbrev mulFunc : Language.relationAlgebra.Functions 2 := relationAlgebraFunc.mul

/-- `relationAlgebraFunc.star`, but with the defeq type `Language.relationAlgebra.Functions 1`
instead of `relationAlgebraFunc 1` -/
abbrev starFunc : Language.relationAlgebra.Functions 1 := relationAlgebraFunc.star

/-- `relationAlgebraFunc.one`, but with the defeq type `Language.relationAlgebra.Functions 0`
instead of `relationAlgebraFunc 0` -/
abbrev oneFunc : Language.relationAlgebra.Functions 0 := relationAlgebraFunc.one

variable {α : Type*}

instance : Max (relationAlgebra.Term α) := ⟨supFunc.apply₂⟩
instance : Compl (relationAlgebra.Term α) := ⟨complFunc.apply₁⟩
instance : Min (relationAlgebra.Term α) := ⟨fun x y => (xᶜ ⊔ yᶜ)ᶜ⟩
instance : Mul (relationAlgebra.Term α) := ⟨mulFunc.apply₂⟩
instance : One (relationAlgebra.Term α) := ⟨Constants.term oneFunc⟩
instance : Star (relationAlgebra.Term α) := ⟨starFunc.apply₁⟩
instance : Top (relationAlgebra.Term α) := ⟨1 ⊔ 1ᶜ⟩
instance : Bot (relationAlgebra.Term α) := ⟨⊤ᶜ⟩

theorem sup_def (x y : relationAlgebra.Term α) : x ⊔ y = supFunc.apply₂ x y := rfl

theorem compl_def (x : relationAlgebra.Term α) : xᶜ = complFunc.apply₁ x := rfl

theorem mul_def (x y : relationAlgebra.Term α) : x * y = mulFunc.apply₂ x y := rfl

theorem one_def : (1 : relationAlgebra.Term α) = Constants.term oneFunc := rfl

theorem star_def (x : relationAlgebra.Term α) : star x = starFunc.apply₁ x := rfl

theorem inf_def (x y : relationAlgebra.Term α) : x ⊓ y = (xᶜ ⊔ yᶜ)ᶜ := rfl

theorem top_def : (⊤ : relationAlgebra.Term α) = 1 ⊔ 1ᶜ := rfl

theorem bot_def : (⊥ : relationAlgebra.Term α) = ⊤ᶜ := rfl

end Language.relationAlgebra

end FirstOrder

namespace Cslib.RelationAlgebra

open FirstOrder FirstOrder.Language Structure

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
  funMap_sup : ∀ v, funMap relationAlgebra.supFunc v = v 0 ⊔ v 1
  /-- Complement in the `Language.relationAlgebra.Structure` is the same as the complement given
  by the `Compl` instance -/
  funMap_compl : ∀ v, funMap relationAlgebra.complFunc v = (v 0)ᶜ
  /-- Composition in the `Language.relationAlgebra.Structure` is the same as the composition
  given by the `Mul` instance -/
  funMap_mul : ∀ v, funMap relationAlgebra.mulFunc v = v 0 * v 1
  /-- Converse in the `Language.relationAlgebra.Structure` is the same as the converse given by the
  `Star` instance -/
  funMap_star : ∀ v, funMap relationAlgebra.starFunc v = star (v 0)
  /-- The constant `1` in the `Language.relationAlgebra.Structure` is the same as the constant
  given by the `One` instance -/
  funMap_one : ∀ v, funMap relationAlgebra.oneFunc v = 1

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
theorem realize_inf {A : Type*} [BooleanAlgebra A] [Mul A] [One A] [Star A]
    [CompatibleRelationAlgebra A] {v : α → A} :
    (x ⊓ y).realize v = x.realize v ⊓ y.realize v := by
  simp [Language.relationAlgebra.inf_def]

@[simp]
theorem realize_top {A : Type*} [BooleanAlgebra A] [Mul A] [One A] [Star A]
    [CompatibleRelationAlgebra A] {v : α → A} :
    (⊤ : Language.relationAlgebra.Term α).realize v = ⊤ := by
  simp [Language.relationAlgebra.top_def]

@[simp]
theorem realize_bot {A : Type*} [BooleanAlgebra A] [Mul A] [One A] [Star A]
    [CompatibleRelationAlgebra A] {v : α → A} :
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
  max x y := s.funMap relationAlgebra.supFunc ![x, y]

/-- The `Compl` instance on `M` induced by the interpretation of `relationAlgebraFunc.compl`. -/
abbrev complOfStructure : Compl M where
  compl x := s.funMap relationAlgebra.complFunc ![x]

/-- The `Mul` instance on `M` induced by the interpretation of `relationAlgebraFunc.mul`. -/
abbrev mulOfStructure : Mul M where
  mul x y := s.funMap relationAlgebra.mulFunc ![x, y]

/-- The `One` instance on `M` induced by the interpretation of `relationAlgebraFunc.one`. -/
abbrev oneOfStructure : One M where
  one := s.funMap relationAlgebra.oneFunc ![]

/-- The `Star` instance on `M` induced by the interpretation of `relationAlgebraFunc.star`. -/
abbrev starOfStructure : Star M where
  star x := s.funMap relationAlgebra.starFunc ![x]

attribute [local instance] maxOfStructure complOfStructure mulOfStructure oneOfStructure
  starOfStructure

/--
Given a Type `M` with a `Language.relationAlgebra.Structure M`, the instance given by
`maxOfStructure` etc. are compatible with the `Language.relationAlgebra.Structure` instance on `M`.

This definition is only to be used when `maxOfStructure`, `complOfStructure` etc
are local instances.
-/
abbrev compatibleOfStructure : CompatibleRelationAlgebra M where
  funMap_sup v := congrArg (s.funMap relationAlgebra.supFunc) (FinVec.etaExpand_eq v).symm
  funMap_compl v := congrArg (s.funMap relationAlgebra.complFunc) (FinVec.etaExpand_eq v).symm
  funMap_mul v := congrArg (s.funMap relationAlgebra.mulFunc) (FinVec.etaExpand_eq v).symm
  funMap_star v := congrArg (s.funMap relationAlgebra.starFunc) (FinVec.etaExpand_eq v).symm
  funMap_one v := congrArg (s.funMap relationAlgebra.oneFunc) (FinVec.etaExpand_eq v).symm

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

/-- The first-order sentences of representable relation algebras in `Type`, as justified by
`FirstOrder.Language.Theory.representableRelationAlgebra_model_iff`. -/
def _root_.FirstOrder.Language.Theory.representableRelationAlgebra :
    Language.relationAlgebra.Theory :=
  {φ | ∀ (α : Type) [RelationAlgebra α] [CompatibleRelationAlgebra α], Representable α → α ⊨ φ}

theorem_wanted Representable.model_representableRelationAlgebra {α : Type*} [RelationAlgebra α]
    [CompatibleRelationAlgebra α] (h : Representable α) :
    α ⊨ Theory.representableRelationAlgebra

theorem_wanted representable_of_model_representableRelationAlgebra {α : Type*} [RelationAlgebra α]
    [CompatibleRelationAlgebra α] [α ⊨ Theory.representableRelationAlgebra] :
    Representable α

/-- The models of `FirstOrder.Language.Theory.representableRelationAlgebra` are exactly the
representable relation algebras. -/
theorem_wanted _root_.FirstOrder.Language.Theory.representableRelationAlgebra_model_iff {α : Type*}
    [RelationAlgebra α] [CompatibleRelationAlgebra α] :
    α ⊨ Theory.representableRelationAlgebra ↔ Representable α :=
  ⟨fun _ => ❰representable_of_model_representableRelationAlgebra❱,
    ❰Representable.model_representableRelationAlgebra❱⟩

section Ultraproduct

open Filter

private theorem eventually_out {I : Type*} (u : Ultrafilter I) {B : I → Type*} (x : ∀ i, B i) :
    ∀ᶠ i in u, Quotient.out (↑x : (u : Filter I).Product B) i = x i :=
  Quotient.mk_out (s := (u : Filter I).productSetoid B) x

private theorem eventually_exists {I : Type*} (u : Ultrafilter I) {α : I → Type*}
    [∀ i, Nonempty (α i)] {p : ∀ i, α i → Prop} (h : ∀ᶠ i in u, ∃ a, p i a) :
    ∃ a : ∀ i, α i, ∀ᶠ i in u, p i (a i) :=
  ⟨fun i => Classical.epsilon (p i), h.mono fun _ hi => Classical.epsilon_spec hi⟩

instance _root_.FirstOrder.Language.Ultraproduct.model {L : Language} {I : Type*}
    {u : Ultrafilter I} {M : I → Type*} [∀ i, L.Structure (M i)] [∀ i, Nonempty (M i)]
    {T : L.Theory} [∀ i, M i ⊨ T] : (u : Filter I).Product M ⊨ T where
  realize_of_mem φ hφ :=
    (Ultraproduct.sentence_realize φ).mpr (.of_forall fun _ => T.realize_sentence_of_mem hφ)

namespace Ultraproduct

variable {I : Type*} (u : Ultrafilter I) {M : I → Type*} [∀ i, RelationAlgebra (M i)]
  [∀ i, CompatibleRelationAlgebra (M i)]

instance : RelationAlgebra ((u : Filter I).Product M) := ofModel _

instance : CompatibleRelationAlgebra ((u : Filter I).Product M) := compatibleOfModel _

private theorem eq_cast_of_funMap {n : ℕ} (f : Language.relationAlgebra.Functions n)
    (x : Fin n → ∀ i, M i) {a : (u : Filter I).Product M} {b : ∀ i, M i}
    (ha : (CompatibleRelationAlgebra.toStructure (M := (u : Filter I).Product M)).funMap f
      (fun j => ↑(x j)) = a)
    (hb : ∀ i, funMap f (fun j => x j i) = b i) : a = ↑b :=
  ha.symm.trans ((Ultraproduct.funMap_cast f x).trans (congrArg _ (funext hb)))

theorem sup_cast (x y : ∀ i, M i) :
    (↑x ⊔ ↑y : (u : Filter I).Product M) = ↑(fun i => x i ⊔ y i) :=
  eq_cast_of_funMap u .sup ![x, y] (funMap_sup _) fun _ => funMap_sup _

theorem compl_cast (x : ∀ i, M i) :
    ((↑x)ᶜ : (u : Filter I).Product M) = ↑(fun i => (x i)ᶜ) :=
  eq_cast_of_funMap u .compl ![x] (funMap_compl _) fun _ => funMap_compl _

theorem mul_cast (x y : ∀ i, M i) :
    (↑x * ↑y : (u : Filter I).Product M) = ↑(fun i => x i * y i) :=
  eq_cast_of_funMap u .mul ![x, y] (funMap_mul _) fun _ => funMap_mul _

theorem star_cast (x : ∀ i, M i) :
    (star ↑x : (u : Filter I).Product M) = ↑(fun i => star (x i)) :=
  eq_cast_of_funMap u .star ![x] (funMap_star _) fun _ => funMap_star _

theorem one_cast : (1 : (u : Filter I).Product M) = ↑(fun i => (1 : M i)) :=
  eq_cast_of_funMap u .one ![] (funMap_one _) fun _ => funMap_one _

theorem bot_cast : (⊥ : (u : Filter I).Product M) = ↑(fun i => (⊥ : M i)) := by
  rw [← compl_top, ← sup_compl_eq_top (x := (1 : (u : Filter I).Product M)), one_cast,
    compl_cast, sup_cast, compl_cast]
  exact congrArg _ (funext fun i => by simp)

theorem cast_le_cast {x y : ∀ i, M i} :
    LE.le (α := (u : Filter I).Product M) ↑x ↑y ↔ ∀ᶠ i in u, x i ≤ y i :=
  ⟨fun h => (Quotient.exact ((sup_cast u x y).symm.trans (sup_eq_right.mpr h))).mono
      fun _ => sup_eq_right.mp,
    fun h => sup_eq_right.mp
      ((sup_cast u x y).trans (Quotient.sound (h.mono fun _ => sup_eq_right.mpr)))⟩

theorem isAtom_cast {x : ∀ i, M i} (h : ∀ᶠ i in u, IsAtom (x i)) :
    IsAtom (α := (u : Filter I).Product M) ↑x := by
  refine isAtom_iff_le_of_ge.mpr ⟨fun hx => ?_, ?_⟩
  · rw [bot_cast] at hx
    obtain ⟨i, hi, hb⟩ := (h.and (Quotient.exact hx)).exists
    exact hi.ne_bot hb
  · rintro ⟨y⟩ hy hle
    have hy' : ∀ᶠ i in u, y i ≠ ⊥ :=
      Ultrafilter.eventually_not.mpr fun hb => hy ((Quotient.sound hb).trans (bot_cast u).symm)
    refine (cast_le_cast u).mpr ?_
    filter_upwards [h, hy', (cast_le_cast (M := M) u).mp hle] with i ha hb hl
    exact (isAtom_iff_le_of_ge.mp ha).2 _ hb hl

instance [∀ i, TrivialStar (M i)] : TrivialStar ((u : Filter I).Product M) where
  star_trivial := by
    rintro ⟨x⟩
    exact (star_cast u x).trans (congrArg _ (funext fun i => star_trivial (x i)))

instance [∀ i, IsIntegral (M i)] : IsIntegral ((u : Filter I).Product M) where
  isAtom_one := one_cast (M := M) u ▸
    isAtom_cast (M := M) u (.of_forall fun _ => IsIntegral.isAtom_one)

instance [∀ i, IsAtomic (M i)] : IsAtomic ((u : Filter I).Product M) where
  eq_bot_or_exists_atom_le := by
    rintro ⟨x⟩
    by_cases hx : ∀ᶠ i in u, x i = ⊥
    · exact Or.inl ((Quotient.sound hx).trans (bot_cast u).symm)
    · have h : ∀ᶠ i in u, ∃ a, IsAtom a ∧ a ≤ x i := (Ultrafilter.eventually_not.mpr hx).mono
        fun i hi => (eq_bot_or_exists_atom_le (x i)).resolve_left hi
      obtain ⟨a, ha⟩ := eventually_exists u h
      exact Or.inr ⟨↑a, isAtom_cast u (ha.mono fun _ h => h.1),
        (cast_le_cast u).mpr (ha.mono fun _ h => h.2)⟩

/-- TODO -/
def diagonal (A : Type*) [RelationAlgebra A] [CompatibleRelationAlgebra A] :
    RelationAlgebraHom A ((u : Filter I).Product fun _ => A) :=
  .ofTarski (fun x => ↑(fun _ : I => x))
    (fun x y => (sup_cast u (fun _ => x) fun _ => y).symm)
    (fun x => (compl_cast u fun _ => x).symm)
    (fun x y => (mul_cast u (fun _ => x) fun _ => y).symm)
    (one_cast u).symm
    (fun x => (star_cast u fun _ => x).symm)

theorem diagonal_injective (A : Type*) [RelationAlgebra A] [CompatibleRelationAlgebra A] :
    Function.Injective (diagonal u A) :=
  fun _ _ h => eventually_const.mp (Quotient.exact h)

end Ultraproduct

namespace AtomStructure

variable {I : Type*} {α : I → Type*} (u : Ultrafilter I) (A : ∀ i, AtomStructure (α i))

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

end AtomStructure

namespace ComplexAlgebra

open AtomStructure

instance {α : Type*} (A : AtomStructure α) : CompatibleRelationAlgebra (ComplexAlgebra A) :=
  compatibleOfRelationAlgebra _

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

private theorem ultraproductImage_sup (x y : ∀ i, ComplexAlgebra (A i)) :
    ultraproductImage u A (↑(fun i => x i ⊔ y i)) =
      ultraproductImage u A (↑x) ⊔ ultraproductImage u A (↑y) := by
  ext a
  simp only [mem_sup, mem_ultraproductImage, Ultrafilter.eventually_or]

private theorem ultraproductImage_compl (x : ∀ i, ComplexAlgebra (A i)) :
    ultraproductImage u A (↑(fun i => (x i)ᶜ)) = (ultraproductImage u A (↑x))ᶜ := by
  ext a
  simp only [mem_compl, mem_ultraproductImage, Ultrafilter.eventually_not]

private theorem ultraproductImage_star [∀ i, LawfulAtomStructure (A i)]
    (x : ∀ i, ComplexAlgebra (A i)) :
    ultraproductImage u A (↑(fun i => star (x i))) = star (ultraproductImage u A (↑x)) := by
  ext a
  rw [mem_ultraproductImage]
  induction a using Quotient.inductionOn with | _ a
  simp only [mem_star]
  have hs : (⟦a⟧ : (u : Filter I).Product α) ∈ star (ultraproductImage u A (↑x)) ↔
      (↑(fun i => (A i).conv (a i)) : (u : Filter I).Product α) ∈ ultraproductImage u A (↑x) :=
    mem_star (A := ultraproduct u A)
  refine ((eventually_congr ?_).trans (mem_ultraproductImage u A x _).symm).trans hs.symm
  filter_upwards [eventually_out u a, eventually_out u fun i => (A i).conv (a i)] with i e₁ e₂
  change (A i).conv (Quotient.out (↑a : (u : Filter I).Product α) i) ∈ _ ↔ _
  rw [e₁, e₂]

private theorem ultraproductImage_one :
    ultraproductImage u A (↑(fun i => (1 : ComplexAlgebra (A i)))) = 1 := by
  ext a
  rw [mem_ultraproductImage]
  rfl

/-- TODO -/
noncomputable def ultraproductHom [∀ i, Nonempty (α i)] [∀ i, LawfulAtomStructure (A i)] :
    RelationAlgebraHom (Ultraproduct u A) (ComplexAlgebra (ultraproduct u A)) :=
  .ofTarski (ultraproductImage u A)
    (by
      rintro ⟨x⟩ ⟨y⟩
      exact (congrArg _ (Ultraproduct.sup_cast u x y)).trans (ultraproductImage_sup u A x y))
    (by
      rintro ⟨x⟩
      exact (congrArg _ (Ultraproduct.compl_cast u x)).trans (ultraproductImage_compl u A x))
    (by
      rintro ⟨x⟩ ⟨y⟩
      exact (congrArg _ (Ultraproduct.mul_cast u x y)).trans (ultraproductImage_mul u A x y))
    (by exact (congrArg _ (Ultraproduct.one_cast u)).trans (ultraproductImage_one u A))
    (by
      rintro ⟨x⟩
      exact (congrArg _ (Ultraproduct.star_cast u x)).trans (ultraproductImage_star u A x))

@[simp]
theorem ultraproductHom_apply [∀ i, Nonempty (α i)] [∀ i, LawfulAtomStructure (A i)]
    (x : Ultraproduct u A) : ultraproductHom u A x = ultraproductImage u A x := rfl

theorem ultraproductHom_injective [∀ i, Nonempty (α i)] [∀ i, LawfulAtomStructure (A i)] :
    Function.Injective (ultraproductHom u A) :=
  ultraproductImage_injective u A

end ComplexAlgebra

end Ultraproduct

end Cslib.RelationAlgebra
