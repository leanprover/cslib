/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Cslib.Foundations.RelationAlgebra.Representation
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.ModelTheory.Complexity

/-!
# The first-order theory of relation algebras

We use the signature from [Monk1964], p. 207. Equality belongs to the logic, and the
Boolean bounds are definable using identity and complement.

Terms support `⊔`, `⊓`, `ᶜ`, `*`, `star` and `1`. In a relation algebra, `simp [Structure.funMap]`
evaluates these operations under `Term.realize`.

`theory` is a finite universal axiomatization of relation algebras. The constructor
`ofModel` recovers a relation algebra from a model, and `model_theory_iff` says that
the models are exactly the structures arising from `RelationAlgebra` instances.

Relation algebra homomorphisms and equivalences preserve this signature. The
`StrongHomClass` instances let us use `HomClass.toHom` and `StrongHomClass.toEquiv`
to view them as first-order homomorphisms and isomorphisms.
`RelationAlgebraHom.ofFirstOrderHom` converts a first-order homomorphism back into
a relation algebra homomorphism.

`Language.Theory` in Mathlib is any set of sentences. In the terminology of
[Givant2017b], Section 18.1, `theory` is a finite set of axioms generating the theory
of relation algebras, while `representableTheory` is `Th(RRA)`, the set of all sentences
true in every representable relation algebra in a fixed universe.

A structure embedding into a representable relation algebra satisfies `theory` by
universality. Its relation algebra is representable by restriction along the embedding,
so it also satisfies `representableTheory`.

## References

* [J. D. Monk, *On representable relation algebras*][Monk1964]
* [S. Givant, *Advanced Topics in Relation Algebras*][Givant2017b], Section 18.1, pp. 317–319
-/

@[expose] public section

universe u

namespace Cslib.RelationAlgebra

/-- The function symbols of relation algebras, indexed by arity. -/
inductive FunctionSymbol : ℕ → Type
  | sup : FunctionSymbol 2
  | inf : FunctionSymbol 2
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

/-- Interpret composition, converse and identity as multiplication, star and one. -/
instance instStructureLanguage (α : Type*) [RelationAlgebra α] : language.Structure α where
  funMap
  | .sup, v => v 0 ⊔ v 1
  | .inf, v => v 0 ⊓ v 1
  | .compl, v => (v 0)ᶜ
  | .mul, v => v 0 * v 1
  | .star, v => star (v 0)
  | .one, _ => 1

open FirstOrder FirstOrder.Language Structure

section Terms

variable {α : Type*}

instance : Max (language.Term α) := ⟨Functions.apply₂ .sup⟩
instance : Min (language.Term α) := ⟨Functions.apply₂ .inf⟩
instance : Compl (language.Term α) := ⟨Functions.apply₁ .compl⟩
instance : Mul (language.Term α) := ⟨Functions.apply₂ .mul⟩
instance : One (language.Term α) := ⟨Constants.term .one⟩
instance : Star (language.Term α) := ⟨Functions.apply₁ .star⟩

variable {M : Type*} [language.Structure M] {v : α → M} {x y : language.Term α}

@[simp]
theorem realize_sup : (x ⊔ y).realize v = funMap (L := language) .sup ![x.realize v, y.realize v] :=
  Term.realize_functions_apply₂

@[simp]
theorem realize_inf : (x ⊓ y).realize v = funMap (L := language) .inf ![x.realize v, y.realize v] :=
  Term.realize_functions_apply₂

@[simp]
theorem realize_compl : xᶜ.realize v = funMap (L := language) .compl ![x.realize v] :=
  Term.realize_functions_apply₁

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

/-- The defining equation for meet in Monk's signature and the ten equations of
`RelationAlgebra.ofTarski`. The variables `&0`, `&1` and `&2` are bound in that order. -/
def theory : language.Theory :=
  { ∀' ∀' ((&0 ⊓ &1) =' ((&0)ᶜ ⊔ (&1)ᶜ)ᶜ),
    ∀' ∀' ((&0 ⊔ &1) =' (&1 ⊔ &0)),
    ∀' ∀' ∀' (((&0 ⊔ &1) ⊔ &2) =' (&0 ⊔ (&1 ⊔ &2))),
    ∀' ∀' ((((&0)ᶜ ⊔ &1)ᶜ ⊔ ((&0)ᶜ ⊔ (&1)ᶜ)ᶜ) =' &0),
    ∀' ∀' ∀' (((&0 * &1) * &2) =' (&0 * (&1 * &2))),
    ∀' ((&0 * 1) =' &0),
    ∀' (star (star &0) =' &0),
    ∀' ∀' (star (&0 * &1) =' (star &1 * star &0)),
    ∀' ∀' ∀' (((&0 ⊔ &1) * &2) =' (&0 * &2 ⊔ &1 * &2)),
    ∀' ∀' (star (&0 ⊔ &1) =' (star &0 ⊔ star &1)),
    ∀' ∀' ((star &0 * (&0 * &1)ᶜ ⊔ (&1)ᶜ) =' (&1)ᶜ) }

theorem theory_finite : theory.Finite := by simp [theory]

instance : theory.IsUniversal := ⟨by
  simp only [theory, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
  repeat' apply And.intro
  all_goals repeat' apply BoundedFormula.IsUniversal.all
  all_goals exact (BoundedFormula.IsAtomic.equal _ _).isUniversal⟩

instance (M : Type*) [RelationAlgebra M] : M ⊨ theory := by
  simp only [theory, Theory.model_insert_iff, Theory.model_singleton_iff]
  have meet (x y : M) : x ⊓ y = (xᶜ ⊔ yᶜ)ᶜ := by simp
  exact ⟨meet, sup_comm, sup_assoc, BooleanAlgebra.huntington, mul_assoc, mul_one, star_star,
    star_mul, sup_mul, star_sup, fun x y => sup_eq_right.mpr (tarski x y)⟩

/-- Recover a relation algebra from a model of `theory`. Use `let _ := ofModel M` locally
to work with the algebraic operations on `M`. -/
@[instance_reducible]
def ofModel (M : Type*) [language.Structure M] [h : M ⊨ theory] : RelationAlgebra M := by
  simp only [theory, Theory.model_insert_iff, Theory.model_singleton_iff, Sentence.Realize,
    Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_bdEqual,
    realize_sup, realize_inf, realize_compl, realize_mul, realize_one, realize_star] at h
  obtain ⟨-, sup_comm, sup_assoc, huntington, mul_assoc, mul_one, star_star, star_mul, sup_mul,
    star_sup, tarski⟩ := h
  let _ : Max M := ⟨fun x y => funMap (L := language) .sup ![x, y]⟩
  let _ : Compl M := ⟨fun x => funMap (L := language) .compl ![x]⟩
  let _ : Mul M := ⟨fun x y => funMap (L := language) .mul ![x, y]⟩
  let _ : One M := ⟨funMap (L := language) .one ![]⟩
  let _ : Star M := ⟨fun x => funMap (L := language) .star ![x]⟩
  exact ofTarski sup_comm sup_assoc huntington mul_assoc mul_one star_star star_mul sup_mul
    star_sup tarski

/-- The recovered algebra interprets every symbol as in the original structure.
For meet this uses the first axiom of `theory`, since `ofTarski` defines meet by De Morgan's law. -/
theorem instStructureLanguage_ofModel (M : Type*) [s : language.Structure M] [h : M ⊨ theory] :
    @instStructureLanguage M (ofModel M) = s := by
  apply Structure.ext
  · funext n a v
    cases a
    case' inf =>
      have meet := (Theory.model_insert_iff.mp h).1
      simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
        BoundedFormula.realize_bdEqual, realize_inf, realize_compl, realize_sup] at meet
      refine (meet (v 0) (v 1)).symm.trans ?_
    all_goals
      refine congrArg (funMap (L := language) (M := M) _) ?_
      simp [funext_iff, Fin.forall_fin_succ, Fin.snoc]
  · funext n r
    cases r

/-- The models of `theory` are exactly the first-order structures of relation algebras. -/
theorem model_theory_iff {M : Type*} [s : language.Structure M] :
    M ⊨ theory ↔ ∃ r : RelationAlgebra M, @instStructureLanguage M r = s := by
  refine ⟨fun _ => ⟨ofModel M, instStructureLanguage_ofModel M⟩, ?_⟩
  rintro ⟨r, rfl⟩
  infer_instance

instance {A B : Type*} [RelationAlgebra A] [RelationAlgebra B] :
    StrongHomClass language (RelationAlgebraHom A B) A B where
  map_fun _ _ a _ := by
    cases a <;> simp only [funMap, Function.comp_apply, map_sup, map_inf, map_compl',
      map_mul, map_star, map_one]
  map_rel _ _ r := nomatch r

instance {A B : Type*} [RelationAlgebra A] [RelationAlgebra B] :
    StrongHomClass language (RelationAlgebraEquiv A B) A B where
  map_fun e := StrongHomClass.map_fun e.toHom
  map_rel _ _ r := nomatch r

/-- A first-order homomorphism between relation algebras preserves their algebraic operations. -/
@[simps!]
def _root_.Cslib.RelationAlgebraHom.ofFirstOrderHom {A B : Type*}
    [RelationAlgebra A] [RelationAlgebra B] (f : A →[language] B) : RelationAlgebraHom A B :=
  .ofTarski f
    (fun x y => f.map_fun .sup ![x, y])
    (fun x => f.map_fun .compl ![x])
    (fun x y => f.map_fun .mul ![x, y])
    (f.map_fun .one ![])
    (fun x => f.map_fun .star ![x])

/-- The first-order sentences true in every representable relation algebra in `Type u`. -/
def representableTheory : language.Theory :=
  {φ | ∀ (α : Type u) [RelationAlgebra α], Representable α → α ⊨ φ}

/-- A theory is contained in `representableTheory` iff all representable algebras model it. -/
theorem subset_representableTheory_iff {T : language.Theory} :
    T ⊆ representableTheory.{u} ↔
      ∀ (α : Type u) [RelationAlgebra α], Representable α → α ⊨ T :=
  ⟨fun h α _ hr => (Theory.model_iff T).mpr fun _ hφ => h hφ α hr,
    fun h _ hφ α _ hr => (Theory.model_iff T).mp (h α hr) _ hφ⟩

/-- The relation algebra axioms hold in every representable relation algebra. -/
theorem theory_subset_representableTheory : theory ⊆ representableTheory.{u} :=
  subset_representableTheory_iff.mpr fun _ _ _ => inferInstance

/-- Every representable relation algebra models the common theory. -/
theorem Representable.model_representableTheory {α : Type u} [RelationAlgebra α]
    (h : Representable α) : α ⊨ representableTheory.{u} :=
  subset_representableTheory_iff.mp (Set.Subset.refl _) α h

/-- A structure embedding into a representable relation algebra models the common theory. -/
theorem representableTheory.model_of_embedding {M B : Type u} [language.Structure M]
    [RelationAlgebra B] (f : M ↪[language] B) (h : Representable B) :
    M ⊨ representableTheory.{u} := by
  obtain ⟨r, rfl⟩ := model_theory_iff.mp (Theory.IsUniversal.models_of_embedding f)
  exact (h.of_injective (.ofFirstOrderHom f.toHom) f.injective).model_representableTheory

end Cslib.RelationAlgebra
