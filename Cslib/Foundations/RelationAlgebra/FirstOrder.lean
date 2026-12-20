/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Cslib.Foundations.RelationAlgebra.Representation
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.ModelTheory.Semantics

/-!
# The first-order language of relation algebras

We use the signature from [Monk1964], p. 207. Equality belongs to the logic, and the
Boolean bounds are definable using identity and complement.

Relation algebra homomorphisms and equivalences preserve this signature. The
`StrongHomClass` instances let us use `HomClass.toHom` and `StrongHomClass.toEquiv`
to view them as first-order homomorphisms and isomorphisms.

For an embedding `f : M ↪[language] B`, the type synonym `Induced f` equips `M` with
the induced relation algebra. Its first-order structure agrees with the original one on
`M`, and `RelationAlgebraHom.ofEmbedding f` is the same map viewed as a homomorphism.

`representableTheory` consists of the sentences true in all representable relation
algebras in a fixed universe. A structure embedding into a representable relation
algebra models this theory because the induced algebra is itself representable.

## References

* [J. D. Monk, *On representable relation algebras*][Monk1964]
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

variable {M B : Type*} [s : language.Structure M] [RelationAlgebra B]

/-- The domain of `f` with its induced relation algebra structure. -/
@[implicit_reducible]
def Induced (_f : M ↪[language] B) := M

/-- Pull back a relation algebra along a first-order embedding. -/
instance ofEmbedding (f : M ↪[language] B) : RelationAlgebra (Induced f) :=
  let _ : Max M := ⟨fun x y => funMap (L := language) .sup ![x, y]⟩
  let _ : Compl M := ⟨fun x => funMap (L := language) .compl ![x]⟩
  let _ : Mul M := ⟨fun x y => funMap (L := language) .mul ![x, y]⟩
  let _ : One M := ⟨funMap (L := language) .one ![]⟩
  let _ : Star M := ⟨fun x => funMap (L := language) .star ![x]⟩
  f.injective.relationAlgebra (α := M) f
    (fun x y => f.map_fun .sup ![x, y])
    (fun x => f.map_fun .compl ![x])
    (fun x y => f.map_fun .mul ![x, y])
    (f.map_fun .one ![])
    (fun x => f.map_fun .star ![x])

/-- A first-order embedding is a homomorphism for the induced relation algebra structure. -/
@[simps!]
def _root_.Cslib.RelationAlgebraHom.ofEmbedding (f : M ↪[language] B) :
    RelationAlgebraHom (Induced f) B :=
  .ofTarski f
    (fun x y => f.map_fun .sup ![x, y])
    (fun x => f.map_fun .compl ![x])
    (fun x y => f.map_fun .mul ![x, y])
    (f.map_fun .one ![])
    (fun x => f.map_fun .star ![x])

/-- The induced relation algebra has the original first-order structure. -/
theorem instStructureLanguage_induced (f : M ↪[language] B) :
    instStructureLanguage (Induced f) = s := by
  apply Structure.ext
  · funext n a v
    apply f.injective
    exact (HomClass.map_fun (RelationAlgebraHom.ofEmbedding f) a v).trans (f.map_fun a v).symm
  · funext n r
    cases r

/-- The first-order sentences true in every representable relation algebra in `Type u`. -/
def representableTheory : language.Theory :=
  {φ | ∀ (α : Type u) [RelationAlgebra α], Representable α → α ⊨ φ}

/-- A theory is contained in `representableTheory` iff all representable algebras model it. -/
theorem subset_representableTheory_iff {T : language.Theory} :
    T ⊆ representableTheory.{u} ↔
      ∀ (α : Type u) [RelationAlgebra α], Representable α → α ⊨ T :=
  ⟨fun h α _ hr => (Theory.model_iff T).mpr fun _ hφ => h hφ α hr,
    fun h _ hφ α _ hr => (Theory.model_iff T).mp (h α hr) _ hφ⟩

/-- Every representable relation algebra models the common theory. -/
theorem Representable.model_representableTheory {α : Type u} [RelationAlgebra α]
    (h : Representable α) : α ⊨ representableTheory.{u} :=
  (Theory.model_iff _).mpr fun _ hφ => hφ α h

/-- A structure embedding into a representable relation algebra models the common theory. -/
theorem representableTheory.model_of_embedding {M B : Type u} [language.Structure M]
    [RelationAlgebra B] (f : M ↪[language] B) (h : Representable B) :
    M ⊨ representableTheory.{u} := by
  rw [← instStructureLanguage_induced f]
  exact (h.of_injective (RelationAlgebraHom.ofEmbedding f) f.injective).model_representableTheory

end Cslib.RelationAlgebra
