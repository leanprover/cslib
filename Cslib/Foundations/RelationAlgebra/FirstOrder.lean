/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Cslib.Foundations.RelationAlgebra.Hom
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.ModelTheory.Basic

/-!
# The first-order language of relation algebras

We use the signature from [Monk1964], p. 207. Equality belongs to the logic, and the
Boolean bounds are definable using identity and complement. A first-order structure
embedding into a relation algebra inherits a compatible relation algebra structure.

## References

* [J. D. Monk, *On representable relation algebras*][Monk1964]
-/

@[expose] public section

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

/-- An embedding in the first-order language induces a relation algebra structure on
the source. All six interpretations agree, and the same function is a homomorphism. -/
theorem exists_relationAlgebra_of_embedding {M B : Type*} [s : language.Structure M]
    [RelationAlgebra B] (f : M ↪[language] B) :
    ∃ _ : RelationAlgebra M, s = instStructureLanguage M ∧
      ∃ g : RelationAlgebraHom M B, ⇑g = ⇑f := by
  let _ : Max M := ⟨fun x y => funMap (L := language) .sup ![x, y]⟩
  let _ : Compl M := ⟨fun x => funMap (L := language) .compl ![x]⟩
  let _ : Mul M := ⟨fun x y => funMap (L := language) .mul ![x, y]⟩
  let _ : One M := ⟨funMap (L := language) .one ![]⟩
  let _ : Star M := ⟨fun x => funMap (L := language) .star ![x]⟩
  have hs (x y : M) : f (x ⊔ y) = f x ⊔ f y := f.map_fun .sup ![x, y]
  have hc (x : M) : f xᶜ = (f x)ᶜ := f.map_fun .compl ![x]
  have hm (x y : M) : f (x * y) = f x * f y := f.map_fun .mul ![x, y]
  have ho : f 1 = 1 := f.map_fun .one ![]
  have ht (x : M) : f (star x) = star (f x) := f.map_fun .star ![x]
  let _ : RelationAlgebra M := by
    apply ofTarski
    all_goals
      intros
      apply f.injective
      simp only [hs, hc, hm, ho, ht]
    · exact sup_comm ..
    · exact sup_assoc ..
    · simp only [compl_sup, compl_compl, ← inf_sup_left, compl_sup_eq_top, inf_top_eq]
    · exact mul_assoc ..
    · exact mul_one _
    · exact star_star _
    · exact star_mul ..
    · exact sup_mul ..
    · exact star_sup ..
    · exact sup_eq_right.mpr (tarski ..)
  have hi (x y : M) : f (x ⊓ y) = f x ⊓ f y := by
    apply compl_injective
    rw [← hc, compl_inf, hs, hc, hc, compl_inf]
  have htop : f ⊤ = ⊤ := by
    rw [← sup_compl_eq_top (x := (1 : M)), hs, hc, sup_compl_eq_top]
  let g : RelationAlgebraHom M B :=
    { toFun := f
      map_sup' := hs
      map_inf' := hi
      map_top' := htop
      map_bot' := by rw [← compl_top, hc, htop, compl_top]
      map_mul' := hm
      map_star' := ht
      map_one' := ho }
  refine ⟨inferInstance, ?_, g, rfl⟩
  apply Structure.ext
  · funext n a v
    apply f.injective
    rw [f.map_fun]
    cases a <;> simp only [funMap, Function.comp_apply, hs, hi, hc, hm, ht, ho]
  · funext n r
    cases r

end Cslib.RelationAlgebra
