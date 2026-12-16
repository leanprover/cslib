/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Cslib.Foundations.RelationAlgebra.Representation
public import Mathlib.ModelTheory.Semantics

/-!
# Monk's theorem on representable relation algebras

We use Monk's first-order language and take the relation algebra axioms as given.
The proposed axioms for representability may be arbitrary first-order sentences.

## References

* [J. D. Monk, *On representable relation algebras*][Monk1964], Theorem 2, p. 208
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
instance (α : Type*) [RelationAlgebra α] : language.Structure α where
  funMap
  | .sup, v => v 0 ⊔ v 1
  | .inf, v => v 0 ⊓ v 1
  | .compl, v => (v 0)ᶜ
  | .mul, v => v 0 * v 1
  | .star, v => star (v 0)
  | .one, _ => 1

/-- Monk's theorem. No finite first-order theory characterizes representability among
relation algebras. -/
proof_wanted representable_not_finitely_axiomatizable :
    ¬ ∃ T : language.Theory, T.Finite ∧ ∀ (α : Type u) [RelationAlgebra α], α ⊨ T ↔ Representable α

end Cslib.RelationAlgebra
