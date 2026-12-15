/-
Copyright (c) 2026 Chris Anto Fröschl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Anto Fröschl, Matthias Güdemann
-/
module

public import Cslib.Init
public import Mathlib.Algebra.Field.Defs
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Hypotheses on the base field

Elligator works over a finite field `F` with `q` elements. The paper [Bernstein2013a] assumes
`q` to be a prime power. In Lean this needs no hypothesis, since the cardinality of a finite field
is always a prime power (`FiniteField.isPrimePow_card`).

The conditions on `q` that the paper does impose are classes, found by instance resolution:
`IsOddCard` (Elligator 2) and `IsCardThreeModFour` (Elligator 1).

## Main results

* `ringChar_ne_two`: a finite field of odd cardinality does not have characteristic `2`.
* `NeZero (2 : F)` and `NeZero (4 : F)` for odd `q`, so Mathlib's `two_ne_zero` and
  `four_ne_zero` apply.
* `not_isSquare_neg_one`: `-1` is not a square when `q % 4 = 3`.

## References

See [Bernstein2013a], Sections 3.1 and 5.1.
-/

@[expose] public section

namespace Cslib.Crypto.Systems.Elligator

/-- The base field has cardinality `q ≡ 3 (mod 4)`, the standing hypothesis of Elligator 1. -/
class IsCardThreeModFour (F : Type*) [Fintype F] : Prop where
  /-- The cardinality of `F` is congruent to `3` modulo `4`. -/
  card_mod_four : Fintype.card F % 4 = 3

/-- The base field has odd cardinality, i.e. odd characteristic.

This is the standing hypothesis of [Bernstein2013a], Section 5: Elligator 2 works over every
finite field of odd characteristic and does not require `q % 4 = 3`. -/
class IsOddCard (F : Type*) [Fintype F] : Prop where
  /-- The cardinality of `F` is odd. -/
  card_odd : Fintype.card F % 2 = 1

export IsCardThreeModFour (card_mod_four)
export IsOddCard (card_odd)

/-- A field with `q ≡ 3 (mod 4)` has odd cardinality. -/
instance IsCardThreeModFour.toIsOddCard
    (F : Type*) [Fintype F] [IsCardThreeModFour F] : IsOddCard F :=
  ⟨by have := card_mod_four (F := F); omega⟩

namespace FiniteFieldBasic

variable {F : Type*} [Field F] [Fintype F]

/-- A finite field of odd cardinality does not have characteristic `2`. -/
lemma ringChar_ne_two [IsOddCard F] : ringChar F ≠ 2 := by
  have := card_odd (F := F)
  grind [FiniteField.even_card_iff_char_two]

instance [IsOddCard F] : NeZero (2 : F) := ⟨Ring.two_ne_zero ringChar_ne_two⟩

instance [IsOddCard F] : NeZero (4 : F) :=
  ⟨by simpa [show (4 : F) = 2 * 2 by norm_num] using (two_ne_zero : (2 : F) ≠ 0)⟩

/-- `-1` is not a square in a finite field with `q ≡ 3 (mod 4)`. -/
lemma not_isSquare_neg_one [IsCardThreeModFour F] : ¬IsSquare (-1 : F) :=
  fun h => FiniteField.isSquare_neg_one_iff.mp h card_mod_four

end FiniteFieldBasic

end Cslib.Crypto.Systems.Elligator
