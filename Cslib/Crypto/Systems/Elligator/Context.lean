/-
Copyright (c) 2026 Chris Anto Fröschl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Anto Fröschl
-/
module

public import Cslib.Init
public import Mathlib.Algebra.Field.Defs
public import Mathlib.FieldTheory.Finite.Basic
public import Cslib.Crypto.Systems.Elligator.FiniteFieldBasic

/-!
# Bundled data and hypotheses for Elligator

Almost every statement of the Elligator 1 development repeats the same variables and the same
standing hypotheses: a finite field `F` whose cardinality `q` satisfies `q % 4 = 3`, and a curve
parameter `s`, sometimes with `s ≠ 0`, sometimes with `(s ^ 2 - 2) * (s ^ 2 + 2) ≠ 0`.

This file provides two independent mechanisms for getting rid of this repetition:

1. The variables are bundled into `structure`s carrying data only, such as `ParamData`. This is
   what makes dot notation such as `D.c`, `D.r`, `D.d` available.
2. The hypotheses are unbundled into one `class` per hypothesis (`IsNonzeroParam`,
   `IsRegularParam`, and the conditions on `q` such as `IsCardThreeModFour` from
   `Cslib.Crypto.Systems.Elligator.FiniteFieldBasic`), which a statement lists individually and
   which are found by instance resolution instead of being passed by hand.
-/

@[expose] public section

namespace Cslib.Crypto.Systems.Elligator

/-- The curve parameter `s` is nonzero. -/
class IsNonzeroParam {F : Type*} [Field F] (s : F) : Prop where
  /-- The parameter `s` is nonzero. -/
  s_ne_zero : s ≠ 0

/-- The curve parameter `s` satisfies `s ^ 2 ≠ ± 2`. -/
class IsRegularParam {F : Type*} [Field F] (s : F) : Prop where
  /-- The parameter `s` satisfies `(s ^ 2 - 2) * (s ^ 2 + 2) ≠ 0`. -/
  s_sq_ne_pm_two : (s ^ 2 - 2) * (s ^ 2 + 2) ≠ 0

export IsNonzeroParam (s_ne_zero)
export IsRegularParam (s_sq_ne_pm_two)

/-- The curve parameter `s` of Theorem 1, bundled.

No hypotheses: the quantities `c`, `r`, `d` and the curve `E` are defined for every `s`. -/
structure ParamData (F : Type*) [Field F] where
  /-- The Elligator 1 curve parameter. -/
  s : F

end Cslib.Crypto.Systems.Elligator
