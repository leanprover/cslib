/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import Cslib.Logics.LinearLogic.CLL.PhaseSemantics.Basic
import Mathlib.Algebra.Group.Nat.Defs

open Cslib.Logic.CLL

-- With an empty distinguished subset the unit fact is all of ℕ, so it contains
-- the idempotent 0 as well as the multiplicative identity.
local instance : PhaseSpace ℕ where
  toCommMonoid := inferInstance
  bot := ∅

example : (0 : ℕ) ∈ PhaseSpace.I := by
  exact ⟨rfl, fun _ h => False.elim h⟩
