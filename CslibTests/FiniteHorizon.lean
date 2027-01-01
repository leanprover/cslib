/-
Copyright (c) 2027 Patrick Scruggs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Patrick Scruggs
-/

import Cslib.Algorithms.Lean.FiniteHorizon

/-!
# Tests for finite-horizon planning

Try to reach a goal within two rounds. The first player selects an action and the responder
sees it. A matching reply allows a fair attempt, and any other reply concedes the goal.
-/

namespace FiniteHorizonTests

open Cslib.Planning

private def race : Game Bool Bool Bool where
  moves _ := ⟨[false, true], by decide⟩
  replies _ _ := ⟨[true, false], by decide⟩
  step done a b :=
    if done || a != b then .certain true
    else .mix (1 / 2) (.certain true) (.certain false) (by decide +kernel) (by decide +kernel)
  reward done := if done then 1 else 0

example : race.value 0 false = 0 := by decide +kernel

example : race.value 1 false = 1 / 2 := by decide +kernel

example : race.value 2 false = 3 / 4 := by decide +kernel

-- Both moves are equally good. The algorithm chooses the first and the defense matches it.
example : (race.choose race.reward false).val = false ∧
    (race.counter race.reward false false).val = false ∧
    (race.counter race.reward false true).val = true := by
  decide +kernel

-- The computed threshold applies even to randomized policies that see the entire history.
example (c : ℚ) :
    (∃ π : race.Policy, ∀ ρ : race.Response, c ≤ race.play π ρ 2 [] false) ↔ c ≤ 3 / 4 := by
  rw [race.can_force_iff, show race.value 2 false = 3 / 4 by decide +kernel]

end FiniteHorizonTests
