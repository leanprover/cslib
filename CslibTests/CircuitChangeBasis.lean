/-
Copyright (c) 2026 Patrick Scruggs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Patrick Scruggs
-/

import Cslib.Computability.Circuit.Boolean.ChangeBasis

/-!
# Comparing gate budgets for Boolean circuits

The same factor works for every member of a family, including circuits with shared outputs.
-/

namespace CslibTests.CircuitChangeBasis

open Cslib.Circuits Cslib.Circuits.Boolean

example : ∃ b : ℕ, ∀ {n m : ℕ} (f : (Fin n → Bool) → Fin m → Bool),
    complexity (fullInterpretation (k := 2)) f ≤ complexity interpretation f ∧
      complexity interpretation f ≤ b * complexity (fullInterpretation (k := 2)) f := by
  obtain ⟨b, h⟩ := exists_complexity_le_mul_fullInterpretation
  exact ⟨b, fun f => ⟨complexity_fullInterpretation_le f, h f⟩⟩

end CslibTests.CircuitChangeBasis
