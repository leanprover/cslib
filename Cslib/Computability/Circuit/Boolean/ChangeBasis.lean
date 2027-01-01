/-
Copyright (c) 2026 Patrick Scruggs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Patrick Scruggs
-/
module

public import Cslib.Computability.Circuit.Boolean.Complexity
public import Cslib.Computability.Circuit.Full
import Cslib.Computability.Circuit.ChangeBasis
import Cslib.Computability.Circuit.Finite

/-!
# De Morgan and full binary circuit complexity

Each De Morgan gate has a one-gate implementation in the full binary basis.
In the other direction, a single bound covers the De Morgan complexity of all
binary truth tables and constants.
-/

public section

namespace Cslib.Circuits.Boolean

/-- A full binary circuit can match the minimum De Morgan gate count or use fewer gates. -/
theorem complexity_fullInterpretation_le {n m : ℕ} (f : (Fin n → Bool) → Fin m → Bool) :
    complexity (fullInterpretation (k := 2)) f ≤ complexity interpretation f := by
  have h := fullInterpretation_simulatesWithCost (k := 2) interpretation
    (fun op => by cases op <;> decide +revert)
  simpa only [one_mul] using h.complexity_le f

/-- One constant bounds De Morgan complexity by full binary complexity for all arities. -/
theorem exists_complexity_le_mul_fullInterpretation :
    ∃ b : ℕ, ∀ {n m : ℕ} (f : (Fin n → Bool) → Fin m → Bool),
      complexity interpretation f ≤ b * complexity (fullInterpretation (k := 2)) f :=
  exists_complexity_le_mul (fullInterpretation (k := 2)) interpretation

end Cslib.Circuits.Boolean
