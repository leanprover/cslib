/-
Copyright (c) 2026 Patrick Scruggs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Patrick Scruggs
-/

import Cslib.Computability.Circuit.Boolean.ExactSize

/-!
# Exact De Morgan circuit sizes

Realize a prescribed gate count by a circuit and compare it with every competing circuit.
The finite examples cover size zero and an upper endpoint larger than the input count.
-/

namespace CslibTests.ExactSize

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Circuits.Boolean.ExactSize

example {p n s : ℕ} (hp : 5 ≤ p) (hn : 3 * p + 1 ≤ n) (hs : s ≤ 2 ^ p / (4 * p)) :
    ∃ (f : BooleanFunction n) (c : Circuit signature n 1),
      c.Computes interpretation (single f) ∧ c.size = s ∧
        ∀ d : Circuit signature n 1, d.Computes interpretation (single f) → s ≤ d.size := by
  obtain ⟨f, hf⟩ := interval hp hn hs
  obtain ⟨c, hc, hsize⟩ := exists_computes_size_eq_complexity
    (I := interpretation) (f := single f)
  exact ⟨f, c, hc, hsize.trans hf, le_complexity_iff.mp hf.ge⟩

-- A zero-gate example at the smallest allowed parameter.
example : ∃ f : BooleanFunction 16, complexity interpretation (single f) = 0 :=
  interval (p := 5) (by decide) (by decide) (by decide)

-- The upper endpoint can exceed the input count.
example : ∃ f : BooleanFunction 37, complexity interpretation (single f) = 85 :=
  interval (p := 12) (by decide) (by decide) (by decide)

end CslibTests.ExactSize
