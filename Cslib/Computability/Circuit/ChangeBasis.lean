/-
Copyright (c) 2026 Patrick Scruggs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Patrick Scruggs
-/
module

public import Cslib.Computability.Circuit.Simulation
import Mathlib.Data.Fintype.Order

/-!
# Circuit complexity under a change of basis

Simulating a minimum circuit replaces each gate once, even when several outputs share
that gate. For complete bases on the same carrier, finiteness of the source signature
gives a single factor that bounds the increase in complexity at every input and output arity.
-/

public section

namespace Cslib.Circuits

universe v w u

variable {σ : Signature.{v}} {τ : Signature.{w}} {U : Type u}

/-- A simulation using at most `b` gates per source operation increases the minimum
gate count by at most a factor of `b`. -/
theorem Interpretation.SimulatesWithCost.complexity_le {I : Interpretation σ U}
    {J : Interpretation τ U} [I.IsComplete] [J.IsComplete] {b n m : ℕ}
    (h : J.SimulatesWithCost I (fun _ => b)) (f : (Fin n → U) → Fin m → U) :
    complexity J f ≤ b * complexity I f := by
  obtain ⟨c, hc, hsize⟩ := exists_computes_size_eq_complexity (I := I) (f := f)
  obtain ⟨d, hd, hcost⟩ := c.exists_simulation_le h
  rw [← hsize]
  exact (complexity_le_of_computes d fun x => (congrFun hd x).trans (hc x)).trans hcost

/-- When the source signature is finite, the simulation factor depends only on the bases. -/
theorem exists_complexity_le_mul (I : Interpretation σ U) (J : Interpretation τ U)
    [I.IsComplete] [J.IsComplete] [Finite σ.Op] :
    ∃ b : ℕ, ∀ {n m : ℕ} (f : (Fin n → U) → Fin m → U),
      complexity J f ≤ b * complexity I f := by
  obtain ⟨cost, h⟩ := Interpretation.IsComplete.simulates (J := J) I
  obtain ⟨b, hb⟩ := Finite.exists_le cost
  have hsim : J.SimulatesWithCost I (fun _ => b) := by
    intro op
    obtain ⟨c, hc, hs⟩ := h op
    exact ⟨c, hc, hs.trans (hb op)⟩
  exact ⟨b, fun f => hsim.complexity_le f⟩

end Cslib.Circuits
