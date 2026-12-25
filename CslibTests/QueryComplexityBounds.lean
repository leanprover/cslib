/-
Copyright (c) 2026 Coleman Maher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Coleman Maher
-/

import Cslib.Computability.QueryComplexity.Bounds
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! # Tests for decision tree complexity and polynomial query complexity bounds -/

namespace CslibTests.QueryComplexityBounds

open Cslib Cslib.BitString Cslib.QueryComplexity

/-- `AND` of `n` bits: true iff every bit is `true`. -/
def andN (n : ℕ) : BooleanFunction n := fun x => ∀ i, x i = true

/-- `OR` of `n` bits: true iff some bit is `true`. -/
def orN (n : ℕ) : BooleanFunction n := fun x => ∃ i, x i = true

/-- `MAJ₃`: majority of three bits. -/
def maj3 : BooleanFunction 3 := fun x => (x 0 && x 1) || (x 1 && x 2) || (x 0 && x 2)

/-- `AND` on `n` bits has a unique `true` input, so it is evasive (`D(AND_n) = n`) for every `n`. -/
example (n : ℕ) : IsEvasive (andN n) := by
  apply isEvasive_of_odd_card_true
  have hsing : (Finset.univ.filter fun x : BitString n => andN n x = true) = {fun _ => true} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, andN,
      decide_eq_true_eq]
    constructor
    · intro h; funext i; exact h i
    · rintro rfl _; rfl
  rw [hsing, Finset.card_singleton]
  exact odd_one

/-- `OR` on `n` bits has a unique `false` input, so it is evasive (`D(OR_n) = n`) for every `n`. -/
example (n : ℕ) : IsEvasive (orN n) := by
  apply isEvasive_of_odd_card_false
  have hsing : (Finset.univ.filter fun x : BitString n => orN n x = false) = {fun _ => false} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, orN,
      decide_eq_false_iff_not, not_exists]
    constructor
    · intro h
      funext i
      cases hx : x i
      · rfl
      · exact (h i hx).elim
    · rintro rfl i hi
      exact Bool.false_ne_true hi
  rw [hsing, Finset.card_singleton]
  exact odd_one

/-- `MAJ₃` is monotone, so Nisan's monotone theorem gives `bs(maj3) = s(maj3)`. -/
example : blockSensitivity maj3 = sensitivity maj3 := by
  apply blockSensitivity_eq_sensitivity_of_monotone
  intro x y hxy
  have h0 := hxy 0; have h1 := hxy 1; have h2 := hxy 2
  unfold maj3
  cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2 <;>
    cases hy0 : y 0 <;> cases hy1 : y 1 <;> cases hy2 : y 2 <;> simp_all

/-- Explicit depth-3 decision tree computing `MAJ₃`. -/
def maj3Tree : DecisionTree 3 :=
  .branch 0
    (.branch 1 (.leaf false) (.branch 2 (.leaf false) (.leaf true)))
    (.branch 1 (.branch 2 (.leaf false) (.leaf true)) (.leaf true))

example : maj3Tree.Computes maj3 := by
  intro x
  unfold maj3Tree maj3
  cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2 <;> simp [hx0, hx1, hx2]

/-- `MAJ₃` strictly separates certificate complexity (`C = 2`) from decision tree complexity
(`D = 3`). -/
example : certificateComplexity maj3 = 2 ∧ decisionTreeComplexity maj3 = 3 := by
  refine ⟨by decide, le_antisymm (decisionTreeComplexity_le_card maj3) ?_⟩
  refine le_decisionTreeComplexity fun T hT => ?_
  by_contra hlt
  have hd : T.depth ≤ 2 := by omega
  have hcontra {x y : BitString 3} (heq : T.eval x = T.eval y)
      (hx : maj3 x = false) (hy : maj3 y = true) : False := by
    rw [hT x, hT y, hx, hy] at heq
    exact Bool.false_ne_true heq
  cases T with
  | leaf b =>
    exact hcontra (x := ![false, false, false]) (y := ![true, true, true]) rfl rfl rfl
  | branch i lo hi =>
    have hlo : lo.depth ≤ 1 := by simp at hd; omega
    fin_cases i
    · cases lo with
      | leaf b =>
        exact hcontra (x := ![false, false, false]) (y := ![false, true, true]) rfl rfl rfl
      | branch j lo' hi' =>
        have hlo' : lo'.depth = 0 := by simp at hlo; omega
        have hhi' : hi'.depth = 0 := by simp at hlo; omega
        cases hi' with
        | branch _ _ _ => simp at hhi'
        | leaf b =>
          fin_cases j
          · cases lo' with
            | branch _ _ _ => simp at hlo'
            | leaf b' =>
              exact hcontra (x := ![false, false, false]) (y := ![false, true, true]) rfl rfl rfl
          · exact hcontra (x := ![false, true, false]) (y := ![false, true, true]) rfl rfl rfl
          · exact hcontra (x := ![false, false, true]) (y := ![false, true, true]) rfl rfl rfl
    · cases lo with
      | leaf b =>
        exact hcontra (x := ![false, false, false]) (y := ![true, false, true]) rfl rfl rfl
      | branch j lo' hi' =>
        have hlo' : lo'.depth = 0 := by simp at hlo; omega
        have hhi' : hi'.depth = 0 := by simp at hlo; omega
        cases hi' with
        | branch _ _ _ => simp at hhi'
        | leaf b =>
          fin_cases j
          · exact hcontra (x := ![true, false, false]) (y := ![true, false, true]) rfl rfl rfl
          · cases lo' with
            | branch _ _ _ => simp at hlo'
            | leaf b' =>
              exact hcontra (x := ![false, false, false]) (y := ![true, false, true]) rfl rfl rfl
          · exact hcontra (x := ![false, false, true]) (y := ![true, false, true]) rfl rfl rfl
    · cases lo with
      | leaf b =>
        exact hcontra (x := ![false, false, false]) (y := ![true, true, false]) rfl rfl rfl
      | branch j lo' hi' =>
        have hlo' : lo'.depth = 0 := by simp at hlo; omega
        have hhi' : hi'.depth = 0 := by simp at hlo; omega
        cases hi' with
        | branch _ _ _ => simp at hhi'
        | leaf b =>
          fin_cases j
          · exact hcontra (x := ![true, false, false]) (y := ![true, true, false]) rfl rfl rfl
          · exact hcontra (x := ![false, true, false]) (y := ![true, true, false]) rfl rfl rfl
          · cases lo' with
            | branch _ _ _ => simp at hlo'
            | leaf b' =>
              exact hcontra (x := ![false, false, false]) (y := ![true, true, false]) rfl rfl rfl

/-- Constant functions have decision tree complexity `0`. -/
example (n : ℕ) (b : Bool) : decisionTreeComplexity (fun _ : BitString n => b) = 0 :=
  (decisionTreeComplexity_eq_zero_iff _).mpr ⟨b, fun _ => rfl⟩

/-- Instantiations of the general polynomial bounds on any `f : BooleanFunction n`. -/
example {n : ℕ} (f : BooleanFunction n) :
    sensitivity f ≤ blockSensitivity f ∧
    blockSensitivity f ≤ certificateComplexity f ∧
    certificateComplexity f ≤ decisionTreeComplexity f ∧
    decisionTreeComplexity f ≤ certificateComplexity f * blockSensitivity f ∧
    certificateComplexity f ≤ sensitivity f * blockSensitivity f ∧
    decisionTreeComplexity f ≤ blockSensitivity f ^ 3 :=
  ⟨sensitivity_le_blockSensitivity f,
   blockSensitivity_le_certificateComplexity f,
   certificateComplexity_le_decisionTreeComplexity f,
   decisionTreeComplexity_le_certificateComplexity_mul_blockSensitivity f,
   certificateComplexity_le_sensitivity_mul_blockSensitivity f,
   decisionTreeComplexity_le_blockSensitivity_cube f⟩

end CslibTests.QueryComplexityBounds
