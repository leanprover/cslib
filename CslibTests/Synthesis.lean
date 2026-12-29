/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import Cslib.Computability.Circuit.Complexity
import Cslib.Computability.Circuit.Full.Aggregation
import Mathlib.Data.Fintype.Card

/-!
# Generic synthesis tests

These examples use arbitrary carriers and an infinite arithmetic signature with unbounded
arities. They exercise shared outputs, ordered and unordered folds, empty constructions, and
complexity bounds over a basis that is not known to be complete.
-/

namespace CslibTests.Synthesis

open Cslib.Circuits

universe v u

example {σ : Signature.{v}} {U : Type u} (I : Interpretation σ U) {n : ℕ} (i : Fin n) :
    ∃ c : Circuit σ n 1, c.Computes I (single fun x => x i) ∧ c.size ≤ 0 := by
  have h : Synthesis I (inputs n) {fun x => x i} 0 :=
    Synthesis.of_mem ⟨i, rfl⟩
  exact h.exists_circuit

example {σ : Signature.{v}} {U : Type u} (I : Interpretation σ U) {n : ℕ} (i : Fin n) :
    ecomplexity I (single fun x => x i) = 0 := by
  have h : Synthesis I (inputs n) {fun x => x i} 0 :=
    Synthesis.of_subset (Set.singleton_subset_iff.mpr ⟨i, rfl⟩)
  simpa using h.ecomplexity_le

example {σ : Signature.{v}} {U : Type u} (I : Interpretation σ U) :
    ∃ c : Circuit σ 0 0, c.Computes I (fun _ j => Fin.elim0 j) ∧ c.size ≤ 0 := by
  have h : Synthesis I (inputs 0) (Set.range fun (j : Fin 0) (_ : Fin 0 → U) => Fin.elim0 j)
      0 := Synthesis.of_subset (by rintro _ ⟨j, rfl⟩; exact Fin.elim0 j)
  exact h.exists_circuit_outputs

inductive Op where
  | const (value : ℕ)
  | add
  | mul
  | sub
  | total (arity : ℕ)

abbrev signature : Signature where
  Op := Op
  Arity
    | .const _ => 0
    | .add | .mul | .sub => 2
    | .total k => k

def interpretation : Interpretation signature ℕ
  | .const value, _ => value
  | .add, x => x 0 + x 1
  | .mul, x => x 0 * x 1
  | .sub, x => x 0 - x 1
  | .total _, x => ∑ i, x i

private theorem projection {n : ℕ} (i : Fin n) :
    Synthesis interpretation (inputs n) {fun x => x i} 0 :=
  Synthesis.of_mem ⟨i, rfl⟩

private theorem add_available {n : ℕ} (f g : (Fin n → ℕ) → ℕ) :
    Synthesis interpretation {f, g} {fun x => f x + g x} 1 := by
  exact Synthesis.binary (I := interpretation)
    (Synthesis.of_mem (by simp)) (Synthesis.of_mem (by simp)) .add

private theorem sub_available {n : ℕ} (f g : (Fin n → ℕ) → ℕ) :
    Synthesis interpretation {f, g} {fun x => f x - g x} 1 := by
  exact Synthesis.binary (I := interpretation)
    (Synthesis.of_mem (by simp)) (Synthesis.of_mem (by simp)) .sub

example (value : ℕ) :
    ∃ c : Circuit signature 0 1, c.Computes interpretation (fun _ _ => value) ∧ c.size ≤ 1 :=
  (Synthesis.nullary (I := interpretation) (s := inputs 0) (.const value) rfl).exists_circuit

example (n : ℕ) :
    ∃ c : Circuit signature n 1,
      c.Computes interpretation (single fun x => ∑ i, x i) ∧ c.size ≤ 1 := by
  have h := Synthesis.gate_of_syntheses (I := interpretation) (.total n)
    (fun i x => x i) (fun _ => 0) projection
  simpa [interpretation] using h.exists_circuit

private def product (x : Fin 2 → ℕ) : ℕ := x 0 * x 1

private def sharedOutputs (i : Fin 3) (x : Fin 2 → ℕ) : ℕ :=
  if i = 1 then product x + x 0 else product x

-- The product is computed once, used by the sum, and selected twice as an output.
example : ∃ c : Circuit signature 2 3,
    c.Computes interpretation (fun x j => sharedOutputs j x) ∧ c.size ≤ 2 := by
  have hproduct : Synthesis interpretation (inputs 2) {product} 1 :=
    Synthesis.gate (I := interpretation) .mul (fun i x => x i) (fun i => ⟨i, rfl⟩)
  have hsum : Synthesis interpretation (inputs 2 ∪ {product}) {fun x => product x + x 0} 1 := by
    exact Synthesis.binary (I := interpretation) (s := inputs 2 ∪ {product})
      (Synthesis.of_mem (Set.mem_union_right _ (Set.mem_singleton_self product)))
      (Synthesis.of_mem (Set.mem_union_left _ ⟨0, rfl⟩)) .add
  have h := hproduct.comp hsum
  have hout : Synthesis interpretation (inputs 2) (Set.range sharedOutputs) 2 :=
    h.mono Set.Subset.rfl (by rintro _ ⟨i, rfl⟩; unfold sharedOutputs; split <;> simp) le_rfl
  exact hout.exists_circuit_outputs

-- Subtraction is neither commutative nor associative; the list determines the order.
example : ∃ c : Circuit signature 2 1,
    c.Computes interpretation (single fun x => x 0 - (x 1 - x 0)) ∧ c.size ≤ 2 := by
  have h := Synthesis.foldr (I := interpretation) (· - ·) 1 sub_available
    ([0, 1] : List (Fin 2)) (projection 0) (fun i _ => projection i)
  simpa using h.exists_circuit

-- A finite-set fold may start from an available, nonconstant seed.
example : ∃ c : Circuit signature 2 1,
    c.Computes interpretation
      (single fun x => Finset.univ.fold (· + ·) (x 0) (fun i : Fin 2 => x i)) ∧ c.size ≤ 2 := by
  have h := Synthesis.finset_fold (I := interpretation) (· + ·) 1 add_available
    (Finset.univ : Finset (Fin 2)) (projection 0) (fun i _ => projection i)
  simpa using h.exists_circuit

example : ∃ c : Circuit signature 1 1,
    c.Computes interpretation (single fun x => x 0) ∧ c.size ≤ 0 := by
  have h := Synthesis.finset_fold (I := interpretation) (· + ·) 1 add_available
    (∅ : Finset (Fin 1)) (projection 0) (fun i _ => projection i)
  simpa using h.exists_circuit

-- Upper bounds on `ecomplexity` need no completeness: the circuit witnesses finiteness.
example : ecomplexity interpretation (single fun x : Fin 2 → ℕ => x 0 + x 1) ≤ 1 := by
  have h := Synthesis.gate (I := interpretation) (s := inputs 2) .add
    (fun i x => x i) (fun i => ⟨i, rfl⟩)
  simpa [interpretation] using h.ecomplexity_le

-- Full-basis aggregation: one 4-ary gate folds three inputs into `x 0` with a non-associative op.
example : ∃ c : Circuit (fullSignature (k := 4) (Carrier := ℕ)) 4 1,
    c.Computes (fullInterpretation (k := 4))
      (single fun x => (((x 0 - x 1) - x 2) - x 3)) ∧ c.size ≤ 1 := by
  have h := Synthesis.full_foldl_one (U := ℕ) (k := 4) (s := inputs 4) (· - ·)
    [fun x => x 1, fun x => x 2, fun x => x 3] (fun x => x 0)
    ⟨0, rfl⟩ (by simp [inputs]) (by decide)
  exact h.exists_circuit

-- Full-basis left fold over 5 inputs into `x 0` with arity 4 uses `5 ⌈/⌉ 3 = 2` gates.
example : ∃ c : Circuit (fullSignature (k := 4) (Carrier := ℕ)) 6 1,
    c.Computes (fullInterpretation (k := 4))
      (single fun x => (((((x 0 - x 1) - x 2) - x 3) - x 4) - x 5)) ∧ c.size ≤ 2 := by
  let fs : List ((Fin 6 → ℕ) → ℕ) :=
    [fun x => x 1, fun x => x 2, fun x => x 3, fun x => x 4, fun x => x 5]
  have h := Synthesis.full_foldl (k := 4) (s := inputs 6) (by decide) (· - ·)
    fs (fun x => x 0) ⟨0, rfl⟩ (by simp [fs, inputs])
  have h2 : fs.length ⌈/⌉ (4 - 1) ≤ 2 :=
    (ceilDiv_le_iff_le_smul (by decide)).mpr (by decide)
  exact (h.mono Set.Subset.rfl Set.Subset.rfl h2).exists_circuit

-- Empty fold works for any arity, including `k = 0`.
example : ∃ c : Circuit (fullSignature (k := 0) (Carrier := ℕ)) 1 1,
    c.Computes (fullInterpretation (k := 0)) (single fun x => x 0) ∧ c.size ≤ 0 := by
  have h := Synthesis.full_foldl_of_length_le (U := ℕ) (k := 0) (b := 0) (s := inputs 1)
    (· + ·) [] (fun x => x 0) ⟨0, rfl⟩ (by simp) (by simp)
  exact h.exists_circuit

-- Singleton product in the full basis costs zero gates.
example : ∃ c : Circuit (fullSignature (k := 2) (Carrier := ℕ)) 1 1,
    c.Computes (fullInterpretation (k := 2)) (single fun x => x 0) ∧ c.size ≤ 0 := by
  have h := Synthesis.full_prod (U := ℕ) (k := 2) (s := inputs 1) (by decide)
    [fun x => x 0] (by simp) (by simp [inputs])
  simpa using h.exists_circuit

-- Sum of 5 inputs with arity 4 uses `(5 - 1) ⌈/⌉ (4 - 1) = 2` gates.
example : ∃ c : Circuit (fullSignature (k := 4) (Carrier := ℕ)) 5 1,
    c.Computes (fullInterpretation (k := 4))
      (single fun x => x 0 + (x 1 + (x 2 + (x 3 + x 4)))) ∧ c.size ≤ 2 := by
  let fs : List ((Fin 5 → ℕ) → ℕ) :=
    [fun x => x 0, fun x => x 1, fun x => x 2, fun x => x 3, fun x => x 4]
  have h := Synthesis.full_sum (k := 4) (s := inputs 5) (by decide)
    fs (by simp [fs]) (by simp [fs, inputs])
  have h2 : (fs.length - 1) ⌈/⌉ (4 - 1) ≤ 2 :=
    (ceilDiv_le_iff_le_smul (by decide)).mpr (by decide)
  simpa [fs, add_zero] using (h.mono Set.Subset.rfl Set.Subset.rfl h2).exists_circuit

end CslibTests.Synthesis
