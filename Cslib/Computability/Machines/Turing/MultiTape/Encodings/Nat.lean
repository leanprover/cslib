/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module

public import Cslib.Computability.Machines.Turing.MultiTape.Combinators.AlmostConstant
public import Cslib.Computability.Machines.Turing.MultiTape.Encodings.Basic
public import Cslib.Computability.Machines.Turing.MultiTape.Encodings.HeadCases
import Mathlib.Tactic.DeriveFintype

/-!
# Complexity of basic operations on natural numbers

Relative to the binary encoding `Cslib.Encoding.encNat`, which has the least significant bit
first, the successor, the predecessor, halving and the parity are computable in linear time and
zero space. The successor and the predecessor are computed by subsequential transducers, since
the carry and the borrow run in reading order.

A borrow that reaches the most significant bit turns it into a leading zero, which has to be
dropped. The transducer for the predecessor therefore delays the bit that ends the borrow by one
symbol, and drops it at the end of the input.

## Main definitions

* `Cslib.Encoding.bitsSucc`: the successor on binary words.
* `Cslib.Encoding.bitsPred`: the predecessor on binary words.

## Main results

* `Cslib.Encoding.bitsSucc_encNat`, `Cslib.Encoding.bitsPred_encNat`: these are the successor and
  the predecessor on codes of natural numbers.
* `Turing.MultiTapeTM.computableInTimeAndSpace_nat_succ`: the successor.
* `Turing.MultiTapeTM.computableInTimeAndSpace_nat_pred`: the predecessor.
* `Turing.MultiTapeTM.computableInTimeAndSpace_nat_div_two`: halving.
* `Turing.MultiTapeTM.computableInTimeAndSpace_nat_bodd`: the parity.
* `Turing.MultiTapeTM.computableInTimeAndSpace_nat_decide_eq_zero`: the test for zero.
-/

public section

namespace Cslib.Encoding

/-! ### The successor on codes -/

/-- The successor on binary words, least significant bit first. -/
@[expose, simp]
def bitsSucc : List Bool → List Bool
  | [] => [true]
  | false :: w => true :: w
  | true :: w => false :: bitsSucc w

theorem length_bitsSucc_le (w : List Bool) : (bitsSucc w).length ≤ w.length + 1 := by
  fun_induction bitsSucc w <;> grind

/-- `bitsSucc` is the successor on codes of natural numbers. -/
theorem bitsSucc_encNat (n : ℕ) : bitsSucc (encNat n) = encNat (n + 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rcases eq_or_ne k 0 with rfl | hk <;> simp [*]
    · have := ih k (by lia)
      simp_all [show 2 * k + 1 + 1 = 2 * (k + 1) by lia]

/-! ### The predecessor on codes -/

/-- The predecessor on binary words, least significant bit first, with the empty word and hence
zero mapped to itself. A borrow that reaches the last bit removes it, so that codes without leading
zeros are mapped to such codes.

This is the predecessor of the value only on the empty word and on words that contain `true`: on a
non-empty word of `false` bits, which is zero written with leading zeros, the borrow never ends and
every bit becomes `true`. -/
@[expose, simp]
def bitsPred : List Bool → List Bool
  | [] => []
  | false :: w => true :: bitsPred w
  | [true] => []
  | true :: w => false :: w

theorem length_bitsPred_le (w : List Bool) : (bitsPred w).length ≤ w.length := by
  fun_induction bitsPred w <;> grind

/-- `bitsPred` is the predecessor on codes of natural numbers. -/
theorem bitsPred_encNat (n : ℕ) : bitsPred (encNat n) = encNat (n - 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rcases eq_or_ne k 0 with rfl | hk
      · simp
      · have := ih k (by lia)
        simp_all [show 2 * k - 1 = 2 * (k - 1) + 1 by lia]
    · rcases eq_or_ne k 0 with rfl | hk <;> simp [*]

end Cslib.Encoding

namespace Turing.MultiTapeTM

open Cslib.Encoding Cslib.Automata

/-! ### Machines -/

/-- The state records the carry, which propagates in reading order. -/
private def succStep : Bool → Bool → List Bool × Bool
  | true, true => ([false], true)
  | true, false => ([true], false)
  | false, b => ([b], false)

private def succFinal : Bool → List Bool
  | true => [true]
  | false => []

/-- The successor on codes as a subsequential transducer with the carry as its state. -/
private def succTransducer : SubsequentialTransducer Bool Bool Bool where
  start := true
  tr q a := (succStep q a).2
  emit q a := (succStep q a).1
  finalOut := succFinal

private lemma evalFrom_succTransducer :
    succTransducer.evalFrom = fun q w => if q then bitsSucc w else w := by
  apply SubsequentialTransducer.evalFrom_unique
  · intro q; cases q <;> simp [succTransducer, succFinal, bitsSucc]
  · intro q a w
    cases q <;> cases a <;> simp [succTransducer, succStep, bitsSucc]

private lemma eval_succTransducer (w : List Bool) :
    succTransducer.eval w = bitsSucc w := by
  change succTransducer.evalFrom true w = bitsSucc w
  rw [evalFrom_succTransducer]; simp

/-- `bitsSucc` is computable in linear time and zero space. -/
theorem computableInTimeAndSpace_bitsSucc :
    ComputableInTimeAndSpace bitsSucc encBits encBits (fun w => 2 * w.length + 2) (fun _ => 0) :=
  (computableInTimeAndSpace_of_subsequential succTransducer bitsSucc eval_succTransducer).mono
    (fun w => by lia [length_bitsSucc_le]) fun _ => le_rfl

/-- The successor is computable in linear time and zero space. -/
theorem computableInTimeAndSpace_nat_succ :
    ComputableInTimeAndSpace (· + 1) encNat encNat (fun n => 2 * (encNat n).length + 2)
      (fun _ => 0) :=
  computableInTimeAndSpace_bitsSucc.of_realizes bitsSucc_encNat

/-- Borrowing, owing a `false` that is dropped if the input ends, or copying. -/
private inductive PredState : Type
  | borrow
  | pending
  | copy
  deriving Fintype

/-- The predecessor on codes as a subsequential transducer. -/
private def predTransducer : SubsequentialTransducer PredState Bool Bool where
  start := .borrow
  tr
    | .borrow, false => .borrow
    | .borrow, true => .pending
    | _, _ => .copy
  emit
    | .borrow, false => [true]
    | .borrow, true => []
    | .pending, b => [false, b]
    | .copy, b => [b]
  finalOut _ := []

private def predFrom (q : PredState) (w : List Bool) : List Bool :=
  match q with
  | .borrow => bitsPred w
  | .pending => if w = [] then [] else false :: w
  | .copy => w

private lemma evalFrom_predTransducer : predTransducer.evalFrom = predFrom := by
  apply SubsequentialTransducer.evalFrom_unique
  · intro q
    cases q <;> rfl
  · intro q b w
    cases q <;> cases b <;> cases w <;> rfl

/-- `bitsPred` is computable in linear time and zero space. -/
theorem computableInTimeAndSpace_bitsPred :
    ComputableInTimeAndSpace bitsPred encBits encBits (fun w => 2 * w.length + 1) (fun _ => 0) :=
  (computableInTimeAndSpace_of_subsequential predTransducer bitsPred
    (fun w => congrFun₂ evalFrom_predTransducer _ w)).mono
    (fun w => by lia [length_bitsPred_le]) fun _ => le_rfl

/-- The predecessor is computable in linear time and zero space. -/
theorem computableInTimeAndSpace_nat_pred :
    ComputableInTimeAndSpace (· - 1) encNat encNat (fun n => 2 * (encNat n).length + 1)
      (fun _ => 0) :=
  computableInTimeAndSpace_bitsPred.of_realizes bitsPred_encNat

/-- Halving is computable in linear time and zero space: it drops the least significant bit. -/
theorem computableInTimeAndSpace_nat_div_two :
    ComputableInTimeAndSpace (· / 2) encNat encNat (fun n => 2 * (encNat n).length + 1)
      (fun _ => 0) :=
  ((computableInTimeAndSpace_headCases [] (fun _ => []) fun _ => true).of_realizes fun n => by
    rw [encNat_apply, encNat_apply, ← Nat.div2_val, Nat.div2_bits_eq_tail]
    cases n.bits <;> simp).mono (fun _ => by simp) fun _ => le_rfl

/-- The parity is computable in linear time and zero space: it is the least significant bit. -/
theorem computableInTimeAndSpace_nat_bodd :
    ComputableInTimeAndSpace Nat.bodd encNat encBool (fun n => 2 * (encNat n).length + 2)
      (fun _ => 0) :=
  ((computableInTimeAndSpace_headCases [false] (fun b => [b]) fun _ => false).of_realizes
    fun n => by
      rw [encNat_apply, Nat.bodd_eq_bits_head]
      cases n.bits <;> simp).mono (fun _ => by simp) fun _ => le_rfl

/-- The test for zero is computable in constant time and zero space, since it is constant except
on zero. -/
theorem computableInTimeAndSpace_nat_decide_eq_zero :
    ComputableInTimeAndSpace (fun n : ℕ => decide (n = 0)) encNat encBool
      (fun _ => 4) (fun _ => 0) :=
  (computableInTimeAndSpace_almostConstTime _ {0} [false] fun n hn => by simp_all).mono
    (fun _ => by simp [almostConstTime]) fun _ => le_rfl

end Turing.MultiTapeTM
