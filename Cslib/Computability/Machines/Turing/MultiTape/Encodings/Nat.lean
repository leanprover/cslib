/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module

public import Cslib.Computability.Machines.Turing.MultiTape.Combinators.AlmostConstant
public import Cslib.Computability.Machines.Turing.MultiTape.Combinators.Id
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
dropped. The transducer for the predecessor therefore buffers the bit that ends the borrow,
emits it only if another bit follows, and buffers each subsequent bit until the next transition
or the end of the input.

## Main definitions

* `Cslib.Encoding.bitsSucc`: the successor on binary words.
* `Cslib.Encoding.bitsPred`: the predecessor on binary words.

## Main results

* `Cslib.Encoding.bitsSucc_encNat`, `Cslib.Encoding.bitsPred_encNat`: these are the successor and
  the predecessor on codes of natural numbers.
* `Turing.MultiTapeTM.ComputableInTimeAndSpace.nat_succ`,
  `Turing.MultiTapeTM.ComputableInTimeAndSpace.nat_pred`,
  `Turing.MultiTapeTM.ComputableInTimeAndSpace.nat_div_two`,
  `Turing.MultiTapeTM.ComputableInTimeAndSpace.nat_bodd`: operations on a computable output.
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
      simpa [show 2 * k + 1 + 1 = 2 * (k + 1) by lia] using this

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

/-- The successor on codes as a subsequential transducer with the carry as its state. -/
private def succTransducer : SubsequentialTransducer Bool Bool Bool where
  start := true
  tr c b := c && b
  emit c b := [c ^^ b]
  finalOut c := if c then [true] else []

private lemma evalFrom_succTransducer :
    succTransducer.evalFrom = fun c w => if c then bitsSucc w else w := by
  apply SubsequentialTransducer.evalFrom_unique
  · intro c; cases c <;> simp [succTransducer]
  · intro c b w
    cases c <;> cases b <;> simp [succTransducer]

private lemma eval_succTransducer (w : List Bool) :
    succTransducer.eval w = bitsSucc w := by
  change succTransducer.evalFrom true w = bitsSucc w
  simp [evalFrom_succTransducer]

variable {α : Type*} {f : α → ℕ} {encIn : α ↪ List Bool} {t s : α → ℕ}

/-- Taking the successor of a computable number adds at most one step and uses the same space. -/
theorem ComputableInTimeAndSpace.nat_succ (h : ComputableInTimeAndSpace f encIn encNat t s) :
    ComputableInTimeAndSpace (fun x => f x + 1) encIn encNat (fun x => t x + 1) s := by
  simpa only [Nat.max_self, Nat.one_mul] using
    h.transduceOutput succTransducer (m := 1) (l := 1) (fun _ _ => by simp [succTransducer])
      (fun q => by cases q <;> simp [succTransducer])
      fun x => (eval_succTransducer _).trans (bitsSucc_encNat (f x))

/-- The successor is computable in linear time and zero space. -/
theorem computableInTimeAndSpace_nat_succ :
    ComputableInTimeAndSpaceOfLength (· + 1) encNat encNat (· + 2) 0 :=
  computableInTimeAndSpace_id.nat_succ

/-- Borrowing, holding the bit that ended the borrow, or holding a bit to copy. -/
private inductive PredState : Type
  | borrow
  | pending
  | copy (b : Bool)
  deriving Fintype

/-- The predecessor on codes as a subsequential transducer. -/
private def predTransducer : SubsequentialTransducer PredState Bool Bool where
  start := .borrow
  tr
    | .borrow, false => .borrow
    | .borrow, true => .pending
    | _, b => .copy b
  emit
    | .borrow, false => [true]
    | .borrow, true => []
    | .pending, _ => [false]
    | .copy b, _ => [b]
  finalOut
    | .copy b => [b]
    | _ => []

private def predFrom (q : PredState) (w : List Bool) : List Bool :=
  match q with
  | .borrow => bitsPred w
  | .pending => if w = [] then [] else false :: w
  | .copy b => b :: w

private lemma evalFrom_predTransducer : predTransducer.evalFrom = predFrom := by
  apply SubsequentialTransducer.evalFrom_unique
  · intro q
    cases q <;> rfl
  · intro q b w
    cases q <;> cases b <;> cases w <;> rfl

/-- Taking the predecessor of a computable number adds at most one step and uses the same space. -/
theorem ComputableInTimeAndSpace.nat_pred (h : ComputableInTimeAndSpace f encIn encNat t s) :
    ComputableInTimeAndSpace (fun x => f x - 1) encIn encNat (fun x => t x + 1) s := by
  simpa only [Nat.max_self, Nat.one_mul] using
    h.transduceOutput predTransducer (m := 1) (l := 1)
      (fun q b => by cases q <;> cases b <;> simp [predTransducer])
      (fun q => by cases q <;> simp [predTransducer])
      fun x => (congrFun₂ evalFrom_predTransducer _ _).trans (bitsPred_encNat (f x))

/-- The predecessor is computable in linear time and zero space. -/
theorem computableInTimeAndSpace_nat_pred :
    ComputableInTimeAndSpaceOfLength (· - 1) encNat encNat (· + 2) 0 :=
  computableInTimeAndSpace_id.nat_pred

/-- Halving a computable number preserves both bounds: it drops the least significant bit. -/
theorem ComputableInTimeAndSpace.nat_div_two (h : ComputableInTimeAndSpace f encIn encNat t s) :
    ComputableInTimeAndSpace (fun x => f x / 2) encIn encNat t s := by
  simpa using h.headCases (f' := fun x => f x / 2) (encOut' := encNat)
    [] (fun _ => []) (fun _ => true) (m := 1) (l := 0) (by simp) (by simp)
    (fun x => by
      rw [encNat_apply, encNat_apply, ← Nat.div2_val, Nat.div2_bits_eq_tail]
      cases (f x).bits <;> simp)

/-- Halving is computable in linear time and zero space. -/
theorem computableInTimeAndSpace_nat_div_two :
    ComputableInTimeAndSpaceOfLength (· / 2) encNat encNat (· + 1) 0 :=
  computableInTimeAndSpace_id.nat_div_two

/-- Taking the parity of a computable number adds at most one step and uses the same space. -/
theorem ComputableInTimeAndSpace.nat_bodd (h : ComputableInTimeAndSpace f encIn encNat t s) :
    ComputableInTimeAndSpace (fun x => (f x).bodd) encIn encBool (fun x => t x + 1) s := by
  simpa using h.headCases (f' := fun x => (f x).bodd) (encOut' := encBool)
    [false] (fun b => [b]) (fun _ => false) (m := 1) (l := 1) (by simp) (by simp)
    (fun x => by
      rw [encNat_apply, Nat.bodd_eq_bits_head]
      cases (f x).bits <;> simp)

/-- The parity is computable in linear time and zero space. -/
theorem computableInTimeAndSpace_nat_bodd :
    ComputableInTimeAndSpaceOfLength Nat.bodd encNat encBool (· + 2) 0 :=
  computableInTimeAndSpace_id.nat_bodd

/-- The test for zero is computable in constant time and zero space, since it is constant except
on zero. -/
theorem computableInTimeAndSpace_nat_decide_eq_zero :
    ComputableInTimeAndSpaceOfLength (fun n : ℕ => decide (n = 0)) encNat encBool
      (fun _ => 4) 0 :=
  (computableInTimeAndSpace_almostConstTime _ {0} [false] fun n hn => by simp_all).mono
    (fun _ => by simp [almostConstTime]) fun _ => le_rfl

end Turing.MultiTapeTM
