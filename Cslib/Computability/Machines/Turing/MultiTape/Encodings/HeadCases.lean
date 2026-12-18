/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module

public import Cslib.Computability.Encoding.Basic
public import Cslib.Computability.Machines.Turing.MultiTape.Combinators.TransduceOutput
import Mathlib.Tactic.DeriveFintype

/-!
# Complexity of operations on the first bit of a Boolean word

A multitape Turing machine computes `headCases e g keep` in linear time and zero work space.
This function is useful when reading a sum tag or the least significant bit of a number.
The construction uses a subsequential transducer that reads the first bit to decide whether to copy
or discard the tail.

## Main definitions

* `Cslib.Encoding.headCases` replaces the first bit with a word and uses that bit to decide
  whether to copy the remaining input. It returns a supplied default on empty input.

## Main results

* `Turing.MultiTapeTM.ComputableInTimeAndSpace.headCases` replaces or removes the first bit
  of computable output and optionally discards the suffix.
* `Turing.MultiTapeTM.ComputableInTimeAndSpace.headCases_add` gives an additive time bound
  when each branch that copies the suffix replaces the first bit with at most one bit.
* `Turing.MultiTapeTM.ComputableInTimeAndSpace.cons` prepends one bit to computable output
  in time at most `2 * t + 1` and with the same space bound.
-/

public section

namespace Cslib.Encoding

/-- Return `e` on empty input. Otherwise replace the first bit `b` with `g b` and
copy the tail if `keep b` is true. -/
@[expose]
def headCases (e : List Bool) (g : Bool → List Bool) (keep : Bool → Bool) : List Bool → List Bool
  | [] => e
  | b :: w => g b ++ if keep b then w else []

attribute [simp] headCases.eq_1 headCases.eq_2

end Cslib.Encoding

namespace Turing.MultiTapeTM

open Cslib.Encoding Cslib.Automata

/-- The transducer waits for the first bit in `.start`, then copies the tail in `.copy` or
skips it in `.discard b`. The latter stores the first bit `b` to determine the final output. -/
private inductive HeadCasesState : Type
  | start
  | copy
  | discard (b : Bool)
  deriving Fintype

/-- Start in `.start` and emit `e` if the input is empty. On the first bit `b`, if `keep b`
is true, emit `g b` and copy the tail in `.copy`. Otherwise, discard the tail in `.discard b`
and emit `g b` at the end. -/
private def headCasesTransducer (e : List Bool) (g : Bool → List Bool) (keep : Bool → Bool) :
    SubsequentialTransducer HeadCasesState Bool Bool where
  start := .start
  tr
    | .start, b => if keep b then .copy else .discard b
    | q, _ => q
  emit
    | .start, b => if keep b then g b else []
    | .copy, b => [b]
    | .discard _, _ => []
  finalOut
    | .start => e
    | .copy => []
    | .discard b => if keep b then [] else g b

private def headCasesFrom (e : List Bool) (g : Bool → List Bool) (keep : Bool → Bool)
    (q : HeadCasesState) (w : List Bool) : List Bool :=
  match q with
  | .start => headCases e g keep w
  | .copy => w
  | .discard b => if keep b then [] else g b

private lemma evalFrom_headCases (e : List Bool) (g : Bool → List Bool) (keep : Bool → Bool) :
    (headCasesTransducer e g keep).evalFrom = headCasesFrom e g keep := by
  apply SubsequentialTransducer.evalFrom_unique
  · rintro (_ | _ | tag) <;> rfl
  · rintro (_ | _ | tag) b w <;> cases h : keep b <;> simp [headCasesTransducer, headCasesFrom, h]

/-- Apply `headCases e g keep` to a computable output. Replacements on the copying branches
contribute to the time factor, and replacements on the discarding branches or on empty output
contribute only to the additive term. -/
theorem ComputableInTimeAndSpace.headCases {α β γ : Type*} {f : α → β} {f' : α → γ}
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} {encOut' : γ ↪ List Bool} {t s : α → ℕ}
    (h : ComputableInTimeAndSpace f encIn encOut t s)
    (e : List Bool) (g : Bool → List Bool) (keep : Bool → Bool) {m l : ℕ}
    (hg : ∀ b, (g b).length ≤ if keep b then max 1 m else l) (he : e.length ≤ l)
    (henc : ∀ a, headCases e g keep (encOut (f a)) = encOut' (f' a)) :
    ComputableInTimeAndSpace f' encIn encOut' (fun a => max 1 m * t a + l) s := by
  simpa only [← max_assoc, max_self] using
    h.transduceOutput (headCasesTransducer e g keep) (m := max 1 m) (l := l)
      (fun q b => by cases q <;> grind [headCasesTransducer])
      (fun q => by cases q <;> grind [headCasesTransducer])
      fun a => (congrFun₂ (evalFrom_headCases e g keep) _ _).trans (henc a)

/-- If the copying branches replace the first bit with at most one bit, only the final output
adds to the time bound. -/
theorem ComputableInTimeAndSpace.headCases_add {α β γ : Type*} {f : α → β} {f' : α → γ}
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} {encOut' : γ ↪ List Bool} {t s : α → ℕ}
    (h : ComputableInTimeAndSpace f encIn encOut t s)
    (e : List Bool) (g : Bool → List Bool) (keep : Bool → Bool) {l : ℕ}
    (hg : ∀ b, (g b).length ≤ if keep b then 1 else l) (he : e.length ≤ l)
    (henc : ∀ a, Cslib.Encoding.headCases e g keep (encOut (f a)) = encOut' (f' a)) :
    ComputableInTimeAndSpace f' encIn encOut' (fun a => t a + l) s := by
  simpa only [Nat.max_self, Nat.one_mul] using h.headCases e g keep (m := 1) hg he henc

/-- Prepending one bit to the output of a computable function takes time at most `2 * t + 1`
and preserves its space bound. -/
theorem ComputableInTimeAndSpace.cons {α β γ : Type*} {f : α → β} {f' : α → γ}
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} {encOut' : γ ↪ List Bool} {t s : α → ℕ}
    (h : ComputableInTimeAndSpace f encIn encOut t s) (b : Bool)
    (henc : ∀ a, encOut' (f' a) = b :: encOut (f a)) :
    ComputableInTimeAndSpace f' encIn encOut' (fun a => 2 * t a + 1) s :=
  h.headCases [b] (fun c => [b, c]) (fun _ => true) (m := 2) (l := 1) (by simp) (by simp)
    fun a => by rw [henc]; cases encOut (f a) <;> rfl

end Turing.MultiTapeTM
