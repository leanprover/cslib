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

* `Cslib.Encoding.length_headCases_le` bounds the output length by the input length plus the
  maximum length of the default and the two replacement words.
* `Turing.MultiTapeTM.ComputableInTimeAndSpace.headCases` replaces or removes the first bit
  of computable output and optionally discards the suffix.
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

variable (e : List Bool) (g : Bool → List Bool) (keep : Bool → Bool)

/-- The output is at most as long as the input plus the longest of `e`, `g false` and
`g true`. -/
theorem length_headCases_le (w : List Bool) :
    (headCases e g keep w).length ≤
      w.length + max e.length (max (g false).length (g true).length) := by
  cases w with
  | nil => simp
  | cons b w => cases b <;> grind [headCases]

end Cslib.Encoding

namespace Turing.MultiTapeTM

open Cslib.Encoding Cslib.Automata

/-- Before reading the first bit, copying the tail, or discarding the tail after reading `b`. -/
private inductive HeadCasesState : Type
  | start
  | copy
  | discard (b : Bool)
  deriving Fintype

/-- If the tail is discarded, the replacement word is emitted at the end so its length only
adds to the time bound. -/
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
  · intro q
    cases q <;> rfl
  · intro q b w
    cases q <;> cases h : keep b <;> simp [headCasesTransducer, headCasesFrom, h]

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
    ComputableInTimeAndSpace f' encIn encOut' (fun a => 2 * t a + 1) s := by
  refine (h.transduceOutput_length (headCasesTransducer [b] (fun c => [b, c]) (fun _ => true))
    (fun a => ?_)).mono (fun a => ?_) (fun _ => le_rfl)
  · rw [henc]
    change (headCasesTransducer [b] (fun c => [b, c]) (fun _ => true)).evalFrom .start
      (encOut (f a)) = _
    rw [evalFrom_headCases]
    cases encOut (f a) <;> rfl
  · rw [henc]
    have := h.length_le a
    simp only [List.length_cons]
    omega

end Turing.MultiTapeTM
