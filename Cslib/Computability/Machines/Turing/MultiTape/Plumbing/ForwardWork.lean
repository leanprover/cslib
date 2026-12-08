/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Aviv Bar Natan
-/

module

public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.WordsCfg
public import Cslib.Computability.Machines.Turing.MultiTape.Space.TransformsWithin
public import Cslib.Computability.Machines.Turing.MultiTape.TapeLemmas

/-!
# A machine that moves to the end of a word

`forwardWork Symbol` moves the head of its work tape to the right over the word it holds and halts
on the frontier, the first blank cell just past the word. It never modifies a tape, never moves the
input head and never outputs.

On a word of length `l`, started with the head at cell `p ≤ l`, the machine takes `l - p + 1` steps
and the head stays within the cells `p, …, l`.

This is a one-tape machine; to move the head of tape `i` of a `k`-tape machine to the end of its
word, place it there with `Turing.MultiTapeTM.tapeEmb` and transport its run with
`Turing.MultiTapeNTM.TransformsWithin.extendTapes`. The input head, the output and every other
tape are then untouched by construction.

## Main results

* `Turing.MultiTapeTM.forwardWork`: the one-tape machine that moves its head to the frontier of
  its word.
* `Turing.MultiTapeTM.transformsWithin_forwardWork`: its run from the initial state, with the head
  staying within `[p, w.length]`.
-/

namespace Turing.MultiTapeTM

variable {Symbol : Type*} {input : List Symbol}

/-- The one-tape machine that moves its head to the end of its word. Over a symbol it moves right;
on the first blank it halts without moving. -/
public def forwardWork (Symbol : Type*) : MultiTapeTM 1 Symbol Unit :=
  ofTr () fun _ _ work ↦
    match work 0 with
    | some _ => ⟨0, fun _ => (none, 1), none, some ()⟩
    | none => ⟨0, fun _ => (none, 0), none, none⟩

/-- **The run of the machine that moves to the end of the word.** Started on a tape holding a
word `w` with the head at a cell `p ≤ w.length`, the machine halts after `w.length - p + 1` steps
with the head on the frontier `w.length` and nothing else changed. Its head stays within the cells
`p, …, w.length`. -/
public theorem transformsWithin_forwardWork (inpos : Fin (input.length + 2)) (w : List Symbol)
    (out : List Symbol) {p : ℕ} (hp : p ≤ w.length) :
    (forwardWork Symbol).TransformsWithin ⟨inpos, fun _ => tapeOfList w, fun _ => p, out⟩
      ⟨inpos, fun _ => tapeOfList w, fun _ => w.length, out⟩ (w.length - p + 1)
      fun _ => Finset.Icc (p : ℤ) w.length := by
  induction hn : w.length - p generalizing p with
  | zero =>
    obtain rfl : p = w.length := by lia
    refine .single (mem_stepRel_iff.mpr ?_) (by simp) (by simp)
    rw [step_of_state rfl]
    simp [forwardWork, Action.apply, Cfg.workTapeSymbols, Tapes.cfg]
  | succ n ih =>
    have hsym : tapeOfList w (p : ℤ) = some (w[p]'(by lia)) := List.getElem?_eq_getElem (by lia)
    refine .head (mem_stepRel_iff.mpr ?_) (by simpa using hp) <|
      (ih (p := p + 1) (by lia) (by lia)).mono le_rfl fun _ =>
        Finset.Icc_subset_Icc (by simp) le_rfl
    rw [step_of_state rfl]
    simp [forwardWork, Action.apply, Cfg.workTapeSymbols, Tapes.cfg, hsym]

end Turing.MultiTapeTM
