/-
Copyright (c) 2026 Aviv Bar Natan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan
-/

module

public import Cslib.Computability.Machines.Turing.MultiTape.Space.TransformsWithinCells
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.Tidy.HelperTapes

/-!
# A machine that marks the helper cells under the heads

`markHeads k s` is a one-step machine on work tapes with helper tapes (see
`Turing.Tapes.withHelpers`). It writes on the helper cell under each head and halts. It never
changes a work tape, never moves a head and never outputs.

With `s = some a` it marks: a blank helper cell gets the symbol `a`, and a cell that already holds
a symbol keeps it. With `s = none` it erases the helper cell.

## Main definitions

* `Turing.MultiTapeTM.markCell`: what the machine writes on a helper tape.
* `Turing.MultiTapeTM.markHeads`: the machine.

## Main results

* `Turing.MultiTapeTM.transformsWithinCells_markHeads`: the run of `markHeads` from tapes with
  helper tapes, of one step and with no head moving.
* `Turing.MultiTapeTM.transformsWithinCells_markHeads_pair`: the same on one work tape with its
  helper tape.
-/

@[expose] public section

namespace Turing.MultiTapeTM

variable {k : ℕ} {Symbol State : Type*} {input : List Symbol}

/-- The tape `helper` with cell `x` marked by `s`: with `s = some a` the cell gets `a` if it is
blank and keeps its symbol otherwise, and with `s = none` it is erased. -/
def markCell (s : Option Symbol) (helper : ℤ → Option Symbol) (x : ℤ) : ℤ → Option Symbol :=
  Function.update helper x (s.map (helper x).getD)

/-- The one-step machine that marks the helper cell under each head by `s`, as `markCell` does. -/
def markHeads (k : ℕ) (s : Option Symbol) : MultiTapeTM (k + k) Symbol Unit :=
  ofTr () fun _ _ work =>
    Action.withHelpers ⟨0, fun _ => (none, 0), none, none⟩ fun i =>
      some (s.map (work (Fin.natAdd k i)).getD)

/-- **The run of `markHeads`.** Started on tapes with helper tapes, it halts after one step, having
marked the helper cell under each head. The heads do not move, so `cells` only has to contain their
positions. -/
theorem transformsWithinCells_markHeads (s : Option Symbol) (d : Tapes k Symbol input)
    (helpers : Fin k → ℤ → Option Symbol) {cells : Fin k → Finset ℤ}
    (hcells : ∀ i, d.workTapePos i ∈ cells i) :
    (markHeads k s).TransformsWithinCells (d.withHelpers helpers)
      (d.withHelpers fun i => markCell s (helpers i) (d.workTapePos i)) 1
      (Fin.append cells cells) := by
  refine .single (mem_stepRel_iff.mpr ?_) (Fin.append_mem_append hcells hcells)
    (Fin.append_mem_append hcells hcells)
  rw [show (d.withHelpers helpers).cfg (some (markHeads k s).q₀) =
    (d.cfg (some ())).withHelpers helpers from rfl, step_of_state rfl, markHeads, tr_ofTr,
    Cfg.workTapeSymbols_withHelpers, Action.apply_withHelpers]
  simp [Action.apply, Cfg.withHelpers, Cfg.tapes, Tapes.cfg, Tapes.withHelpers, markCell]

/-- The run of `markHeads` on one work tape with its helper tape. -/
theorem transformsWithinCells_markHeads_pair (s : Option Symbol) {ip : Fin (input.length + 2)}
    {tape helper : ℤ → Option Symbol} {x : ℤ} {out : List Symbol} {cells : Finset ℤ}
    (hx : x ∈ cells) :
    (markHeads 1 s).TransformsWithinCells (.pair ip tape helper x out)
      (.pair ip tape (markCell s helper x) x out) 1 fun _ => cells :=
  (transformsWithinCells_markHeads s ⟨ip, fun _ => tape, fun _ => x, out⟩
    (fun _ => helper) (cells := fun _ => cells) fun _ => hx).mono le_rfl fun j => by simp

end Turing.MultiTapeTM
