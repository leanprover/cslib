/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Aviv Bar Natan
-/

module

public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.ExtendTapes

/-!
# A machine that rewinds the input head

A two-state machine that, when started in its initial state at any input-head position, returns the
head to position 1 (the first input symbol when the input is nonempty, otherwise the right boundary)
and halts there. It has no work tapes at all and never outputs, so running it in between two phases
of a computation re-normalizes the input head without disturbing anything else: place it inside a
machine with `k` work tapes with `Turing.MultiTapeTM.noTapes`, where it leaves every work tape and
work head where it was (`Turing.MultiTapeTM.transformsWithinCells_rewindInput`).

In its initial state `start` the machine moves the input head one cell left and enters state `walk`.
The input head is clamped at the left boundary, so this has no effect if the head already is at
position `0`, and it moves a head at the right boundary `input.length + 1` back onto the input.
In state `walk` the machine moves left over symbols. Since the input tape holds a list of
(non-blank) symbols, the first blank to the left of the head is the cell at position `0`; the
halting transition moves right, onto position `1`.

From position `p` the run halts after `p + 1` steps, or after `2` steps if `p = 0`.

## Main definitions

* `Turing.MultiTapeTM.rewindInputTransition`: the explicit transition function of the rewinder.
* `Turing.MultiTapeTM.rewindInput`: the machine that rewinds the input head.

## Main results

* `Turing.MultiTapeTM.transformsWithinCells_rewindInput`: the run of `rewindInput` inside a machine
  with `k` work tapes, started on any tapes.
-/

namespace Turing.MultiTapeTM

variable {Symbol : Type*} {input : List Symbol}

/-- The control states of the rewinding machine: `start` takes one unconditional step left,
`walk` moves left towards the left boundary of the input. -/
public inductive RewindState : Type
  | start
  | walk
  deriving DecidableEq

public instance : Fintype RewindState := ⟨{.start, .walk}, fun q => by cases q <;> simp⟩

/-- The only kind of action the rewinding machine takes: move the input head by `m` and enter
`state`, without output. -/
abbrev inputAction (m : SignType) (state : Option RewindState) : Action 0 Symbol RewindState :=
  ⟨m, nofun, none, state⟩

/-- The executable transition function for rewinding the input head with no work tapes. -/
public def rewindInputTransition (q : RewindState) (inp : Option Symbol)
    (_work : Fin 0 → Option Symbol) : Action 0 Symbol RewindState :=
  match q, inp with
  | .start, _ => inputAction (-1) (some .walk)
  | .walk, some _ => inputAction (-1) (some .walk)
  | .walk, none => inputAction 1 none

/-- The rewinding machine. In state `start` it moves the input head left, unconditionally, and
enters `walk`. In state `walk` it moves left over a symbol; on the first blank it moves right and
halts. The machine has no work tapes and nothing is output. -/
@[expose] public def rewindInput (Symbol : Type*) : MultiTapeTM 0 Symbol RewindState :=
  ofTr .start rewindInputTransition

namespace Rewind

variable {tapes : Fin 0 → ℤ → Option Symbol} {heads : Fin 0 → ℤ} {out : List Symbol}

/-- A live step moves the input head and changes the state; nothing else changes. -/
lemma step_eq {c : Cfg 0 Symbol RewindState input} {q : RewindState} (hc : c.state = some q) :
    (rewindInput Symbol).step c =
      let a := (rewindInput Symbol).tr q c.inputSymbol c.workTapeSymbols
      ⟨a.state, moveInputPos c.inputPos a.inputTape, c.workTapes, c.workTapePos, c.output⟩ := by
  rw [step_of_state hc]
  refine Cfg.ext rfl rfl (Subsingleton.elim _ _) (Subsingleton.elim _ _) ?_
  simp only [rewindInput, tr_ofTr, rewindInputTransition, Action.apply_output]
  split <;> simp

/-- From `walk` at position `j ≤ input.length` the machine halts with the input head at the start
of the input after `j + 1` steps. -/
lemma runsWithinCells_walk {cells : Fin 0 → NonemptyInterval ℤ} {j : ℕ} (p : Fin (input.length + 2))
    (hj : p.val = j) (hp : j ≤ input.length) :
    (rewindInput Symbol).RunsWithinCells ⟨some .walk, p, tapes, heads, out⟩
      ⟨none, 1, tapes, heads, out⟩ (j + 1) cells := by
  induction j generalizing p with
  | zero =>
    obtain rfl : p = 0 := Fin.ext hj
    refine .single (mem_stepRel_iff.mpr ?_) nofun nofun
    rw [step_eq rfl, inputSymbol_eq_none_of_boundary (.inl rfl)]
    simp only [rewindInput, tr_ofTr, rewindInputTransition]
    rfl
  | succ j ih =>
    refine .head (mem_stepRel_iff.mpr ?_) nofun <|
      ih (moveInputPos p .neg) (by grind [SignType.cast]) (by omega)
    rw [step_eq rfl, inputSymbolInner j (by grind) (by omega)]
    simp only [rewindInput, tr_ofTr, rewindInputTransition]
    rfl

end Rewind

/-- **Rewinding the input inside a machine with `k` work tapes.** Started on any tapes, the
rewinding machine halts after `p - 1 + 2` steps, where `p` is the position of the input head. The
input head ends at the start of the input; the work tapes, their heads and the output are
unchanged. -/
public theorem transformsWithinCells_rewindInput {k : ℕ} (d : Tapes k Symbol input)
    {cells : Fin k → NonemptyInterval ℤ} (hcells : ∀ i, d.workTapePos i ∈ cells i) :
    ((rewindInput Symbol).extendTapes (noTapes k)).TransformsWithinCells d
      { d with inputPos := 1 } (d.inputPos.val - 1 + 2) cells := by
  refine .extendTapes (noTapes k) (.head (mem_stepRel_iff.mpr ?_) nofun <|
    Rewind.runsWithinCells_walk (moveInputPos d.inputPos .neg) (by grind [SignType.cast])
      (by omega))
    (fun _ _ => ⟨rfl, rfl⟩) fun l _ => hcells l
  rw [Rewind.step_eq rfl]
  simp only [rewindInput, tr_ofTr, rewindInputTransition]
  rfl

end Turing.MultiTapeTM
