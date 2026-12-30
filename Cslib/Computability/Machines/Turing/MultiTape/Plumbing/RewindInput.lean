/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Aviv Bar Natan
-/

module

public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.ExtendTapes

import Mathlib.Algebra.BigOperators.Fin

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
* `Turing.MultiTapeTM.TransformsWithinCells.rewind`: after a computation from the initial tapes,
  rewinding uses the same cells and takes at most the computation's time bound plus two steps.
* `Turing.MultiTapeTM.ComputesInTimeAndSpace.disjointTapes`: two computations on the same input
  with disjoint work tapes and a rewind between them.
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
lemma runsWithinCells_walk {cells : Fin 0 → Finset ℤ} {j : ℕ} (p : Fin (input.length + 2))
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
    {cells : Fin k → Finset ℤ} (hcells : ∀ i, d.workTapePos i ∈ cells i) :
    ((rewindInput Symbol).extendTapes (noTapes k)).TransformsWithinCells d
      { d with inputPos := 1 } (d.inputPos.val - 1 + 2) cells := by
  refine .extendTapes (noTapes k) (.head (mem_stepRel_iff.mpr ?_) nofun <|
    Rewind.runsWithinCells_walk (moveInputPos d.inputPos .neg) (by grind [SignType.cast])
      (by omega))
    (fun _ _ => ⟨rfl, rfl⟩) fun l _ => hcells l
  rw [Rewind.step_eq rfl]
  simp only [rewindInput, tr_ofTr, rewindInputTransition]
  rfl

/-- After a computation from the initial tapes, rewinding takes at most its time bound
plus two steps and visits no new work cells. The output at handover may be chosen freely. -/
public theorem TransformsWithinCells.rewind {k t : ℕ} {State : Type*}
    {tm : MultiTapeTM k Symbol State} {d : Tapes k Symbol input} {cells : Fin k → Finset ℤ}
    (h : tm.TransformsWithinCells (.init k input) d t cells) (pre : List Symbol) :
    ((rewindInput Symbol).extendTapes (noTapes k)).TransformsWithinCells
      { d with output := pre } { d with output := pre, inputPos := 1 } (t + 2) cells := by
  refine (transformsWithinCells_rewindInput { d with output := pre } h.last_mem).mono ?_ le_rfl
  obtain ⟨p, hh, hl, ht, -⟩ := SetRel.reachesWithin_iff.mp h
  apply Nat.add_le_add_right
  rw [Nat.sub_le_iff_le_add, Nat.add_comm t]
  simpa [hh, hl, Tapes.init] using (inputPos_last_runPath_le p).trans (Nat.add_le_add_left ht _)

/-- Run two computations on the same input using disjoint groups of work tapes, with a
rewind between them. All three runs stay within the same set of cells. Each of the `m - k₂`
unused tapes in the second group contributes only its initial cell.

The caller supplies the output `pre` at the handover. Concatenation keeps the first output,
whereas branching consumes it to select a branch and starts the rewind with empty output. -/
public theorem ComputesInTimeAndSpace.disjointTapes {k₁ k₂ m : ℕ} {State₁ State₂ : Type*}
    {tm₁ : MultiTapeTM k₁ Symbol State₁} {tm₂ : MultiTapeTM k₂ Symbol State₂}
    {out₁ out₂ : List Symbol} {t₁ t₂ s₁ s₂ : ℕ}
    (h₁ : tm₁.ComputesInTimeAndSpace input out₁ t₁ s₁)
    (h₂ : tm₂.ComputesInTimeAndSpace input out₂ t₂ s₂) (hkm : k₂ ≤ m) (pre : List Symbol) :
    ∃ (d d' : Tapes (k₁ + m) Symbol input) (cells : Fin (k₁ + m) → Finset ℤ),
      (tm₁.extendTapes (Fin.castAddEmb m)).TransformsWithinCells (.init _ input) d t₁ cells ∧
      d.output = out₁ ∧
      ((rewindInput Symbol).extendTapes (noTapes (k₁ + m))).TransformsWithinCells
        { d with output := pre } { d with output := pre, inputPos := 1 } (t₁ + 2) cells ∧
      (tm₂.extendTapes ((Fin.castLEEmb hkm).trans (Fin.natAddEmb k₁))).TransformsWithinCells
        { d with output := pre, inputPos := 1 } d' t₂ cells ∧
      d'.output = pre ++ out₂ ∧ ∑ i, (cells i).card ≤ s₁ + s₂ + (m - k₂) := by
  obtain ⟨d₁, cells₁, r₁, rfl, hs₁⟩ := computesInTimeAndSpace_iff_transformsWithinCells.mp h₁
  obtain ⟨d₂, cells₂, r₂, rfl, hs₂⟩ := computesInTimeAndSpace_iff_transformsWithinCells.mp h₂
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hkm
  -- Each unused tape contributes only its initial cell.
  let cells := Fin.append cells₁ (Fin.append cells₂ fun _ : Fin l => {(0 : ℤ)})
  have h0 : ∀ i, (0 : ℤ) ∈ cells i := by
    simpa [cells, Fin.forall_fin_add] using And.intro r₁.head_mem r₂.head_mem
  let D : Tapes (k₁ + (k₂ + l)) Symbol input :=
    ⟨d₁.inputPos, Fin.append d₁.workTapes fun _ _ => none,
      Fin.append d₁.workTapePos fun _ => 0, d₁.output⟩
  have ha : (tm₁.extendTapes (Fin.castAddEmb (k₂ + l))).TransformsWithinCells
      (.init _ input) D t₁ cells :=
    .extendTapes _ (by simpa [Tapes.restrict, Tapes.init, D, cells] using r₁)
      (by simp [Fin.forall_fin_add, D, Tapes.init]) (fun i _ => h0 i)
  let D' : Tapes (k₁ + (k₂ + l)) Symbol input :=
    ⟨d₂.inputPos, Fin.append d₁.workTapes (Fin.append d₂.workTapes fun _ _ => none),
      Fin.append d₁.workTapePos (Fin.append d₂.workTapePos fun _ => 0), pre ++ d₂.output⟩
  refine ⟨D, D', cells, ha, rfl, ha.rewind pre, ?_, rfl, ?_⟩
  · refine .extendTapes ((Fin.castAddEmb l).trans (Fin.natAddEmb k₁)) ?_ ?_
      fun i _ => ha.last_mem i
    · simpa [Tapes.restrict, Tapes.init, D, D', cells] using r₂.prependOutput pre
    · simp [Fin.forall_fin_add, D, D']
  · simp [cells, Fin.sum_univ_add]
    omega

end Turing.MultiTapeTM
