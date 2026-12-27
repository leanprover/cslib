/-
Copyright (c) 2026 Ehab Saade, Mohamd Assi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ehab Saade, Mohamd Assi
-/

module

public import Cslib.Computability.Automata.Acceptors.Acceptor
public import Mathlib.Logic.Function.Iterate

/-! # Deterministic Two-Way Automaton

A Deterministic Two-Way Automaton (`TwoWayDA`) reads a finite input word delimited by left and
right endmarkers (`⊢` and `⊣`), moving its input head one cell left or right at each step.

Following [Kozen1997] (Lectures 17–18) and [Shepherdson1959], the automaton is required to move
right whenever it reads the left endmarker (`tr_leftEnd`), so the head can never fall off the left
end of the tape. The automaton halts as soon as it moves right off the right endmarker, and accepts
if and only if it enters an accepting state upon halting.

## Main definitions

* `TwoWayDA.TapeSymbol`, the tape alphabet consisting of `leftEnd`, input symbols, and `rightEnd`.
* `TwoWayDA.Direction`, the head movement direction (`left` or `right`).
* `TwoWayDA`, a deterministic two-way automaton.
* `TwoWayDACfg`, a configuration (state and head position) on a fixed input word.
* `TwoWayDA.step` and `TwoWayDA.run`, single-step and multi-step deterministic execution.
* `Acceptor (TwoWayDA State Symbol) Symbol`, language acceptance via halting in an accepting state.

## Implementation notes

Unlike `TwoWayNA` (which follows [Vardi1989] without endmarkers, stopping immediately upon leaving
the right end of the input), `TwoWayDA` includes explicit left and right endmarkers (`leftEnd` and
`rightEnd`) and a total deterministic transition function, following [Kozen1997] and
[Shepherdson1959]. Explicit endmarkers allow deterministic two-way automata to detect the right
boundary of the input and reverse direction, and are intended to support the direct
`(n + 1) ^ (n + 1)` Shepherdson/Kozen determinization.

Acceptance is specified via an accepting-state set `accept : Set State` checked upon stepping right
off `⊣`. This matches `DA.FinAcc` and `TwoWayNA` rather than Kozen's convention of halting upon
entering dedicated accept/reject states.

## References

* [Dexter C. Kozen, *Automata and Computability*, Lectures 17–18][Kozen1997]
* [John C. Shepherdson, *The Reduction of Two-Way Automata to One-Way Automata*,
  1959][Shepherdson1959]
* [Moshe Y. Vardi, *A Note on the Reduction of Two-Way Automata to One-Way Automata*][Vardi1989]
-/

@[expose] public section

namespace Cslib.Automata

namespace TwoWayDA

/-- Tape symbols of a two-way deterministic automaton: left endmarker `⊢`, an input symbol, or
right endmarker `⊣`. -/
inductive TapeSymbol (Symbol : Type*) where
  /-- The left endmarker `⊢`. -/
  | leftEnd
  /-- An input symbol. -/
  | sym (a : Symbol)
  /-- The right endmarker `⊣`. -/
  | rightEnd
deriving DecidableEq

/-- Direction of head movement of a two-way deterministic automaton. -/
inductive Direction where
  /-- Move one cell to the left. -/
  | left
  /-- Move one cell to the right. -/
  | right
deriving DecidableEq

end TwoWayDA

/-- A deterministic two-way automaton (`TwoWayDA`) with left and right endmarkers.

On every step, the automaton reads the tape symbol under the head, transitions to a new state, and
moves the head one cell left or right. The axiom `tr_leftEnd` guarantees that the head never leaves
the tape to the left. Moving right off the right endmarker halts the computation, accepting iff the
resulting state belongs to `accept`. -/
structure TwoWayDA (State Symbol : Type*) where
  /-- The transition function mapping a state and tape symbol to the next state and direction. -/
  tr : State → TwoWayDA.TapeSymbol Symbol → State × TwoWayDA.Direction
  /-- The initial state of the automaton. -/
  start : State
  /-- The set of accepting states. -/
  accept : Set State
  /-- On the left endmarker, the automaton must move right so the head cannot leave the tape to
  the left. -/
  tr_leftEnd : ∀ q, (tr q .leftEnd).2 = .right

/-- A configuration of a `TwoWayDA` running on a fixed input word `input`: the current state and
head position.

Position `0` is the left endmarker `⊢`, positions `1, ..., input.length` are the input symbols,
position `input.length + 1` is the right endmarker `⊣`, and `Fin.last _` (`input.length + 2`) is
the halted position just past the right endmarker. -/
@[ext]
structure TwoWayDACfg (State : Type*) {Symbol : Type*} (input : List Symbol) where
  /-- The current state of the automaton. -/
  state : State
  /-- The current head position (`Fin.last _` indicates that the automaton has halted). -/
  pos : Fin (input.length + 3)

namespace TwoWayDACfg

variable {State Symbol : Type*} {input : List Symbol}

/-- A configuration is halted when the head has moved right off the right endmarker. -/
def IsHalted (c : TwoWayDACfg State input) : Prop :=
  c.pos = Fin.last _

/-- A configuration is accepting when it is halted in an accepting state of `a`. -/
def IsAccepting (a : TwoWayDA State Symbol) (c : TwoWayDACfg State input) : Prop :=
  c.IsHalted ∧ c.state ∈ a.accept

end TwoWayDACfg

namespace TwoWayDA

variable {State Symbol : Type*}

/-- Reads the tape symbol of `⊢ input ⊣` at position `i : ℕ` (`0` is `leftEnd`,
`1, ..., input.length` are the input symbols, and positions `≥ input.length + 1` yield
`rightEnd`). -/
def tape (input : List Symbol) : ℕ → TapeSymbol Symbol
  | 0 => .leftEnd
  | i + 1 => if h : i < input.length then .sym input[i] else .rightEnd

/-- Performs one step of `a` on `input`. Halted configurations (`c.pos = Fin.last _`) are fixed
points. -/
def step (a : TwoWayDA State Symbol) (input : List Symbol) (c : TwoWayDACfg State input) :
    TwoWayDACfg State input :=
  if h : c.pos.val < input.length + 2 then
    match a.tr c.state (tape input c.pos) with
    | (s, .left) => ⟨s, ⟨c.pos.val - 1, by lia⟩⟩
    | (s, .right) => ⟨s, ⟨c.pos.val + 1, by lia⟩⟩
  else
    c

/-- The initial configuration of `a` on `input`: state `a.start` at the left endmarker `0`. -/
def initCfg (a : TwoWayDA State Symbol) (input : List Symbol) : TwoWayDACfg State input :=
  ⟨a.start, 0⟩

/-- The configuration of `a` on `input` after `n` steps. -/
def run (a : TwoWayDA State Symbol) (input : List Symbol) (n : ℕ) : TwoWayDACfg State input :=
  (a.step input)^[n] (a.initCfg input)

/-- A `TwoWayDA` accepts an input word iff its deterministic run eventually halts in an accepting
state. -/
@[simp, scoped grind =]
instance : Acceptor (TwoWayDA State Symbol) Symbol where
  Accepts a input := ∃ n, (a.run input n).IsAccepting a

/-- Position `0` on the tape holds the left endmarker `⊢`. -/
@[simp]
theorem tape_zero (input : List Symbol) : tape input 0 = .leftEnd :=
  rfl

/-- Position `i + 1` (for `i < input.length`) holds the `i`-th input symbol. -/
@[simp]
theorem tape_succ_lt (input : List Symbol) {i : ℕ} (h : i < input.length) :
    tape input (i + 1) = .sym input[i] := by
  simp [tape, h]

/-- Position `input.length + 1` on the tape holds the right endmarker `⊣`. -/
@[simp]
theorem tape_last (input : List Symbol) :
    tape input (input.length + 1) = .rightEnd := by
  simp [tape]

/-- Appending a symbol to the input does not change the cells up to the end of the old input. -/
theorem tape_append_singleton_of_le {w : List Symbol} {x : Symbol} {j : ℕ} (hj : j ≤ w.length) :
    tape w j = tape (w ++ [x]) j := by
  cases j <;> grind [tape]

/-- After zero steps, `run` is at `initCfg`. -/
@[simp]
theorem run_zero (a : TwoWayDA State Symbol) (input : List Symbol) :
    a.run input 0 = a.initCfg input :=
  rfl

/-- Stepping a run once applies `step` to the current configuration. -/
@[simp]
theorem run_succ (a : TwoWayDA State Symbol) (input : List Symbol) (n : ℕ) :
    a.run input (n + 1) = a.step input (a.run input n) :=
  Function.iterate_succ_apply' (a.step input) n (a.initCfg input)

/-- A halted configuration is a fixed point of `step`. -/
@[simp]
theorem step_of_isHalted (a : TwoWayDA State Symbol) {input : List Symbol}
    {c : TwoWayDACfg State input} (h : c.IsHalted) :
    a.step input c = c := by
  rw [TwoWayDACfg.IsHalted] at h
  simp [step, h]

/-- Once a run halts at step `m`, it stays in the same configuration for all `n ≥ m`. -/
theorem run_eq_of_isHalted_of_le (a : TwoWayDA State Symbol) {input : List Symbol} {m n : ℕ}
    (h : (a.run input m).IsHalted) (hmn : m ≤ n) :
    a.run input n = a.run input m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [Nat.add_comm, run, Function.iterate_add_apply]
  exact Function.iterate_fixed (a.step_of_isHalted h) k

open Acceptor in
/-- If a `TwoWayDA` halts on `input` at step `n`, it accepts `input` iff the halted state is in
`a.accept`. -/
theorem accepts_iff_of_isHalted (a : TwoWayDA State Symbol) {input : List Symbol} {n : ℕ}
    (h : (a.run input n).IsHalted) :
    Accepts a input ↔ (a.run input n).state ∈ a.accept := by
  constructor
  · rintro ⟨m, hm_halt, hm_acc⟩
    rcases Nat.le_total n m with hle | hle
    · rwa [a.run_eq_of_isHalted_of_le h hle] at hm_acc
    · rwa [a.run_eq_of_isHalted_of_le hm_halt hle]
  · intro hacc
    exact ⟨n, h, hacc⟩

end TwoWayDA

end Cslib.Automata
