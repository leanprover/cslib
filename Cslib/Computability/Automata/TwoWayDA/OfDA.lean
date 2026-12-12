/-
Copyright (c) 2026 Ehab Saade, Mohamd Assi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ehab Saade, Mohamd Assi
-/

module

public import Cslib.Computability.Automata.DA.Basic
public import Cslib.Computability.Automata.TwoWayDA.Basic

/-! # Deterministic Finite Automata as Two-Way Deterministic Automata

Every one-way deterministic finite automaton (`DA.FinAcc`) embeds directly into a `TwoWayDA`
(`DA.FinAcc.toTwoWayDA`) with the exact same state type by always moving the head one cell to the
right:
- on the left endmarker `⊢`, it preserves its state and moves right to the first input symbol;
- on an input symbol `x`, it applies `da.tr` and moves right;
- on the right endmarker `⊣`, it preserves its state and moves right to halt.

This file proves that the two automata recognise the exact same language
(`TwoWayDA.accepts_toTwoWayDA_iff`, `TwoWayDA.language_toTwoWayDA`).
-/

@[expose] public section

namespace Cslib.Automata

variable {State Symbol : Type*}

/-- Embeds a one-way deterministic finite automaton `da` as a `TwoWayDA` with the same state type,
always moving its head one cell to the right. -/
def DA.FinAcc.toTwoWayDA (da : DA.FinAcc State Symbol) : TwoWayDA State Symbol where
  tr q
    | .leftEnd => (q, .right)
    | .sym x => (da.tr q x, .right)
    | .rightEnd => (q, .right)
  start := da.start
  accept := da.accept
  tr_leftEnd _ := rfl

namespace TwoWayDA

/-- After `i + 1` steps on `input` (for `i ≤ input.length`), `da.toTwoWayDA` is at position
`i + 1` in the state reached by `da` after reading the first `i` symbols of `input`. -/
theorem run_toTwoWayDA_prefix (da : DA.FinAcc State Symbol) (input : List Symbol)
    {i : ℕ} (hi : i ≤ input.length) :
    da.toTwoWayDA.run input (i + 1) =
      ⟨da.mtr da.start (input.take i), ⟨i + 1, by omega⟩⟩ := by
  induction i with
  | zero =>
    simp [initCfg, step, DA.FinAcc.toTwoWayDA]
  | succ i ih =>
    have hlt : i < input.length := by omega
    rw [run_succ, ih (by omega)]
    have hstep : i + 1 < input.length + 2 := by omega
    simp only [step, hstep, ↓reduceDIte, tape_succ_lt input hlt, DA.FinAcc.toTwoWayDA]
    congr 1
    rw [List.take_succ_eq_append_getElem hlt, FLTS.mtr_concat_eq]

/-- After `input.length + 2` steps, `da.toTwoWayDA` halts in the state `da.mtr da.start input`. -/
theorem run_toTwoWayDA_halt (da : DA.FinAcc State Symbol) (input : List Symbol) :
    da.toTwoWayDA.run input (input.length + 2) =
      ⟨da.mtr da.start input, Fin.last _⟩ := by
  rw [run_succ, run_toTwoWayDA_prefix da input (Nat.le_refl _)]
  have hstep : input.length + 1 < input.length + 2 := by omega
  have hlast : (⟨input.length + 1, hstep⟩ : Fin (input.length + 2)) = Fin.last _ := rfl
  simp only [step, hstep, ↓reduceDIte, hlast, tape_last, DA.FinAcc.toTwoWayDA, List.take_length]
  rfl

open Acceptor

/-- A one-way DFA and its two-way embedding accept the same words. -/
theorem accepts_toTwoWayDA_iff (da : DA.FinAcc State Symbol) (input : List Symbol) :
    Accepts da.toTwoWayDA input ↔ Accepts da input := by
  have hhalt : (da.toTwoWayDA.run input (input.length + 2)).IsHalted := by
    rw [TwoWayDACfg.IsHalted, run_toTwoWayDA_halt]
  rw [da.toTwoWayDA.accepts_iff_of_isHalted hhalt, run_toTwoWayDA_halt]
  rfl

/-- A one-way DFA and its two-way embedding recognise the same language. -/
theorem language_toTwoWayDA (da : DA.FinAcc State Symbol) :
    language da.toTwoWayDA = language da := by
  ext xs
  exact accepts_toTwoWayDA_iff da xs

end TwoWayDA

end Cslib.Automata
