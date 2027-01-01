/-
Copyright (c) 2026 Ehab Saade, Mohamd Assi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ehab Saade, Mohamd Assi
-/

import Cslib.Computability.Automata.TwoWayDA.OfDA
import Cslib.Computability.Automata.TwoWayDA.ToDA
import Cslib.Computability.Automata.TwoWayDA.ToTwoWayNA

namespace CslibTests.TwoWayDA

open Cslib.Automata Acceptor

/-! A genuinely two-way deterministic automaton over `Bool` that accepts words whose last symbol
is `true`: it scans right to `⊣`, steps left once to inspect the last symbol (hitting `⊢` on the
empty word), and walks right off `⊣` in `accept` or `reject`. -/

private inductive LastTrueState where
  | scanRight
  | checkLast
  | accept
  | reject

private def lastTrue : TwoWayDA LastTrueState Bool where
  tr
    | .scanRight, .leftEnd => (.scanRight, .right)
    | .scanRight, .sym _ => (.scanRight, .right)
    | .scanRight, .rightEnd => (.checkLast, .left)
    | .checkLast, .leftEnd => (.reject, .right)
    | .checkLast, .sym true => (.accept, .right)
    | .checkLast, .sym false => (.reject, .right)
    | .checkLast, .rightEnd => (.reject, .right)
    | .accept, _ => (.accept, .right)
    | .reject, _ => (.reject, .right)
  start := .scanRight
  accept := {.accept}
  tr_leftEnd q := by cases q <;> rfl

/-- Evaluates one step of `lastTrue.run` without nested kernel reduction. -/
private theorem lastTrue_step {w : List Bool} {n : ℕ} {c c' : TwoWayDACfg LastTrueState w}
    (h : lastTrue.run w n = c) (hs : lastTrue.step w c = c') :
    lastTrue.run w (n + 1) = c' := by
  rw [TwoWayDA.run_succ, h, hs]

private theorem lastTrue_run_empty : lastTrue.run [] 4 = ⟨.reject, Fin.last _⟩ := by
  have h0 : lastTrue.run [] 0 = ⟨.scanRight, 0⟩ := rfl
  have h1 := lastTrue_step h0 (c' := ⟨.scanRight, 1⟩) rfl
  have h2 := lastTrue_step h1 (c' := ⟨.checkLast, 0⟩) rfl
  have h3 := lastTrue_step h2 (c' := ⟨.reject, 1⟩) rfl
  exact lastTrue_step h3 (c' := ⟨.reject, Fin.last _⟩) rfl

private theorem lastTrue_run_true : lastTrue.run [true] 5 = ⟨.accept, Fin.last _⟩ := by
  have h0 : lastTrue.run [true] 0 = ⟨.scanRight, 0⟩ := rfl
  have h1 := lastTrue_step h0 (c' := ⟨.scanRight, 1⟩) rfl
  have h2 := lastTrue_step h1 (c' := ⟨.scanRight, 2⟩) rfl
  have h3 := lastTrue_step h2 (c' := ⟨.checkLast, 1⟩) rfl
  have h4 := lastTrue_step h3 (c' := ⟨.accept, 2⟩) rfl
  exact lastTrue_step h4 (c' := ⟨.accept, Fin.last _⟩) rfl

private theorem lastTrue_run_false_true :
    lastTrue.run [false, true] 6 = ⟨.accept, Fin.last _⟩ := by
  have h0 : lastTrue.run [false, true] 0 = ⟨.scanRight, 0⟩ := rfl
  have h1 := lastTrue_step h0 (c' := ⟨.scanRight, 1⟩) rfl
  have h2 := lastTrue_step h1 (c' := ⟨.scanRight, 2⟩) rfl
  have h3 := lastTrue_step h2 (c' := ⟨.scanRight, 3⟩) rfl
  have h4 := lastTrue_step h3 (c' := ⟨.checkLast, 2⟩) rfl
  have h5 := lastTrue_step h4 (c' := ⟨.accept, 3⟩) rfl
  exact lastTrue_step h5 (c' := ⟨.accept, Fin.last _⟩) rfl

private theorem lastTrue_run_true_false :
    lastTrue.run [true, false] 6 = ⟨.reject, Fin.last _⟩ := by
  have h0 : lastTrue.run [true, false] 0 = ⟨.scanRight, 0⟩ := rfl
  have h1 := lastTrue_step h0 (c' := ⟨.scanRight, 1⟩) rfl
  have h2 := lastTrue_step h1 (c' := ⟨.scanRight, 2⟩) rfl
  have h3 := lastTrue_step h2 (c' := ⟨.scanRight, 3⟩) rfl
  have h4 := lastTrue_step h3 (c' := ⟨.checkLast, 2⟩) rfl
  have h5 := lastTrue_step h4 (c' := ⟨.reject, 3⟩) rfl
  exact lastTrue_step h5 (c' := ⟨.reject, Fin.last _⟩) rfl

example : Accepts lastTrue [true] := by
  refine ⟨5, ?_⟩
  rw [TwoWayDACfg.IsAccepting, TwoWayDACfg.IsHalted, lastTrue_run_true]
  exact ⟨rfl, rfl⟩

example : Accepts lastTrue [false, true] := by
  refine ⟨6, ?_⟩
  rw [TwoWayDACfg.IsAccepting, TwoWayDACfg.IsHalted, lastTrue_run_false_true]
  exact ⟨rfl, rfl⟩

example : ¬ Accepts lastTrue [] := by
  have hh : (lastTrue.run [] 4).IsHalted := by rw [TwoWayDACfg.IsHalted, lastTrue_run_empty]
  rw [lastTrue.accepts_iff_of_isHalted hh, lastTrue_run_empty]
  simp [lastTrue]

example : ¬ Accepts lastTrue [true, false] := by
  have hh : (lastTrue.run [true, false] 6).IsHalted := by
    rw [TwoWayDACfg.IsHalted, lastTrue_run_true_false]
  rw [lastTrue.accepts_iff_of_isHalted hh, lastTrue_run_true_false]
  simp [lastTrue]

example : Accepts lastTrue.toTwoWayNA (TwoWayDA.tapeWord [false, true]) := by
  rw [← lastTrue.accepts_iff_toTwoWayNA [false, true]]
  refine ⟨6, ?_⟩
  rw [TwoWayDACfg.IsAccepting, TwoWayDACfg.IsHalted, lastTrue_run_false_true]
  exact ⟨rfl, rfl⟩

example : ¬ Accepts lastTrue.toTwoWayNA (TwoWayDA.tapeWord [true, false]) := by
  have hh : (lastTrue.run [true, false] 6).IsHalted := by
    rw [TwoWayDACfg.IsHalted, lastTrue_run_true_false]
  rw [← lastTrue.accepts_iff_toTwoWayNA [true, false],
    lastTrue.accepts_iff_of_isHalted hh, lastTrue_run_true_false]
  simp [lastTrue]

/-! Embedding a one-way DFA (odd number of `true`s) via `DA.FinAcc.toTwoWayDA`. -/

private def oddTrues : DA.FinAcc Bool Bool where
  tr q b := xor q b
  start := false
  accept := {true}

example : Accepts oddTrues.toTwoWayDA [true, false] := by
  rw [TwoWayDA.accepts_toTwoWayDA_iff]
  rfl

example : ¬ Accepts oddTrues.toTwoWayDA [true, true] := by
  rw [TwoWayDA.accepts_toTwoWayDA_iff]
  exact Bool.false_ne_true

/-! Shepherdson's 2DFA → DFA construction (`TwoWayDA.toDAFinAcc`) and state bound. -/

example : Accepts lastTrue.toDAFinAcc [false, true] := by
  rw [← Acceptor.mem_language, lastTrue.language_toDAFinAcc, Acceptor.mem_language]
  refine ⟨6, ?_⟩
  rw [TwoWayDACfg.IsAccepting, TwoWayDACfg.IsHalted, lastTrue_run_false_true]
  exact ⟨rfl, rfl⟩

example : ¬ Accepts lastTrue.toDAFinAcc [true, false] := by
  rw [← Acceptor.mem_language, lastTrue.language_toDAFinAcc, Acceptor.mem_language]
  have hh : (lastTrue.run [true, false] 6).IsHalted := by
    rw [TwoWayDACfg.IsHalted, lastTrue_run_true_false]
  rw [lastTrue.accepts_iff_of_isHalted hh, lastTrue_run_true_false]
  simp [lastTrue]

example : Nat.card (TwoWayDA.ResponseTable Bool) = 27 := by
  rw [TwoWayDA.card_toDAFinAcc_state]
  simp [Nat.card_eq_fintype_card]

end CslibTests.TwoWayDA
