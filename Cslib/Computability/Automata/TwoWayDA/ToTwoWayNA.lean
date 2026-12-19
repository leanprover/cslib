/-
Copyright (c) 2026 Ehab Saade, Mohamd Assi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ehab Saade, Mohamd Assi
-/

module

public import Cslib.Computability.Automata.TwoWayDA.Basic
public import Cslib.Computability.Automata.TwoWayNA.Basic

/-! # Deterministic Two-Way Automata as Nondeterministic Two-Way Automata

This file bridges the endmarker-based deterministic model (`TwoWayDA`, following [Kozen1997]) and
the endmarker-free nondeterministic model (`TwoWayNA`, following [Vardi1989]).

A `TwoWayDA` running on `input` behaves identically to its nondeterministic rendering
`TwoWayDA.toTwoWayNA` over the tape alphabet `TwoWayDA.TapeSymbol Symbol` running on the delimited
word `TwoWayDA.tapeWord input`:
- because `TwoWayDA.tr_leftEnd` forces a rightward move on `leftEnd`, the head never attempts to
  leave the delimited word to the left;
- stepping right off `rightEnd` moves the head to `Fin.last _`, matching `TwoWayNA`'s halting and
  acceptance condition (`TwoWayDA.accepts_iff_toTwoWayNA`).

## Main definitions

* `TwoWayDA.Direction.toSignType`, maps `TwoWayDA.Direction` (`left`/`right`) to `SignType`
  (`neg`/`pos`).
* `TwoWayDA.toTwoWayNA`, embeds a `TwoWayDA` as a `TwoWayNA` over `TwoWayDA.TapeSymbol Symbol`.
* `TwoWayDA.tapeWord`, wraps an input word in `leftEnd` and `rightEnd`.

## Main statements

* `TwoWayDA.accepts_iff_toTwoWayNA`, a `TwoWayDA` accepts `input` iff `a.toTwoWayNA` accepts
  `TwoWayDA.tapeWord input`.

## References

* [Dexter C. Kozen, *Automata and Computability*, Lectures 17–18][Kozen1997]
* [Moshe Y. Vardi, *A Note on the Reduction of Two-Way Automata to One-Way Automata*][Vardi1989]
-/

@[expose] public section

namespace Cslib.Automata

namespace TwoWayDA

/-- Maps a `TwoWayDA` head direction to the corresponding `SignType` move of a `TwoWayNA`. -/
def Direction.toSignType : Direction → SignType
  | .left => .neg
  | .right => .pos

variable {State Symbol : Type*}

/-- Views a deterministic two-way automaton `a` as a `TwoWayNA` over
`TwoWayDA.TapeSymbol Symbol`. -/
def toTwoWayNA (a : TwoWayDA State Symbol) : TwoWayNA State (TapeSymbol Symbol) where
  Tr q x m q' :=
    match a.tr q x with
    | (s, d) => q' = s ∧ m = d.toSignType
  start := {a.start}
  accept := a.accept

/-- The endmarker-delimited tape word `⊢ input ⊣`. -/
def tapeWord (input : List Symbol) : List (TapeSymbol Symbol) :=
  .leftEnd :: input.map .sym ++ [.rightEnd]

private theorem length_tapeWord (input : List Symbol) :
    (tapeWord input).length = input.length + 2 := by
  simp [tapeWord]

private def toNACfg {input : List Symbol} (c : TwoWayDACfg State input) :
    TwoWayNACfg State (TapeSymbol Symbol) :=
  ⟨tapeWord input, c.state, ⟨c.pos.val, by rw [length_tapeWord]; exact c.pos.isLt⟩⟩

private theorem getElem?_tapeWord (input : List Symbol) {i : ℕ} (hi : i < input.length + 2) :
    (tapeWord input)[i]? = some (tape input i) := by
  cases i <;> grind [tapeWord, tape]

private theorem tr_toTwoWayNA_of_not_isHalted (a : TwoWayDA State Symbol) {input : List Symbol}
    {c : TwoWayDACfg State input} (h : ¬ c.IsHalted) :
    ∃ μ, (a.toTwoWayNA.toCfgNA (tapeWord input)).Tr
      (toNACfg c) μ (toNACfg (a.step input c)) := by
  have hlt : c.pos.val < input.length + 2 := by
    have : c.pos.val ≠ input.length + 2 := (h <| Fin.ext ·)
    lia
  rcases htr : a.tr c.state (tape input c.pos) with ⟨s, d⟩
  refine ⟨(tape input c.pos, d.toSignType), rfl, (getElem?_tapeWord input hlt).symm, ?_, ?_⟩
  · cases d <;> simp [toTwoWayNA, toNACfg, step, hlt, htr]
  · cases d with
    | left =>
      have : c.pos.val ≠ 0 := fun h0 => by
        have := a.tr_leftEnd c.state
        rw [h0, tape_zero] at htr
        simp [htr] at this
      simp only [toNACfg, step, hlt, ↓reduceDIte, htr, Direction.toSignType, SignType.cast]
      lia
    | right =>
      simp [toNACfg, step, hlt, htr, Direction.toSignType]

private theorem eq_step_of_tr_toTwoWayNA (a : TwoWayDA State Symbol) {input : List Symbol}
    {c : TwoWayDACfg State input} {μ : TapeSymbol Symbol × SignType}
    {d' : TwoWayNACfg State (TapeSymbol Symbol)}
    (htr : (a.toTwoWayNA.toCfgNA (tapeWord input)).Tr (toNACfg c) μ d') :
    d' = toNACfg (a.step input c) := by
  rcases μ with ⟨x, m⟩
  obtain ⟨hlen, hx_val⟩ := TwoWayNA.getElem_of_tr htr rfl
  dsimp only [toNACfg] at hlen hx_val
  have hlt : c.pos.val < input.length + 2 := (length_tapeWord input).symm ▸ hlen
  have hx_eq : x = tape input c.pos := Option.some.inj <| by
    simpa [List.getElem?_eq_getElem hlen, hx_val] using getElem?_tapeWord input hlt
  rcases d' with ⟨_, _, _⟩
  obtain ⟨hinput, -, hstep, hpos⟩ := htr
  dsimp only [toNACfg] at hinput
  subst hinput
  subst hx_eq
  rcases ha : a.tr c.state (tape input c.pos) with ⟨s, d⟩
  simp only [toTwoWayNA, toNACfg, ha] at hstep
  obtain ⟨rfl, rfl⟩ := hstep
  cases d <;> simp only [toNACfg, step, hlt, ↓reduceDIte, ha, Direction.toSignType,
    SignType.cast] at hpos ⊢ <;> exact congrArg _ (Fin.ext (by dsimp only; lia))

private theorem exists_mTr_toTwoWayNA_run (a : TwoWayDA State Symbol) (input : List Symbol)
    (n : ℕ) :
    ∃ μs, (a.toTwoWayNA.toCfgNA (tapeWord input)).MTr
      (toNACfg (a.initCfg input)) μs (toNACfg (a.run input n)) := by
  induction n with
  | zero => exact ⟨[], .refl⟩
  | succ n ih =>
    obtain ⟨μs, hmtr⟩ := ih
    rw [run_succ]
    by_cases h : (a.run input n).IsHalted
    · exact ⟨μs, by rwa [a.step_of_isHalted h]⟩
    · obtain ⟨μ, hstep⟩ := tr_toTwoWayNA_of_not_isHalted a h
      exact ⟨_, LTS.MTr.stepR _ hmtr hstep⟩

private theorem eq_iterate_of_mTr_toTwoWayNA (a : TwoWayDA State Symbol) {input : List Symbol}
    {c : TwoWayDACfg State input} {μs : List (TapeSymbol Symbol × SignType)}
    {d' : TwoWayNACfg State (TapeSymbol Symbol)}
    (hmtr : (a.toTwoWayNA.toCfgNA (tapeWord input)).MTr (toNACfg c) μs d') :
    d' = toNACfg ((a.step input)^[μs.length] c) := by
  induction μs generalizing c with
  | nil => exact (LTS.MTr.nil_eq _ hmtr).symm
  | cons μ μs ih =>
    obtain ⟨_, hstep, hmtr'⟩ := LTS.MTr.cons_iff.mp hmtr
    rw [eq_step_of_tr_toTwoWayNA a hstep] at hmtr'
    simpa only [List.length_cons, Function.iterate_succ_apply] using ih hmtr'

open Acceptor in
/-- A `TwoWayDA` accepts `input` iff `a.toTwoWayNA` accepts `tapeWord input`. -/
theorem accepts_iff_toTwoWayNA (a : TwoWayDA State Symbol) (input : List Symbol) :
    Accepts a input ↔ Accepts a.toTwoWayNA (tapeWord input) := by
  constructor
  · rintro ⟨n, hhalt, hacc⟩
    obtain ⟨μs, hmtr⟩ := exists_mTr_toTwoWayNA_run a input n
    exact ⟨μs, toNACfg (a.initCfg input), ⟨rfl, rfl, rfl⟩, toNACfg (a.run input n),
      ⟨hacc, Fin.ext <| by simp [toNACfg, length_tapeWord, congrArg Fin.val hhalt]⟩, hmtr⟩
  · rintro ⟨μs, ⟨_, _, _⟩, ⟨hstart, hpos0, hinput⟩, c', ⟨hacc, hlast⟩, hmtr⟩
    dsimp only at hstart hpos0 hinput
    subst hinput
    obtain rfl : _ = a.start := hstart
    rw [hpos0] at hmtr
    obtain rfl := eq_iterate_of_mTr_toTwoWayNA a (c := a.initCfg input) hmtr
    exact ⟨μs.length, Fin.ext <| by
      simpa [run, toNACfg, length_tapeWord] using congrArg Fin.val hlast, hacc⟩

end TwoWayDA

end Cslib.Automata
