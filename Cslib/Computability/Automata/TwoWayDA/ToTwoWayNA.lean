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
word `.leftEnd :: input.map .sym ++ [.rightEnd]`:
- because `TwoWayDA.tr_leftEnd` forces a rightward move on `leftEnd`, the head never attempts to
  leave the delimited word to the left;
- stepping right off `rightEnd` moves the head to `Fin.last _`, matching `TwoWayNA`'s halting and
  acceptance condition (`TwoWayDA.accepts_iff_toTwoWayNA`).

## Main definitions

* `TwoWayDA.Direction.toSignType`, maps `TwoWayDA.Direction` (`left`/`right`) to `SignType`
  (`neg`/`pos`).
* `TwoWayDA.toTwoWayNA`, embeds a `TwoWayDA` as a `TwoWayNA` over `TwoWayDA.TapeSymbol Symbol`.

## Main statements

* `TwoWayDA.accepts_iff_toTwoWayNA`, a `TwoWayDA` accepts `input` iff `a.toTwoWayNA` accepts
  `.leftEnd :: input.map .sym ++ [.rightEnd]`.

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
    let res := a.tr q x
    q' = res.1 ∧ m = res.2.toSignType
  start := {a.start}
  accept := a.accept

private def tapeWord (input : List Symbol) : List (TapeSymbol Symbol) :=
  .leftEnd :: input.map .sym ++ [.rightEnd]

private theorem length_tapeWord (input : List Symbol) :
    (tapeWord input).length = input.length + 2 := by
  simp [tapeWord]

private def toNACfg {input : List Symbol} (c : TwoWayDACfg State input) :
    TwoWayNACfg State (TapeSymbol Symbol) where
  input := tapeWord input
  state := c.state
  pos := ⟨c.pos.val, by rw [length_tapeWord]; exact c.pos.isLt⟩

private theorem getElem?_tapeWord (input : List Symbol) {i : ℕ} (hi : i < input.length + 2) :
    (tapeWord input)[i]? = some (tape input ⟨i, hi⟩) := by
  cases i with
  | zero =>
    simp [tapeWord]
  | succ j =>
    by_cases hj : j < input.length
    · have hlen : j < (input.map TapeSymbol.sym).length := by simpa using hj
      simp only [tapeWord, List.cons_append, List.getElem?_cons_succ,
        List.getElem?_append_left hlen, List.getElem?_map, List.getElem?_eq_getElem hj,
        Option.map_some, tape_succ_lt input hj]
    · have hj_eq : j = input.length := by omega
      subst hj_eq
      have hlast : (⟨input.length + 1, hi⟩ : Fin (input.length + 2)) = Fin.last _ := rfl
      have hlen : (input.map TapeSymbol.sym).length ≤ input.length := by simp
      simp only [tapeWord, List.cons_append, List.getElem?_cons_succ,
        List.getElem?_append_right hlen, List.length_map, Nat.sub_self,
        List.getElem?_cons_zero, hlast, tape_last]

private theorem tr_toTwoWayNA_of_not_isHalted (a : TwoWayDA State Symbol) {input : List Symbol}
    {c : TwoWayDACfg State input} (h : ¬ c.IsHalted) :
    ∃ μ, (a.toTwoWayNA.toCfgNA (tapeWord input)).Tr
      (toNACfg c) μ (toNACfg (a.step input c)) := by
  have hlt : c.pos.val < input.length + 2 := by
    have hne : c.pos.val ≠ input.length + 2 := fun heq => h (Fin.ext heq)
    omega
  cases hdir : (a.tr c.state (tape input ⟨c.pos.val, hlt⟩)).2 with
  | right =>
    refine ⟨(tape input ⟨c.pos.val, hlt⟩, .pos), rfl, (getElem?_tapeWord input hlt).symm,
      ?_, ?_⟩
    · simp [toTwoWayNA, toNACfg, step, hlt, hdir, Direction.toSignType]
    · simp [toNACfg, step, hlt, hdir]
  | left =>
    have hne0 : c.pos.val ≠ 0 := by
      intro h0
      have hfin : (⟨c.pos.val, hlt⟩ : Fin (input.length + 2)) = 0 := Fin.ext h0
      rw [hfin, tape_zero, a.tr_leftEnd c.state] at hdir
      cases hdir
    refine ⟨(tape input ⟨c.pos.val, hlt⟩, .neg), rfl, (getElem?_tapeWord input hlt).symm,
      ?_, ?_⟩
    · simp [toTwoWayNA, toNACfg, step, hlt, hdir, Direction.toSignType]
    · simp only [toNACfg, step, hlt, ↓reduceDIte, hdir, SignType.cast]
      omega

private theorem eq_step_of_tr_toTwoWayNA (a : TwoWayDA State Symbol) {input : List Symbol}
    {c : TwoWayDACfg State input} {μ : TapeSymbol Symbol × SignType}
    {d' : TwoWayNACfg State (TapeSymbol Symbol)}
    (htr : (a.toTwoWayNA.toCfgNA (tapeWord input)).Tr (toNACfg c) μ d') :
    d' = toNACfg (a.step input c) := by
  rcases μ with ⟨x, m⟩
  obtain ⟨hlen, hx_val⟩ := TwoWayNA.getElem_of_tr htr rfl
  dsimp only [toNACfg] at hlen hx_val
  have hlt : c.pos.val < input.length + 2 := (length_tapeWord input).symm ▸ hlen
  have hx_eq : x = tape input ⟨c.pos.val, hlt⟩ := by
    have hget := getElem?_tapeWord input hlt
    rw [List.getElem?_eq_getElem hlen, hx_val] at hget
    exact Option.some.inj hget
  rcases d' with ⟨d_input, d_state, d_pos⟩
  obtain ⟨hinput, -, ⟨hstate, hm⟩, hpos⟩ := htr
  dsimp only [toNACfg] at hinput hstate hm hpos
  subst hinput
  subst hx_eq
  cases hdir : (a.tr c.state (tape input ⟨c.pos.val, hlt⟩)).2 <;>
  · rw [hdir] at hm
    subst hm
    simp only [Direction.toSignType, SignType.cast] at hpos
    simp only [toNACfg, step, hlt, ↓reduceDIte, hdir, hstate]
    congr 1
    apply Fin.ext
    dsimp only
    omega

private theorem exists_mTr_toTwoWayNA_run (a : TwoWayDA State Symbol) (input : List Symbol)
    (n : ℕ) :
    ∃ μs, (a.toTwoWayNA.toCfgNA (tapeWord input)).MTr
      (toNACfg (a.initCfg input)) μs (toNACfg (a.run input n)) := by
  induction n with
  | zero =>
    exact ⟨[], .refl⟩
  | succ n ih =>
    obtain ⟨μs, hmtr⟩ := ih
    rw [run_succ]
    by_cases h : (a.run input n).IsHalted
    · rw [a.step_of_isHalted h]
      exact ⟨μs, hmtr⟩
    · obtain ⟨μ, hstep⟩ := tr_toTwoWayNA_of_not_isHalted a h
      exact ⟨μs ++ [μ], LTS.MTr.stepR _ hmtr hstep⟩

private theorem eq_iterate_of_mTr_toTwoWayNA (a : TwoWayDA State Symbol) {input : List Symbol}
    {c : TwoWayDACfg State input} {μs : List (TapeSymbol Symbol × SignType)}
    {d' : TwoWayNACfg State (TapeSymbol Symbol)}
    (hmtr : (a.toTwoWayNA.toCfgNA (tapeWord input)).MTr (toNACfg c) μs d') :
    d' = toNACfg ((a.step input)^[μs.length] c) := by
  induction μs generalizing c with
  | nil =>
    rw [LTS.MTr.nil_iff] at hmtr
    exact hmtr.symm
  | cons μ μs ih =>
    obtain ⟨d₁, hstep, hmtr'⟩ := LTS.MTr.cons_iff.mp hmtr
    rw [eq_step_of_tr_toTwoWayNA a hstep] at hmtr'
    simpa only [List.length_cons, Function.iterate_succ_apply] using ih hmtr'

open Acceptor in
/-- A `TwoWayDA` accepts `input` iff its `TwoWayNA` rendering accepts the endmarker-delimited
word `.leftEnd :: input.map .sym ++ [.rightEnd]`. -/
theorem accepts_iff_toTwoWayNA (a : TwoWayDA State Symbol) (input : List Symbol) :
    Accepts a input ↔ Accepts a.toTwoWayNA (.leftEnd :: input.map .sym ++ [.rightEnd]) := by
  change (∃ n, (a.run input n).IsAccepting a) ↔
    ∃ μs, Accepts (a.toTwoWayNA.toCfgNA (tapeWord input)) μs
  constructor
  · rintro ⟨n, hhalt, hacc⟩
    obtain ⟨μs, hmtr⟩ := exists_mTr_toTwoWayNA_run a input n
    refine ⟨μs, toNACfg (a.initCfg input), ⟨rfl, rfl, rfl⟩,
      toNACfg (a.run input n), ⟨hacc, ?_⟩, hmtr⟩
    apply Fin.ext
    simp only [toNACfg, Fin.val_last, length_tapeWord]
    exact congrArg Fin.val hhalt
  · rintro ⟨μs, c₀, ⟨hstart, hpos0, hinput⟩, c', ⟨hacc, hlast⟩, hmtr⟩
    have hc₀ : c₀ = toNACfg (a.initCfg input) := by
      rcases c₀ with ⟨c_input, c_state, c_pos⟩
      dsimp only at hstart hpos0 hinput
      subst hinput
      have hs : c_state = a.start := hstart
      subst hs
      rw [hpos0]
      rfl
    rw [hc₀] at hmtr
    have hc' := eq_iterate_of_mTr_toTwoWayNA a hmtr
    refine ⟨μs.length, ?_, ?_⟩
    · rw [hc'] at hlast
      apply Fin.ext
      have hval := congrArg Fin.val hlast
      simp only [toNACfg, Fin.val_last, length_tapeWord] at hval
      simpa only [run, Fin.val_last] using hval
    · rw [hc'] at hacc
      exact hacc

end TwoWayDA

end Cslib.Automata
