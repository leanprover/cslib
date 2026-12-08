/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger, Aviv Bar Natan
-/

module

public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.WordsCfg
public import Cslib.Computability.Machines.Turing.MultiTape.Space.TransformsWithin
public import Cslib.Computability.Machines.Turing.MultiTape.TapeLemmas

/-!
# A machine that rewinds a work-tape head

A machine that moves the head of its work tape to the left end of its contents and halts. It
optionally writes a certain symbol to or clears the cells it moves over while traveling to the
left. The input tape is not modified. This machine can be run between two phases of a computation
to re-normalise a work-tape head without disturbing anything else.

In its initial state `start` the machine takes one unconditional step left, into state `scan`. In
state `scan` it walks left over symbols, writing `write` to every cell it leaves; on the first
blank it moves the head right and halts. By default `write` is `none` and the machine writes
nothing; with `write := some none` it erases the part of the word it walks over.

This is a one-tape machine; to rewind tape `i` of a `k`-tape machine, place it there with
`Turing.MultiTapeTM.tapeEmb` and transport its run with
`Turing.MultiTapeNTM.TransformsWithin.extendTapes`. The input head, the output and every other
tape are then untouched by construction.

## Main results

* `Turing.MultiTapeTM.rewindWork`: the one-tape machine that rewinds its head to the start of its
  word.
* `Turing.MultiTapeTM.transformsWithin_rewindWork`: its run from the initial state, with the head
  staying within `[-1, p]`.
-/

namespace Turing.MultiTapeTM

variable {k : ℕ} {Symbol : Type*} {input : List Symbol}

/-- The control states of the work-tape-rewinding machine: `start` takes one unconditional step
left, `scan` walks left towards the start of the word. -/
public inductive RewindWorkState : Type
  | start
  | scan
  deriving DecidableEq

public instance : Fintype RewindWorkState := ⟨{.start, .scan}, fun q => by cases q <;> simp⟩

/-- The one-tape rewinding machine. In state `start` it moves its head left, unconditionally, and
enters state `scan`. In state `scan` it writes `write` over a symbol and moves left, staying in
`scan`; on the first blank it moves right and halts. The input head never moves and nothing is
ever output. -/
public def rewindWork (Symbol : Type*) (write : Option (Option Symbol) := none) :
    MultiTapeTM 1 Symbol RewindWorkState :=
  ofTr .start fun q _ work =>
    match q, work 0 with
    | .start, _ => ⟨0, fun _ => (none, -1), none, some .scan⟩
    | .scan, some _ => ⟨0, fun _ => (write, -1), none, some .scan⟩
    | .scan, none => ⟨0, fun _ => (none, 1), none, none⟩

namespace RewindWork

variable {write : Option (Option Symbol)} {ip : Fin (input.length + 2)} {t : ℤ → Option Symbol}
  {out : List Symbol} {p : ℤ}

/-- Moving the head left in state `start`, unconditionally, entering `scan`. -/
lemma step_start :
    (rewindWork Symbol write).step ⟨some .start, ip, fun _ => t, fun _ => p, out⟩ =
      ⟨some .scan, ip, fun _ => t, fun _ => p - 1, out⟩ := by
  rw [step_of_state rfl]
  simp [rewindWork, Action.apply, sub_eq_add_neg]

/-- Walking left in state `scan`: over a symbol the machine writes `write` and the head moves left,
staying in `scan`. -/
lemma step_scan_some {s : Symbol} (hs : t p = some s) :
    (rewindWork Symbol write).step ⟨some .scan, ip, fun _ => t, fun _ => p, out⟩ =
      ⟨some .scan, ip, fun _ => write.elim t (Function.update t p), fun _ => p - 1, out⟩ := by
  rw [step_of_state rfl]
  cases write <;> simp [rewindWork, Action.apply, Cfg.workTapeSymbols, hs, sub_eq_add_neg]

/-- Halting in state `scan`: on the first blank — the cell at position `-1` — the head moves right
and the machine halts. -/
lemma step_scan_none (hs : t p = none) :
    (rewindWork Symbol write).step ⟨some .scan, ip, fun _ => t, fun _ => p, out⟩ =
      ⟨none, ip, fun _ => t, fun _ => p + 1, out⟩ := by
  rw [step_of_state rfl]
  simp [rewindWork, Action.apply, Cfg.workTapeSymbols, hs]

/-- The scanning phase: from `scan` at cell `l - 1`, with symbols on the cells `0, …, l - 1` and a
blank on cell `-1`, the machine walks left to cell `-1`, writing `write` to the cells it leaves,
moves right and halts. -/
lemma runsWithin_scan {l : ℕ} {t' : ℤ → Option Symbol}
    (ht : ∀ z : ℤ, 0 ≤ z → z < l → t z ≠ none) (h0 : t (-1) = none)
    (ht' : ∀ z, t' z = if 0 ≤ z ∧ z < l then write.getD (t z) else t z) :
    (rewindWork Symbol write).RunsWithin ⟨some .scan, ip, fun _ => t, fun _ => (l : ℤ) - 1, out⟩
      ⟨none, ip, fun _ => t', fun _ => 0, out⟩ (l + 1)
      {c | ∀ i, c.workTapePos i ∈ Finset.Icc (-1) (l : ℤ)} := by
  induction l generalizing t with
  | zero =>
    obtain rfl : t' = t := funext fun z => by simpa [show ¬(0 ≤ z ∧ z < 0) by omega] using ht' z
    refine .single (mem_stepRel_iff.mpr ?_) (by simp) (by simp)
    rw [step_scan_none (by simpa using h0)]
    simp
  | succ l ih =>
    obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp (ht l (by lia) (by push_cast; lia))
    have hne (z : ℤ) (hz : z < l) : write.elim t (Function.update t l) z = t z := by
      cases write <;> simp [Function.update_of_ne hz.ne]
    refine .head (mem_stepRel_iff.mpr ?_) (by simp) <|
      (ih (fun z hz hzl => hne z hzl ▸ ht z hz (by push_cast; lia)) ((hne _ (by lia)).trans h0)
        fun z => by rw [ht' z]; (cases write <;> simp [Function.update_apply]); grind).mono le_rfl
          fun _ hc i => Finset.Icc_subset_Icc_right (by simp) (hc i)
    rw [show ((l + 1 : ℕ) : ℤ) - 1 = l by omega]
    exact step_scan_some hs

end RewindWork

open RewindWork in
/-- **The run of the one-tape machine that rewinds its head.** Started with the tape holding a word
`w` and the head at a position `p ≤ w.length`, inside the word or at the frontier just past it,
the machine halts after `p + 2` steps with the head back at position `0`, on the tape `t'`: `write`
applied to the cells `0, …, p - 1` and nothing else changed. Its head stays within the cells
`-1, …, p`. -/
public theorem transformsWithin_rewindWork (write : Option (Option Symbol))
    (ip : Fin (input.length + 2)) (out : List Symbol) {w : List Symbol} {p : ℕ}
    (hp : p ≤ w.length) {t' : ℤ → Option Symbol}
    (ht' : ∀ z, t' z = if 0 ≤ z ∧ z < p then write.getD (tapeOfList w z) else tapeOfList w z) :
    (rewindWork Symbol write).TransformsWithin ⟨ip, fun _ => tapeOfList w, fun _ => p, out⟩
      ⟨ip, fun _ => t', fun _ => 0, out⟩ (p + 2) fun _ => Finset.Icc (-1) (p : ℤ) :=
  .head (mem_stepRel_iff.mpr step_start) (by simp) <| runsWithin_scan (t := tapeOfList w)
    (fun z hz hzp => mt (tapeOfList_eq_none_iff w z).mp (by lia))
    ((tapeOfList_eq_none_iff w _).mpr (.inl (by lia))) ht'

end Turing.MultiTapeTM
