/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module

public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.WordsCfg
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
  staying within `[-1, p]`, and the special cases
  `Turing.MultiTapeTM.transformsWithin_rewindWork_none` (nothing is written) and
  `Turing.MultiTapeTM.transformsWithin_rewindWork_erase` (the whole word is erased).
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
lemma runsWithin_scan {l : ℕ} (ht : ∀ z : ℤ, 0 ≤ z → z < l → t z ≠ none) (h0 : t (-1) = none) :
    (rewindWork Symbol write).RunsWithin ⟨some .scan, ip, fun _ => t, fun _ => (l : ℤ) - 1, out⟩
      ⟨none, ip, fun _ z => if 0 ≤ z ∧ z < l then write.getD (t z) else t z, fun _ => 0, out⟩
      (l + 1) fun _ => Finset.Icc (-1) (l : ℤ) := by
  induction l generalizing t with
  | zero =>
    refine .single ⟨step_iff.mpr ?_, by simp⟩
    rw [step_scan_none (by simpa using h0)]
    simp [show ∀ z : ℤ, ¬(0 ≤ z ∧ z < 0) by omega]
  | succ l ih =>
    obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp (ht l (by lia) (by push_cast; lia))
    have hne (z : ℤ) (hz : z < l) : write.elim t (Function.update t l) z = t z := by
      cases write <;> simp [Function.update_of_ne hz.ne]
    have h := ih (t := write.elim t (Function.update t l))
      (fun z hz hzl => hne z hzl ▸ ht z hz (by push_cast; lia)) ((hne _ (by lia)).trans h0)
    rw [show (fun (_ : Fin 1) (z : ℤ) => if 0 ≤ z ∧ z < l then
        write.getD (write.elim t (Function.update t l) z) else
        write.elim t (Function.update t l) z) =
      fun _ z => if 0 ≤ z ∧ z < ((l + 1 : ℕ) : ℤ) then write.getD (t z) else t z from
      funext₂ fun _ z => by
        cases write with
        | none => simp
        | some c =>
          simp only [Option.elim_some, Function.update_apply, Option.getD_some]
          split_ifs <;> first | rfl | omega] at h
    refine .head ⟨step_iff.mpr ?_, by simp; lia⟩ <|
      h.mono le_rfl fun _ => Finset.Icc_subset_Icc_right (by simp)
    rw [show ((l + 1 : ℕ) : ℤ) - 1 = l by omega]
    exact step_scan_some hs

end RewindWork

open RewindWork in
/-- **The run of the one-tape machine that rewinds its head.** Started with the tape holding a word
`w` and the head at a position `p ≤ w.length`, inside the word or at the frontier just past it,
the machine halts after `p + 2` steps with the head back at position `0`, `write` applied to the
cells `0, …, p - 1` and nothing else changed. Its head stays within the cells `-1, …, p`. -/
public theorem transformsWithin_rewindWork (write : Option (Option Symbol))
    (ip : Fin (input.length + 2)) (t : ℤ → Option Symbol) (out : List Symbol) {w : List Symbol}
    (hw : t = tapeOfList w) {p : ℕ} (hp : p ≤ w.length) :
    (rewindWork Symbol write).TransformsWithin ⟨ip, fun _ => t, fun _ => p, out⟩
      ⟨ip, fun _ z => if 0 ≤ z ∧ z < p then write.getD (t z) else t z, fun _ => 0, out⟩ (p + 2)
      fun _ => Finset.Icc (-1) (p : ℤ) :=
  .head ⟨step_iff.mpr step_start, by simp⟩ <| runsWithin_scan
    (fun z hz hzp => by
      rw [hw, show z = (z.toNat : ℤ) by lia, tapeOfList_ofNat]
      exact (List.getElem?_eq_getElem (by lia)).trans_ne (Option.some_ne_none _))
    (by simp [hw]; rfl)

/-- **Rewinding without writing** changes nothing but the position of the head. -/
public theorem transformsWithin_rewindWork_none (ip : Fin (input.length + 2))
    (t : ℤ → Option Symbol) (out : List Symbol) {w : List Symbol} (hw : t = tapeOfList w) {p : ℕ}
    (hp : p ≤ w.length) :
    (rewindWork Symbol).TransformsWithin ⟨ip, fun _ => t, fun _ => p, out⟩
      ⟨ip, fun _ => t, fun _ => 0, out⟩ (p + 2) fun _ => Finset.Icc (-1) (p : ℤ) := by
  simpa using transformsWithin_rewindWork none ip t out hw hp

/-- **Rewinding while erasing** from the frontier of the word leaves the tape blank. -/
public theorem transformsWithin_rewindWork_erase (ip : Fin (input.length + 2)) (w : List Symbol)
    (out : List Symbol) :
    (rewindWork Symbol (some none)).TransformsWithin
      ⟨ip, fun _ => tapeOfList w, fun _ => w.length, out⟩ ⟨ip, fun _ _ => none, fun _ => 0, out⟩
      (w.length + 2) fun _ => Finset.Icc (-1) (w.length : ℤ) := by
  have h := transformsWithin_rewindWork (some none) ip _ out rfl (le_refl w.length)
  rwa [show (fun (_ : Fin 1) (z : ℤ) => if 0 ≤ z ∧ z < w.length then
      (some none : Option (Option Symbol)).getD (tapeOfList w z) else tapeOfList w z) =
    fun _ _ => none from funext₂ fun _ z => by
      split_ifs with hz
      · rfl
      · rw [tapeOfList_eq_none_iff]
        omega] at h

end Turing.MultiTapeTM
