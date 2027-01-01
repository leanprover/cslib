/-
Copyright (c) 2026 Aviv Bar Natan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan
-/

module

public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic

/-!
# Transforming tapes within given cells

A complete run of a machine starts in the initial state and ends in a halted configuration, so
its two ends are described by their tapes alone (`Tapes`, a configuration without its state). This
file defines `MultiTapeTM.TransformsWithinCells tm d d' t cells`: started on the tapes `d`, the
machine `tm` halts on the tapes `d'` after at most `t` steps, and the head of each work tape `i`
stays within `cells i`.

The bound on the heads is an interval of cells for each work tape. The number of cells only appears
in `computesInTimeAndSpace_iff_transformsWithinCells`, so the runs of combined machines compose
without arithmetic on space bounds, as in `TransformsWithinCells.seq` and
`TransformsWithinCells.extendTapes`.

## Main definitions

* `Turing.MultiTapeTM.TransformsWithinCells`: a run from the initial state on given tapes to a
  halted configuration on given tapes, with the work heads within given cells.

## Main results

* `Turing.MultiTapeTM.computesInTimeAndSpace_iff_transformsWithinCells`: a machine computes in time
  `t` and space `s` exactly when it transforms its initial tapes in at most `t` steps within at
  most `s` cells.
-/

@[expose] public section

namespace Turing

variable {k : ℕ} {Symbol State : Type*} {input : List Symbol}

namespace MultiTapeTM

variable {tm : MultiTapeTM k Symbol State} {t t' : ℕ} {cells : Fin k → NonemptyInterval ℤ}

/-- `tm.TransformsWithinCells d d' t cells`: started in its initial state on the tapes `d`, the
machine halts on the tapes `d'` after at most `t` steps, with the head of each work tape `i`
staying within `cells i`. -/
def TransformsWithinCells (tm : MultiTapeTM k Symbol State) (d d' : Tapes k Symbol input) (t : ℕ)
    (cells : Fin k → NonemptyInterval ℤ) : Prop :=
  tm.RunsWithinCells (d.cfg (some tm.q₀)) (d'.cfg none) t cells

namespace TransformsWithinCells

variable {d d' : Tapes k Symbol input}

/-- The time bound and the cells of a transformation can be enlarged independently. -/
lemma mono {cells' : Fin k → NonemptyInterval ℤ} (h : tm.TransformsWithinCells d d' t cells)
    (ht : t ≤ t') (hcells : cells ≤ cells') : tm.TransformsWithinCells d d' t' cells' :=
  MultiTapeNTM.RunsWithinCells.mono h ht hcells

/-- A machine never reads its output tape, so prepending a word to the output at both ends
preserves a transformation. -/
lemma prependOutput (h : tm.TransformsWithinCells d d' t cells) (pre : List Symbol) :
    tm.TransformsWithinCells { d with output := pre ++ d.output }
      { d' with output := pre ++ d'.output } t cells :=
  SetRel.ReachesWithin.map (tm.prependOutputHom pre) h fun _ hd => hd

end TransformsWithinCells

/-- A computation satisfies time and space bounds exactly when the machine transforms its initial
tapes into tapes with the required output within the time bound, with its heads within cells whose
total number is at most the space bound. -/
theorem computesInTimeAndSpace_iff_transformsWithinCells {output : List Symbol} {t s : ℕ} :
    tm.ComputesInTimeAndSpace input output t s ↔
      ∃ d' cells, tm.TransformsWithinCells (.init k input) d' t cells ∧ d'.output = output ∧
        ∑ i, Fintype.card (cells i) ≤ s := by
  rw [computesInTimeAndSpace_iff_exists_runPath]
  constructor
  · rintro ⟨p, hh, hl, rfl, ht, hs⟩
    exact ⟨p.last.tapes, p.visitedByTapeHead, SetRel.reachesWithin_iff.mpr ⟨p, hh,
      Cfg.ext hl rfl rfl rfl rfl, ht, fun c hc => p.workTapePos_mem_visitedByTapeHead hc⟩,
      rfl, hs⟩
  · rintro ⟨d', cells, h, rfl, hs⟩
    obtain ⟨(p : tm.RunPath input), hh, hl, ht, hcells⟩ := SetRel.reachesWithin_iff.mp h
    exact ⟨p, hh, by rw [hl]; rfl, by rw [hl]; rfl, ht, (p.space_le_sum hcells).trans hs⟩

end MultiTapeTM

end Turing
