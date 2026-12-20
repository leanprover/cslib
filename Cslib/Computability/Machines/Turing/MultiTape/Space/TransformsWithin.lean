/-
Copyright (c) 2026 Aviv Bar Natan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan
-/

module

public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic

/-!
# Transforming tapes within given cells

`MultiTapeTM.TransformsWithinCells tm d d' t S` is the run of a whole machine: from its initial
state on the tapes `d` to a halted configuration on the tapes `d'`, with the head of each work tape
`i` within the cells `S i`, where `Tapes` is a configuration without its state. The space of a run
is counted once, from `S`. The combinators come with a rule for it, such as
`TransformsWithinCells.seq` and `TransformsWithinCells.extendTapes`.

## Main definitions

* `Turing.MultiTapeTM.TransformsWithinCells`: a run from the initial state to a halted
  configuration.

## Main results

* `Turing.MultiTapeTM.computesInTimeAndSpace_iff_transformsWithinCells`: computing in time `t` and
  space `s` is transforming the initial tapes in `t` steps within at most `s` cells.
-/

@[expose] public section

namespace Turing

variable {k : ℕ} {Symbol State : Type*} {input : List Symbol}

namespace MultiTapeTM

variable {tm : MultiTapeTM k Symbol State} {t t' : ℕ} {S : Fin k → Finset ℤ}

/-- `tm` transforms the tapes `d` into the tapes `d'`: it runs from its initial state on `d` to a
halted configuration on `d'` in at most `t` steps, with its heads within `S`. -/
def TransformsWithinCells (tm : MultiTapeTM k Symbol State) (d d' : Tapes k Symbol input) (t : ℕ)
    (S : Fin k → Finset ℤ) : Prop :=
  tm.RunsWithinCells (d.cfg (some tm.q₀)) (d'.cfg none) t S

namespace TransformsWithinCells

variable {d d' : Tapes k Symbol input}

/-- The time bound and the cells of a transformation can be increased. -/
lemma mono {S' : Fin k → Finset ℤ} (h : tm.TransformsWithinCells d d' t S) (ht : t ≤ t')
    (hS : S ≤ S') : tm.TransformsWithinCells d d' t' S' :=
  SetRel.ReachesWithin.mono h ht fun _ hc i => hS i (hc i)

/-- A machine never reads its output, so a transformation can start with a word already on it. -/
lemma prependOutput (h : tm.TransformsWithinCells d d' t S) (pre : List Symbol) :
    tm.TransformsWithinCells { d with output := pre ++ d.output }
      { d' with output := pre ++ d'.output } t S :=
  SetRel.ReachesWithin.map (tm.prependOutputHom pre) h fun _ hd => hd

end TransformsWithinCells

/-- A machine computes `output` from `input` in time `t` and space `s` exactly when it transforms
its initial tapes into tapes with that output in at most `t` steps, within at most `s` cells. -/
theorem computesInTimeAndSpace_iff_transformsWithinCells {output : List Symbol} {t s : ℕ} :
    tm.ComputesInTimeAndSpace input output t s ↔
      ∃ d' S, tm.TransformsWithinCells (.init k input) d' t S ∧ d'.output = output ∧
        ∑ i, (S i).card ≤ s := by
  rw [computesInTimeAndSpace_iff_exists_runPath]
  constructor
  · rintro ⟨p, hh, hl, rfl, ht, hs⟩
    exact ⟨p.last.tapes, p.visitedByTapeHead, SetRel.reachesWithin_iff.mpr ⟨p, hh,
      Cfg.ext hl rfl rfl rfl rfl, ht, fun c hc i => p.mem_visitedByTapeHead.mpr ⟨c, hc, rfl⟩⟩,
      rfl, hs⟩
  · rintro ⟨d', S, h, rfl, hs⟩
    obtain ⟨(p : tm.RunPath input), hh, hl, ht, hS⟩ := SetRel.reachesWithin_iff.mp h
    exact ⟨p, hh, by rw [hl]; rfl, by rw [hl]; rfl, ht, (p.space_le_sum_card hS).trans hs⟩

end MultiTapeTM

end Turing
