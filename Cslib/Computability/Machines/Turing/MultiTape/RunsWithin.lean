/-
Copyright (c) 2026 Aviv Bar Natan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan
-/

module

public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic

/-!
# Runs within given cells

`MultiTapeNTM.RunsWithin ntm c c' t C` says that `ntm` runs from the configuration `c` to `c'` in
at most `t` steps through configurations in `C`: it is `SetRel.ReachesWithin` for the step
relation of `ntm`, and composes by its rules.

`MultiTapeNTM.TransformsWithin ntm d d' t S` is the run of a whole machine: from its initial state
on the tapes `d` to a halted configuration on the tapes `d'`, with the head of each work tape `i`
within the cells `S i`, where `Tapes` is a configuration without its state. The space of a run is
counted once, from `S`. The combinators come with a rule for it, such as `TransformsWithin.seq` and
`TransformsWithin.extendTapes`.

## Main definitions

* `Turing.Tapes`: a configuration without its state.
* `Turing.MultiTapeNTM.RunsWithin`: a run between two configurations, within given
  configurations.
* `Turing.MultiTapeNTM.TransformsWithin`: a run from the initial state to a halted configuration.

## Main results

* `Turing.MultiTapeTM.computesInTimeAndSpace_iff_transformsWithin`: computing in time `t` and space
  `s` is transforming the initial tapes in `t` steps within at most `s` cells.
-/

@[expose] public section

namespace Turing

variable {k : ℕ} {Symbol State : Type*} {input : List Symbol}

/-- The tapes of a configuration: everything but the state. -/
@[ext]
structure Tapes (k : ℕ) (Symbol : Type*) (input : List Symbol) where
  /-- the position of the input head, shifted by one -/
  inputPos : Fin (input.length + 2)
  /-- the work tapes -/
  workTapes : Fin k → ℤ → Option Symbol
  /-- the positions of the heads on the work tapes -/
  workTapePos : Fin k → ℤ
  /-- the contents of the write-only output tape -/
  output : List Symbol

/-- The configuration with the tapes `d` and the state `q`. -/
@[simps -fullyApplied]
def Tapes.cfg (d : Tapes k Symbol input) (q : Option State) : Cfg k Symbol State input :=
  ⟨q, d.inputPos, d.workTapes, d.workTapePos, d.output⟩

/-- The tapes of a configuration. -/
@[simps -fullyApplied]
def Cfg.tapes (c : Cfg k Symbol State input) : Tapes k Symbol input :=
  ⟨c.inputPos, c.workTapes, c.workTapePos, c.output⟩

/-- The tapes a machine starts on. -/
@[simps -fullyApplied]
def Tapes.init (k : ℕ) (input : List Symbol) : Tapes k Symbol input :=
  ⟨1, fun _ _ => none, fun _ => 0, []⟩

namespace MultiTapeNTM

variable {k' : ℕ} {State' : Type*} {input' : List Symbol} {ntm : MultiTapeNTM k Symbol State}
  {ntm' : MultiTapeNTM k' Symbol State'} {c c' c'' : Cfg k Symbol State input} {t t' : ℕ}
  {C : Set (Cfg k Symbol State input)} {C' : Set (Cfg k' Symbol State' input')}
  {S : Fin k → Finset ℤ}

/-- `ntm` runs from `c` to `c'` in at most `t` steps through configurations in `C`. -/
abbrev RunsWithin (ntm : MultiTapeNTM k Symbol State) (c c' : Cfg k Symbol State input) (t : ℕ)
    (C : Set (Cfg k Symbol State input)) : Prop :=
  (ntm.stepRel input).ReachesWithin c c' t C

/-- A homomorphism from the running steps maps a run to a halted configuration to a run. -/
lemma RunsWithin.mapRunning (f : (ntm.runningStepRel input).Hom (ntm'.stepRel input'))
    (h : ntm.RunsWithin c c' t C) (hc' : c'.Halted) (hf : Set.MapsTo f C C') :
    ntm'.RunsWithin (f c) (f c') t C' :=
  let ⟨p, hh, hl, ht, hp⟩ := h
  let ⟨q, hqh, hql, hqt, hq⟩ := RunPath.exists_running p (hl ▸ hc')
  ⟨q.map f, by simp [hqh, hh], by simp [hql, hl], hqt.trans ht, fun _ hd =>
    let ⟨d, hd, e⟩ := RelSeries.exists_of_mem_map hd
    e ▸ hf (hp d (hq d hd))⟩

/-- `ntm` transforms the tapes `d` into the tapes `d'`: it runs from its initial state on `d` to a
halted configuration on `d'` in at most `t` steps, with its heads within `S`. -/
def TransformsWithin (ntm : MultiTapeNTM k Symbol State) (d d' : Tapes k Symbol input) (t : ℕ)
    (S : Fin k → Finset ℤ) : Prop :=
  ntm.RunsWithin (d.cfg (some ntm.q₀)) (d'.cfg none) t {c | ∀ i, c.workTapePos i ∈ S i}

namespace TransformsWithin

variable {d d' : Tapes k Symbol input}

/-- The time bound and the cells of a transformation can be increased. -/
lemma mono {S' : Fin k → Finset ℤ} (h : ntm.TransformsWithin d d' t S) (ht : t ≤ t')
    (hS : ∀ i, S i ⊆ S' i) : ntm.TransformsWithin d d' t' S' :=
  SetRel.ReachesWithin.mono h ht fun _ hc i => hS i (hc i)

/-- A machine never reads its output, so a transformation can start with a word already on it. -/
lemma prependOutput (h : ntm.TransformsWithin d d' t S) (pre : List Symbol) :
    ntm.TransformsWithin ⟨d.inputPos, d.workTapes, d.workTapePos, pre ++ d.output⟩
      ⟨d'.inputPos, d'.workTapes, d'.workTapePos, pre ++ d'.output⟩ t S :=
  SetRel.ReachesWithin.map (ntm.prependOutputHom pre) h fun _ hd => hd

end TransformsWithin

end MultiTapeNTM

/-- A machine computes `output` from `input` in time `t` and space `s` exactly when it transforms
its initial tapes into tapes with that output in at most `t` steps, within at most `s` cells. -/
theorem MultiTapeTM.computesInTimeAndSpace_iff_transformsWithin {tm : MultiTapeTM k Symbol State}
    {output : List Symbol} {t s : ℕ} :
    tm.ComputesInTimeAndSpace input output t s ↔
      ∃ d' S, tm.TransformsWithin (.init k input) d' t S ∧ d'.output = output ∧
        ∑ i, (S i).card ≤ s := by
  rw [computesInTimeAndSpace_iff_exists_runPath]
  constructor
  · rintro ⟨p, hh, hl, rfl, ht, hs⟩
    exact ⟨p.last.tapes, p.visitedByTapeHead, ⟨p, hh, Cfg.ext hl rfl rfl rfl rfl, ht,
      fun c hc i => p.mem_visitedByTapeHead.mpr ⟨c, hc, rfl⟩⟩, rfl, hs⟩
  · rintro ⟨d', S, ⟨(p : tm.RunPath input), hh, hl, ht, hS⟩, rfl, hs⟩
    exact ⟨p, hh, by rw [hl]; rfl, by rw [hl]; rfl, ht, (p.space_le_sum_card hS).trans hs⟩

end Turing
