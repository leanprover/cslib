/-
Copyright (c) 2026 Aviv Bar Natan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan
-/

module

public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic

/-!
# Runs within given cells

`MultiTapeNTM.RunsWithin ntm c c' t S` says that `ntm` runs from the configuration `c` to `c'` in
at most `t` steps with the head of each work tape `i` within the cells `S i`: there is a run path
from `c` to `c'` of length at most `t` whose configurations have their heads in `S`. Runs compose
by `refl`, `single`, `head`, `trans` and `map`, and the space of a run is counted once, from `S`.

`MultiTapeNTM.TransformsWithin ntm d d' t S` is the run of a whole machine: from its initial state
on the tapes `d` to a halted configuration on the tapes `d'`, where `Tapes` is a configuration
without its state. The combinators come with a rule for it, such as `TransformsWithin.seq` and
`TransformsWithin.extendTapes`.

## Main definitions

* `Turing.Tapes`: a configuration without its state.
* `Turing.MultiTapeNTM.RunsWithin`: a run between two configurations, within given cells.
* `Turing.MultiTapeNTM.TransformsWithin`: a run from the initial state to a halted configuration.

## Main results

* `Turing.MultiTapeNTM.RunPath.runsWithin` and `Turing.MultiTapeNTM.RunsWithin.exists_runPath`: a
  run path is a run within the cells it visits, and a run within cells is a run path.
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
  {S : Fin k → Finset ℤ} {S' : Fin k' → Finset ℤ}

/-- `ntm` runs from `c` to `c'` in at most `t` steps, the head of each work tape `i` staying within
`S i`: there is a run path from `c` to `c'` of length at most `t` whose configurations all have
their heads within `S`. -/
def RunsWithin (ntm : MultiTapeNTM k Symbol State) (c c' : Cfg k Symbol State input) (t : ℕ)
    (S : Fin k → Finset ℤ) : Prop :=
  ∃ p : ntm.RunPath input, p.head = c ∧ p.last = c' ∧ p.length ≤ t ∧
    ∀ d ∈ p, ∀ i, d.workTapePos i ∈ S i

/-- A path whose heads stay within `S` is a run within `S`. -/
lemma RunPath.runsWithin (p : ntm.RunPath input) (hS : ∀ c ∈ p, ∀ i, c.workTapePos i ∈ S i) :
    ntm.RunsWithin p.head p.last p.length S :=
  ⟨p, rfl, rfl, le_rfl, hS⟩

namespace RunsWithin

/-- A run starts with its heads within its cells. -/
lemma head_mem (h : ntm.RunsWithin c c' t S) (i : Fin k) : c.workTapePos i ∈ S i :=
  let ⟨p, hh, _, _, hS⟩ := h
  hh ▸ hS _ p.head_mem i

/-- A run ends with its heads within its cells. -/
lemma last_mem (h : ntm.RunsWithin c c' t S) (i : Fin k) : c'.workTapePos i ∈ S i :=
  let ⟨p, _, hl, _, hS⟩ := h
  hl ▸ hS _ p.last_mem i

/-- A configuration with its heads in `S` runs to itself in no steps. -/
lemma refl (h : ∀ i, c.workTapePos i ∈ S i) : ntm.RunsWithin c c 0 S :=
  ⟨.singleton _ c, rfl, rfl, le_rfl, fun _ ⟨_, hd⟩ => hd ▸ h⟩

/-- A step between configurations with their heads in `S` is a run of one step. -/
lemma single (h : ntm.Step c c') (hc : ∀ i, c.workTapePos i ∈ S i)
    (hc' : ∀ i, c'.workTapePos i ∈ S i) : ntm.RunsWithin c c' 1 S :=
  ⟨(RelSeries.singleton _ c).snoc c' (show ((RelSeries.singleton _ c).last, c') ∈ _ from h),
    by simp, by simp, by simp, fun _ hd => by
    rcases RelSeries.mem_snoc.mp hd with ⟨_, rfl⟩ | rfl <;> assumption⟩

/-- Runs compose, the times adding. -/
lemma trans (h : ntm.RunsWithin c c' t S) (h' : ntm.RunsWithin c' c'' t' S) :
    ntm.RunsWithin c c'' (t + t') S :=
  let ⟨p, hh, hl, ht, hp⟩ := h
  let ⟨q, hh', hl', ht', hq⟩ := h'
  ⟨p.smash q (hl.trans hh'.symm), by simp [hh], by simp [hl'], by simp; lia,
    fun _ hd => (RelSeries.mem_or_mem_of_mem_smash hd).elim (hp _) (hq _)⟩

/-- A step from a configuration with its heads in `S`, followed by a run, is a run. -/
lemma head (h : ntm.Step c c') (hc : ∀ i, c.workTapePos i ∈ S i)
    (h' : ntm.RunsWithin c' c'' t S) : ntm.RunsWithin c c'' (t + 1) S :=
  Nat.add_comm 1 t ▸ (single h hc h'.head_mem).trans h'

/-- The time bound and the cells of a run can be increased. -/
lemma mono {S' : Fin k → Finset ℤ} (h : ntm.RunsWithin c c' t S) (ht : t ≤ t')
    (hS : ∀ i, S i ⊆ S' i) : ntm.RunsWithin c c' t' S' :=
  let ⟨p, hh, hl, hp, hc⟩ := h
  ⟨p, hh, hl, hp.trans ht, fun c hc' i => hS i (hc c hc' i)⟩

/-- A homomorphism of step relations maps runs to runs, if it takes heads in `S` to heads in
`S'`. -/
lemma map (f : (ntm.stepRel input).Hom (ntm'.stepRel input')) (h : ntm.RunsWithin c c' t S)
    (hS : ∀ d : Cfg k Symbol State input, (∀ i, d.workTapePos i ∈ S i) →
      ∀ i, (f d).workTapePos i ∈ S' i) :
    ntm'.RunsWithin (f c) (f c') t S' :=
  let ⟨p, hh, hl, ht, hp⟩ := h
  ⟨p.map f, by simp [hh], by simp [hl], ht, fun _ hd =>
    let ⟨d, hd, e⟩ := RelSeries.exists_of_mem_map hd
    e ▸ hS d (hp d hd)⟩

/-- A homomorphism from the running steps maps a run to a halted configuration to a run. -/
lemma mapRunning (f : (ntm.runningStepRel input).Hom (ntm'.stepRel input'))
    (h : ntm.RunsWithin c c' t S) (hc' : c'.Halted)
    (hS : ∀ d : Cfg k Symbol State input, (∀ i, d.workTapePos i ∈ S i) →
      ∀ i, (f d).workTapePos i ∈ S' i) :
    ntm'.RunsWithin (f c) (f c') t S' :=
  let ⟨p, hh, hl, ht, hp⟩ := h
  let ⟨q, hqh, hql, hqt, hq⟩ := p.exists_running (hl ▸ hc')
  ⟨q.map f, by simp [hqh, hh], by simp [hql, hl], hqt.trans ht, fun _ hd =>
    let ⟨d, hd, e⟩ := RelSeries.exists_of_mem_map hd
    e ▸ hS d (hp d (hq d hd))⟩

end RunsWithin

/-- `ntm` transforms the tapes `d` into the tapes `d'`: it runs from its initial state on `d` to a
halted configuration on `d'` in at most `t` steps, with its heads within `S`. -/
def TransformsWithin (ntm : MultiTapeNTM k Symbol State) (d d' : Tapes k Symbol input) (t : ℕ)
    (S : Fin k → Finset ℤ) : Prop :=
  ntm.RunsWithin (d.cfg (some ntm.q₀)) (d'.cfg none) t S

namespace TransformsWithin

variable {d d' : Tapes k Symbol input}

/-- The time bound and the cells of a transformation can be increased. -/
lemma mono {S' : Fin k → Finset ℤ} (h : ntm.TransformsWithin d d' t S) (ht : t ≤ t')
    (hS : ∀ i, S i ⊆ S' i) : ntm.TransformsWithin d d' t' S' :=
  RunsWithin.mono h ht hS

/-- A machine never reads its output, so a transformation can start with a word already on it. -/
lemma prependOutput (h : ntm.TransformsWithin d d' t S) (pre : List Symbol) :
    ntm.TransformsWithin ⟨d.inputPos, d.workTapes, d.workTapePos, pre ++ d.output⟩
      ⟨d'.inputPos, d'.workTapes, d'.workTapePos, pre ++ d'.output⟩ t S :=
  h.map (ntm.prependOutputHom pre) fun _ hd => hd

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
  · rintro ⟨d', S, ⟨p, hh, hl, ht, hS⟩, rfl, hs⟩
    exact ⟨p, hh, by rw [hl]; rfl, by rw [hl]; rfl, ht, (p.space_le_sum_card hS).trans hs⟩

end Turing
