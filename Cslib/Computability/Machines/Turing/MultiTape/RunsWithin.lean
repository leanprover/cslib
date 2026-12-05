/-
Copyright (c) 2026 Aviv Bar Natan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan
-/

module

public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
public import Cslib.Foundations.Relation.RelatesInSteps

/-!
# Runs within given cells

`MultiTapeNTM.RunsWithin ntm c c' t S` says that `ntm` runs from the configuration `c` to `c'` in
at most `t` steps, every step leading to a configuration whose head on each work tape `i` is within
the cells `S i`. It is `Relation.RelatesWithinSteps` for those steps, so runs compose by its lemmas
`refl`, `single`, `head`, `trans` and `map`, and the space of a run is counted once, from `S`.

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

variable {ntm : MultiTapeNTM k Symbol State} {c c' : Cfg k Symbol State input} {t : ℕ}
  {S : Fin k → Finset ℤ}

/-- `ntm` runs from `c` to `c'` in at most `t` steps, every step leading to a configuration whose
head on each work tape `i` is within `S i`. It is `Relation.RelatesWithinSteps` for such steps, so
runs compose by its lemmas `refl`, `single`, `head`, `trans` and `map`. -/
abbrev RunsWithin (ntm : MultiTapeNTM k Symbol State) (c c' : Cfg k Symbol State input) (t : ℕ)
    (S : Fin k → Finset ℤ) : Prop :=
  Relation.RelatesWithinSteps (fun c c' => ntm.Step c c' ∧ ∀ i, c'.workTapePos i ∈ S i) c c' t

/-- A path whose heads stay within `S` is a run within `S`. -/
lemma RunPath.runsWithin (p : ntm.RunPath input) (hS : ∀ c ∈ p, ∀ i, c.workTapePos i ∈ S i) :
    ntm.RunsWithin p.head p.last p.length S := by
  induction p using RelSeries.inductionOn' with
  | singleton c => exact .refl c
  | snoc p c h ih =>
    simpa using (ih fun d hd => hS d (RelSeries.mem_snoc.mpr (.inl hd))).trans
      (.single ⟨h, hS c (RelSeries.mem_snoc.mpr (.inr rfl))⟩)

namespace RunsWithin

/-- A run within `S` from a configuration with its heads in `S` is a path whose heads stay within
`S`. -/
lemma exists_runPath (h : ntm.RunsWithin c c' t S) (hc : ∀ i, c.workTapePos i ∈ S i) :
    ∃ p : ntm.RunPath input, p.head = c ∧ p.last = c' ∧ p.length ≤ t ∧
      ∀ d ∈ p, ∀ i, d.workTapePos i ∈ S i := by
  obtain ⟨m, hm, h⟩ := h
  induction h generalizing t with
  | refl => exact ⟨.singleton _ _, rfl, rfl, Nat.zero_le _, fun _ ⟨_, hd⟩ => hd ▸ hc⟩
  | tail _ c'' m _ hstep ih =>
    obtain ⟨p, hh, hl, hlen, hS⟩ := ih le_rfl
    exact ⟨p.snoc c'' (hl ▸ hstep.1), by simp [hh], by simp, by simp; lia, fun d hd =>
      (RelSeries.mem_snoc.mp hd).elim (hS d) fun e => e ▸ hstep.2⟩

/-- A run takes its steps from running configurations, since a halted configuration steps only to
itself. -/
lemma running (h : ntm.RunsWithin c c' t S) :
    Relation.RelatesWithinSteps
      (fun c c' => (c, c') ∈ ntm.runningStepRel input ∧ ∀ i, c'.workTapePos i ∈ S i) c c' t := by
  obtain ⟨m, hm, h⟩ := h
  induction h generalizing t with
  | refl => exact .mono hm (.refl _)
  | tail b b' m _ hstep ih =>
    by_cases hb : b.Halted
    · exact (step_of_halt hb).mp hstep.1 ▸ ih (Nat.le_of_succ_le hm)
    · exact .mono hm ((ih le_rfl).trans (.single ⟨⟨hb, hstep.1⟩, hstep.2⟩))

/-- The time bound and the cells of a run can be increased. -/
lemma mono {t' : ℕ} {S' : Fin k → Finset ℤ} (h : ntm.RunsWithin c c' t S) (ht : t ≤ t')
    (hS : ∀ i, S i ⊆ S' i) : ntm.RunsWithin c c' t' S' :=
  Relation.RelatesWithinSteps.mono ht <| h.map id fun _ _ hc => ⟨hc.1, fun i => hS i (hc.2 i)⟩

/-- Along a run the input head moves at most one position to the right per step. -/
lemma inputPos_le (h : ntm.RunsWithin c c' t S) : (c'.inputPos : ℕ) ≤ c.inputPos + t :=
  h.apply_le_apply_add (fun c => c.inputPos) fun a b ⟨hab, _⟩ => by
    unfold Step at hab
    split at hab
    · exact hab ▸ Nat.le_succ _
    · obtain ⟨action, -, rfl⟩ := hab
      exact val_moveInputPos_le _ _

end RunsWithin

/-- `ntm` transforms the tapes `d` into the tapes `d'`: it runs from its initial state on `d` to a
halted configuration on `d'` in at most `t` steps, every step leading to heads within `S`. -/
def TransformsWithin (ntm : MultiTapeNTM k Symbol State) (d d' : Tapes k Symbol input) (t : ℕ)
    (S : Fin k → Finset ℤ) : Prop :=
  ntm.RunsWithin (d.cfg (some ntm.q₀)) (d'.cfg none) t S

namespace TransformsWithin

variable {d d' : Tapes k Symbol input}

/-- The time bound and the cells of a transformation can be increased. -/
lemma mono {t' : ℕ} {S' : Fin k → Finset ℤ} (h : ntm.TransformsWithin d d' t S) (ht : t ≤ t')
    (hS : ∀ i, S i ⊆ S' i) : ntm.TransformsWithin d d' t' S' :=
  RunsWithin.mono h ht hS

/-- A machine never reads its output, so a transformation can start with a word already on it. -/
lemma prependOutput (h : ntm.TransformsWithin d d' t S) (pre : List Symbol) :
    ntm.TransformsWithin ⟨d.inputPos, d.workTapes, d.workTapePos, pre ++ d.output⟩
      ⟨d'.inputPos, d'.workTapes, d'.workTapePos, pre ++ d'.output⟩ t S :=
  h.map (ntm.prependOutputHom pre) fun _ _ hc => ⟨(ntm.prependOutputHom pre).map_rel hc.1, hc.2⟩

/-- The heads end within the cells of a transformation, since it takes at least one step. -/
lemma workTapePos_mem (h : ntm.TransformsWithin d d' t S) (i : Fin k) :
    d'.workTapePos i ∈ S i := by
  obtain ⟨m, -, h⟩ := h
  cases h with
  | tail _ _ _ _ hstep => exact hstep.2 i

end TransformsWithin

end MultiTapeNTM

/-- A machine computes `output` from `input` in time `t` and space `s` exactly when it transforms
its initial tapes into tapes with that output in at most `t` steps, within cells that contain the
starting cells and are at most `s` in total. -/
theorem MultiTapeTM.computesInTimeAndSpace_iff_transformsWithin {tm : MultiTapeTM k Symbol State}
    {output : List Symbol} {t s : ℕ} :
    tm.ComputesInTimeAndSpace input output t s ↔
      ∃ d' S, tm.TransformsWithin (.init k input) d' t S ∧ d'.output = output ∧
        (∀ i, 0 ∈ S i) ∧ ∑ i, (S i).card ≤ s := by
  rw [computesInTimeAndSpace_iff_exists_runPath]
  constructor
  · rintro ⟨p, hh, hl, rfl, ht, hs⟩
    have h := p.runsWithin fun c hc i => p.mem_visitedByTapeHead.mpr ⟨c, hc, rfl⟩
    rw [hh, show p.last = p.last.tapes.cfg none from Cfg.ext hl rfl rfl rfl rfl] at h
    exact ⟨_, _, Relation.RelatesWithinSteps.mono ht h, rfl,
      fun i => p.mem_visitedByTapeHead.mpr ⟨_, p.head_mem, by rw [hh]; rfl⟩, hs⟩
  · rintro ⟨d', S, h, rfl, h0, hs⟩
    obtain ⟨p, hh, hl, ht, hS⟩ := h.exists_runPath h0
    exact ⟨p, hh, by rw [hl]; rfl, by rw [hl]; rfl, ht, (p.space_le_sum_card hS).trans hs⟩

end Turing
