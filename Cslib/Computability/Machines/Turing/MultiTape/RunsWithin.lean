/-
Copyright (c) 2026 Aviv Bar Natan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan
-/

module

public import Cslib.Computability.Machines.Turing.MultiTape.Nondeterministic

/-!
# Runs within given configurations

`MultiTapeNTM.RunsWithin ntm c c' t C` says that `ntm` runs from the configuration `c` to `c'` in
at most `t` steps through configurations in `C`: it is `SetRel.ReachesWithin` for the step
relation of `ntm`, and composes by its rules.

## Main definitions

* `Turing.MultiTapeNTM.RunsWithin`: a run between two configurations, within given
  configurations.
-/

@[expose] public section

namespace Turing.MultiTapeNTM

variable {k k' : ℕ} {Symbol State State' : Type*} {input input' : List Symbol}
  {ntm : MultiTapeNTM k Symbol State} {ntm' : MultiTapeNTM k' Symbol State'}
  {c c' : Cfg k Symbol State input} {t : ℕ}
  {C : Set (Cfg k Symbol State input)} {C' : Set (Cfg k' Symbol State' input')}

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

end Turing.MultiTapeNTM
