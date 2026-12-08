/-
Copyright (c) 2026 Ching-Tsun Chou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ching-Tsun Chou
-/

module

public import Cslib.Computability.Automata.DA.Basic
public import Cslib.Computability.Automata.NA.Basic
public import Cslib.Foundations.Semantics.FLTS.FLTSToLTS

/-! # Deterministic Rabin automaton with a single pair of accept-reject states

The results in this file are a stepping stone for proving that finite-state deterministic
Rabin automata accept only ω-regular languages.
-/

@[expose] public section

namespace Cslib.Automata.DA

open Filter ωAcceptor

variable {State Symbol : Type*}

/-- Deterministic Rabin automaton with a single pair of accept/reject states. -/
structure RabinPair (State Symbol : Type*) extends DA State Symbol where
  /-- The set of accepting states. -/
  accept : Set State
  /-- The set of rejecting states. -/
  reject : Set State

namespace RabinPair

/-- Rabin acceptance condition restricted to a single pair of accept/reject states. -/
@[simp, scoped grind =]
instance : ωAcceptor (RabinPair State Symbol) Symbol where
  Accepts (da : RabinPair State Symbol) (xs : ωSequence Symbol) :=
    (∃ᶠ k in atTop, da.run xs k ∈ da.accept) ∧
    (∀ᶠ k in atTop, da.run xs k ∉ da.reject)

/-- Converting a Rabin automaton with a single pair of accept/reject states to a Büchi automaton
accepting the same language.  The idea is to nondeterministically guess when the reject states
will stop appearing and record that guess in the `.snd` boolean component of the state. The
`.fst` component of the state follows the state transitions of the original Rabin automaton. -/
def toBuchiNA (da : DA.RabinPair State Symbol) : NA.Buchi (State × Bool) Symbol :=
  { Tr s a t := t.fst = da.tr s.fst a ∧
      (s.snd = true → t.snd = true) ∧ (t.snd = true → t.fst ∉ da.reject)
    start := {s | s.fst = da.start ∧ (s.snd = true → s.fst ∉ da.reject)}
    accept := {s | s.snd = true ∧ s.fst ∈ da.accept} }

lemma toBuchiNA_run_fst {da : DA.RabinPair State Symbol} {as : ωSequence Symbol}
    {ss : ωSequence (State × Bool)} (hrun : da.toBuchiNA.Run as ss) (k : ℕ) :
    (ss k).1 = da.run as k := by
  induction k with
  | zero => exact hrun.start.left
  | succ k ih => rw [(hrun.trans k).left, ih, run_succ]

lemma toBuchiNA_fst_notMem_pair_snd {da : DA.RabinPair State Symbol} {as : ωSequence Symbol}
    {ss : ωSequence (State × Bool)} (hrun : da.toBuchiNA.Run as ss) {k : ℕ}
    (hk : (ss k).snd = true) : (ss k).fst ∉ da.reject := by
  cases k with
  | zero => exact hrun.start.right hk
  | succ k => exact (hrun.trans k).right.right hk

theorem toBuchiNA.to_rabinPair_accepts {da : DA.RabinPair State Symbol} {as : ωSequence Symbol}
    (h : Accepts da.toBuchiNA as) : Accepts da as := by
  obtain ⟨ss, hrun, hacc⟩ := h
  obtain ⟨k0, hk0, hk0'⟩ := hacc.exists
  simp_rw [Accepts, ← toBuchiNA_run_fst hrun]
  refine ⟨hacc.mono fun k ⟨_, hk⟩ ↦ hk, eventually_atTop.mpr ⟨k0, fun k hk ↦ ?_⟩⟩
  apply toBuchiNA_fst_notMem_pair_snd hrun
  induction k, hk using Nat.le_induction with
  | base => exact hk0
  | succ k hk ih => exact (hrun.trans k).right.left ih

open scoped ωSequence in
theorem toBuchiNA.of_rabinPair_accepts {da : DA.RabinPair State Symbol} {as : ωSequence Symbol}
    (h : Accepts da as) : Accepts da.toBuchiNA as := by
  obtain ⟨da, acc, rej⟩ := da
  obtain ⟨hacc, hrej⟩ := h
  obtain ⟨N, hN⟩ := eventually_atTop.mp hrej
  refine ⟨⟨fun k ↦ ⟨da.run as k, N ≤ k⟩⟩, ⟨⟨rfl, fun h ↦ hN 0 ?_⟩, fun k ↦ ?_⟩, ?_⟩
  · simpa using h
  · refine ⟨DA.run_succ, ?_, ?_⟩
    all_goals grind
  · refine (hacc.and_eventually (eventually_ge_atTop N)).mono fun k ⟨hk, hk'⟩ ↦ ⟨?_, hk⟩
    grind

/-- A Rabin automaton `da` and the Büchi automaton `da.toBuchiNA` accept the same language. -/
theorem toBuchiNA_language_eq (da : DA.RabinPair State Symbol) :
    language da.toBuchiNA = language da := by
  apply ωLanguage.mem_ext
  intro xs
  exact ⟨toBuchiNA.to_rabinPair_accepts, toBuchiNA.of_rabinPair_accepts⟩

end RabinPair

namespace Rabin

/-- The language accepted by a deterministic Rabin automaton is the union of the languages
accepted by the single-pair Rabin automata derived from its pairs of accept/reject states. -/
theorem rabin_language_eq_iSup_rabinPair (da : DA.Rabin State Symbol) :
    language da = ⨆ p ∈ da.pairs, language (DA.RabinPair.mk da.toDA p.fst p.snd) := by
  ext xs
  simp_rw [← ωLanguage.mem_def, ωLanguage.mem_iSup, mem_language, Accepts, bex_def]

end Rabin

end Cslib.Automata.DA
