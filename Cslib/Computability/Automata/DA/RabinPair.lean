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
  /-- The single pair of accept/reject states. -/
  pair : Set State × Set State

namespace RabinPair

/-- Rabin acceptance condition restricted to a single pair of accept/reject states. -/
@[simp, scoped grind =]
instance : ωAcceptor (RabinPair State Symbol) Symbol where
  Accepts (da : RabinPair State Symbol) (xs : ωSequence Symbol) :=
    let ⟨acc, rej⟩ := da.pair
    (∃ᶠ k in atTop, da.run xs k ∈ acc) ∧
    (∀ᶠ k in atTop, da.run xs k ∉ rej)

/-- Converting a Rabin automaton with a single pair of accept/reject states to a Büchi automaton
accepting the same language.  The idea is to nondeterministically guess when the reject states
will stop appearing and record that guess in the `.snd` boolean component of the state. The
`.fst` component of the state follows the state transitions of the original Rabin automaton. -/
def toBuchiNA (da : DA.RabinPair State Symbol) : NA.Buchi (State × Bool) Symbol :=
  let ⟨acc, rej⟩ := da.pair
  { Tr s a t := t.fst = da.tr s.fst a ∧
      (s.snd = true → t.snd = true) ∧ (t.snd = true → t.fst ∉ rej)
    start := {s | s.fst = da.start ∧ (s.snd = true → s.fst ∉ rej)}
    accept := {s | s.snd = true ∧ s.fst ∈ acc} }

theorem toBuchiNA.to_rabinPair_accepts {da : DA.RabinPair State Symbol} {as : ωSequence Symbol}
    (h : Accepts da.toBuchiNA as) : Accepts da as := by
  obtain ⟨da, acc, rej⟩ := da
  obtain ⟨ss, hrun, hacc⟩ := h
  have h1 : ∀ k, (ss k).fst = da.run as k := by
    intro k
    induction k with
    | zero => exact hrun.start.left
    | succ k ih => rw [(hrun.trans k).left, ih, DA.run_succ]
  have h2 : ∀ k, (ss k).snd = true → (ss k).fst ∉ rej := by
    intro k
    cases k with
    | zero => exact hrun.start.right
    | succ k => exact (hrun.trans k).right.right
  obtain ⟨k0, hk0⟩ := hacc.exists
  have h3 : ∀ k ≥ k0, (ss k).snd = true := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact hk0.left
    | succ k _ ih => exact (hrun.trans k).right.left ih
  refine ⟨hacc.mono fun k ⟨_, _⟩ ↦ ?_, eventually_atTop.mpr ⟨k0, fun k _ ↦ ?_⟩⟩ <;>
  grind

theorem toBuchiNA.of_rabinPair_accepts {da : DA.RabinPair State Symbol} {as : ωSequence Symbol}
    (h : Accepts da as) : Accepts da.toBuchiNA as := by
  classical
  obtain ⟨da, acc, rej⟩ := da
  obtain ⟨hacc, hrej⟩ := h
  obtain ⟨N, hN⟩ := eventually_atTop.mp hrej
  refine ⟨⟨fun k ↦ (da.run as k, (N ≤ k))⟩, ⟨⟨rfl, fun h ↦ hN 0 ?_⟩, fun k ↦ ?_⟩, ?_⟩
  · simpa using h
  · refine ⟨DA.run_succ, fun h ↦ ?_, fun h ↦ hN _ ?_⟩
    · simpa using Nat.le_succ_of_le (by simpa using h)
    · simpa using h
  · refine (hacc.and_eventually (eventually_ge_atTop N)).mono fun k hk ↦ ⟨?_, hk.left⟩
    simpa using hk.right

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
    language da = ⨆ p ∈ da.pairs, language (DA.RabinPair.mk da.toDA p) := by
  apply ωLanguage.mem_ext
  intro xs
  simp only [ωLanguage.mem_iSup, mem_language]
  constructor
  · rintro ⟨⟨acc, rej⟩, hp, h⟩
    exact ⟨(acc, rej), hp, h⟩
  · rintro ⟨⟨acc, rej⟩, hp, h⟩
    exact ⟨(acc, rej), hp, h⟩

end Rabin

end Cslib.Automata.DA
