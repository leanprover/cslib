/-
Copyright (c) 2025 Ching-Tsun Chou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ching-Tsun Chou, Fabrizio Montesi
-/

module

public import Cslib.Computability.Automata.NA.Basic
public import Cslib.Foundations.Semantics.LTS.Iso

/-! # Reindexing of nondeterministic automata. -/

@[expose] public section

namespace Cslib.Automata.NA

open Set Filter ωSequence Acceptor ωAcceptor
open scoped LTS

variable {Symbol State State' : Type*}

/-- Lifts an equivalence on states to an equivalence on nondeterministic automata. -/
def reindex (e : State ≃ State') : NA State Symbol ≃ NA State' Symbol where
  toFun na := { toLTS := LTS.reindex e na.toLTS, start := e.symm ⁻¹' na.start }
  invFun na := { toLTS := LTS.reindex e.symm na.toLTS, start := e ⁻¹' na.start }
  left_inv na := by simp [← LTS.symm_reindex]
  right_inv na := by simp [← LTS.symm_reindex]

@[simp]
theorem symm_reindex (e : State ≃ State') :
    (reindex (Symbol := Symbol) e).symm = reindex e.symm := rfl

@[simp]
theorem reindex_toLTS (e : State ≃ State') (na : NA State Symbol) :
    (na.reindex e).toLTS = LTS.reindex e na.toLTS := rfl

@[simp]
theorem reindex_start (e : State ≃ State') (na : NA State Symbol) :
    (na.reindex e).start = e.symm ⁻¹' na.start := rfl

theorem reindex_run_iff {e : State ≃ State'} {na : NA State Symbol}
    {xs : ωSequence Symbol} {ss' : ωSequence State'} :
    (na.reindex e).Run xs ss' ↔ na.Run xs (ss'.map e.symm) :=
  ⟨fun ⟨h_start, h_trans⟩ => ⟨h_start, h_trans⟩, fun ⟨h_start, h_trans⟩ => ⟨h_start, h_trans⟩⟩

@[simp]
theorem reindex_run_iff' {e : State ≃ State'} {na : NA State Symbol}
    {xs : ωSequence Symbol} {ss : ωSequence State} :
    (na.reindex e).Run xs (ss.map e) ↔ na.Run xs ss := by
  simp [reindex_run_iff]

namespace FinAcc

/-- Lifts an equivalence on states to an equivalence on `NA.FinAcc`s. -/
def reindex (e : State ≃ State') : FinAcc State Symbol ≃ FinAcc State' Symbol where
  toFun a := { toNA := a.toNA.reindex e, accept := e.symm ⁻¹' a.accept }
  invFun a := { toNA := a.toNA.reindex e.symm, accept := e ⁻¹' a.accept }
  left_inv a := by simp [← NA.symm_reindex]
  right_inv a := by simp [← NA.symm_reindex]

@[simp]
theorem reindex_toNA (e : State ≃ State') (a : FinAcc State Symbol) :
    (a.reindex e).toNA = a.toNA.reindex e := rfl

@[simp]
theorem reindex_accept (e : State ≃ State') (a : FinAcc State Symbol) :
    (a.reindex e).accept = e.symm ⁻¹' a.accept := rfl

/-- Reindexing preserves the accepted language. -/
@[simp]
theorem reindex_language_eq {e : State ≃ State'} {a : FinAcc State Symbol} :
    language (a.reindex e) = language a := by
  ext xs
  simp only [Acceptor.mem_language, Acceptor.Accepts]
  constructor
  · rintro ⟨s, hs, s', hs', hmtr⟩
    refine ⟨e.symm s, hs, e.symm s', hs', (a.toLTS.reindexIso e).map_mTr_iff.mp ?_⟩
    simpa using hmtr
  · rintro ⟨s, hs, s', hs', hmtr⟩
    exact ⟨e s, by simpa, e s', by simpa, (a.toLTS.reindexIso e).map_mTr_iff.mpr hmtr⟩

end FinAcc

namespace Buchi

/-- Lifts an equivalence on states to an equivalence on `NA.Buchi`s. -/
def reindex (e : State ≃ State') : Buchi State Symbol ≃ Buchi State' Symbol where
  toFun a := { toNA := a.toNA.reindex e, accept := e.symm ⁻¹' a.accept }
  invFun a := { toNA := a.toNA.reindex e.symm, accept := e ⁻¹' a.accept }
  left_inv a := by simp [← NA.symm_reindex]
  right_inv a := by simp [← NA.symm_reindex]

@[simp]
theorem reindex_toNA (e : State ≃ State') (a : Buchi State Symbol) :
    (a.reindex e).toNA = a.toNA.reindex e := rfl

@[simp]
theorem reindex_accept (e : State ≃ State') (a : Buchi State Symbol) :
    (a.reindex e).accept = e.symm ⁻¹' a.accept := rfl

/-- Reindexing preserves the accepted language. -/
@[simp, scoped grind =]
theorem reindex_language_eq {e : State ≃ State'} {a : Buchi State Symbol} :
    language (a.reindex e) = language a := by
  refine ωLanguage.mem_ext fun xs => ?_
  simp only [ωAcceptor.mem_language, ωAcceptor.Accepts]
  constructor
  · rintro ⟨ss, h_run, h_acc⟩
    exact ⟨ss.map e.symm, NA.reindex_run_iff.mp h_run, h_acc⟩
  · rintro ⟨ss, h_run, h_acc⟩
    exact ⟨ss.map e, NA.reindex_run_iff'.mpr h_run, by simpa using h_acc⟩

end Buchi

end Cslib.Automata.NA
