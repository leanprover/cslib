/-
Copyright (c) 2026 Ching-Tsun Chou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ching-Tsun Chou, Fabrizio Montesi
-/

module

public import Cslib.Foundations.Semantics.FLTS.Basic
public import Cslib.Foundations.Semantics.LTS.OmegaExecution

/-!
# Total LTS

This file proves some theorems about total LTSs (`LTS.Total`), and
defines a "totalize" construction that converts any LTS into a total LTS by adding a sink state.
The construction only adds the missing transitions.
-/

@[expose] public section

namespace Cslib.LTS

open ωSequence

variable {State Label : Type*} {lts : LTS State Label}

/-- Choose an FLTS that is a "sub-LTS" of a total LTS. -/
noncomputable def chooseFLTS (lts : LTS State Label) [h : lts.Total] : FLTS State Label where
  tr s μ := Classical.choose <| h.total s μ

/-- The FLTS chosen by `chooseFLTS` always provides legal transitions. -/
theorem Total.chooseFLTS (lts : LTS State Label) [h : lts.Total] (s : State) (μ : Label) :
    lts.Tr s μ (lts.chooseFLTS.tr s μ) :=
  Classical.choose_spec <| h.total s μ

/-- `chooseOmegaExecution` builds an infinite execution of a total LTS from any starting state
and over any infinite sequence of labels. -/
noncomputable def chooseOmegaExecution (lts : LTS State Label) [lts.Total]
    (s : State) (μs : ωSequence Label) : ℕ → State
  | 0 => s
  | n + 1 => lts.chooseFLTS.tr (lts.chooseOmegaExecution s μs n) (μs n)

/-- If a LTS is total, then there exists an infinite execution from any starting state and
over any infinite sequence of labels. -/
theorem Total.omegaExecution_exists [h : lts.Total] (s : State) (μs : ωSequence Label) :
    ∃ ss, lts.OmegaExecution ss μs ∧ ss 0 = s := by
  use lts.chooseOmegaExecution s μs
  grind [chooseOmegaExecution, Total.chooseFLTS]

/-- In a total LTS, every state has all traces. -/
@[simp, scoped grind =]
theorem Total.traces_eq_univ [lts.Total] (s : State) : lts.traces s = Set.univ := by
  refine Set.eq_univ_of_forall fun μs => ?_
  induction μs generalizing s with
  | nil => exact ⟨s, .refl⟩
  | cons μ μs ih =>
    grind [mem_traces_cons_iff, Total.total]

/-- If a LTS is total, then any finite execution can be extended to an infinite execution,
provided that the label type is inbabited. -/
theorem Total.extend_omegaExecution [Inhabited Label] [ht : lts.Total]
    {μl : List Label} {s s' : State} (hm : lts.MTr s μl s') :
    ∃ μs ss, lts.OmegaExecution ss (μl ++ω μs) ∧ ss 0 = s ∧ ss μl.length = s' := by
  let μs : ωSequence Label := .const default
  obtain ⟨_, _, h⟩ := Total.omegaExecution_exists (h := ht) s' μs
  grind [OmegaExecution.append _ _ h]

/-- `totalize` constructs a total LTS from any given LTS by adding a sink state (`none`). -/
def totalize (lts : LTS State Label) : LTS (Option State) Label where
  Tr
    | some s, μ, some s' => lts.Tr s μ s'
    | some s, μ, none => ¬lts.HasOutLabel s μ
    | none, _, none => True
    | none, _, some _ => False

namespace totalize

/-- The LTS constructed by `totalize` is indeed total. -/
instance instTotal : lts.totalize.Total where
  total
    | none, _ => ⟨none, trivial⟩
    | some s, μ => (em (lts.HasOutLabel s μ)).elim (fun ⟨s', h⟩ => ⟨some s', h⟩) (⟨none, ·⟩)

/-- In `totalize`, the transitions between non-sink states correspond exactly to
the transitions in the original LTS. -/
@[simp, grind =]
theorem nonsink_tr_iff {μ : Label} {s s' : State} :
    lts.totalize.Tr (some s) μ (some s') ↔ lts.Tr s μ s' := .rfl

/-- In `totalize`, a non-sink state moves to the sink exactly when it has no derivative for the
label. -/
@[simp, grind =]
theorem nonsink_tr_sink_iff {s : State} {μ : Label} :
    lts.totalize.Tr (some s) μ none ↔ ¬lts.HasOutLabel s μ := .rfl

/-- In `totalize`, the only derivative of the sink is the sink itself. -/
@[simp, grind =]
theorem sink_tr_iff {μ : Label} {s' : Option State} : lts.totalize.Tr none μ s' ↔ s' = none := by
  grind [totalize]

/-- `totalize` preserves determinism.

Together with `instTotal`, this implies that if an LTS is deterministic, then `lts.totalize` is
`Functional`. -/
instance instDeterministic [lts.Deterministic] : lts.totalize.Deterministic where
  deterministic s _ s₁ s₂ := by
    grind [totalize, HasOutLabel, Deterministic.eq_of_tr]

/-- In `totalize`, the sink cannot be left. -/
@[simp, grind =]
theorem sink_mtr_iff {μs : List Label} {s' : Option State} :
    lts.totalize.MTr none μs s' ↔ s' = none := by
  induction μs <;> grind [totalize, MTr.cons_iff, MTr.nil_eq]

/-- In `totalize`, there is no finite execution from the sink state to any non-sink state. -/
theorem no_sink_to_nonsink {μs : List Label} {s' : State} :
    ¬ lts.totalize.MTr none μs (some s') := by
  simp

/-- In `totalize`, the multistep transitions between non-sink states correspond exactly to
the multistep transitions in the original LTS. -/
@[simp, grind =]
theorem nonsink_mtr_iff {μs : List Label} {s s' : State} :
    lts.totalize.MTr (some s) μs (some s') ↔ lts.MTr s μs s' := by
  induction μs generalizing s <;> grind [totalize, MTr.cons_iff, Option.exists]

end totalize

end Cslib.LTS
