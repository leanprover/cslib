/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Aviv Bar Natan
-/

module

public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.RewindInput

import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.Sequential
import Cslib.Foundations.Data.Fin.Tuple
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Finite.Sum

/-!
# Concatenating the outputs of two machines on the same input

`concatenate tm₁ tm₂` runs the machines on disjoint groups of work tapes, rewinding the input
between them. The second machine starts on its own fresh, blank work tapes and appends to the
first machine's output. Neither machine needs to clear its tapes or reset its heads before halting.
-/

public section

namespace Turing.MultiTapeTM

variable {k₁ k₂ : ℕ} {Symbol State₁ State₂ : Type*}

/-- Run two machines on the same input, concatenating their outputs and using disjoint
work tapes. -/
noncomputable def concatenate (tm₁ : MultiTapeTM k₁ Symbol State₁)
    (tm₂ : MultiTapeTM k₂ Symbol State₂) :
    MultiTapeTM (k₁ + k₂) Symbol ((State₁ ⊕ RewindState) ⊕ State₂) :=
  ((tm₁.extendTapes (Fin.castAddEmb k₂)).seq
    ((rewindInput Symbol).extendTapes (noTapes (k₁ + k₂)))).seq
      (tm₂.extendTapes (Fin.natAddEmb k₁))

/-- Concatenating two computations preserves additive space bounds. Rewinding costs at most the
first computation's time plus two steps. The space estimate adds the bounds for running the
first machine, rewinding the input, and running the second machine. This counts some work-tape
cells more than once. -/
theorem ComputesInTimeAndSpace.concatenate {tm₁ : MultiTapeTM k₁ Symbol State₁}
    {tm₂ : MultiTapeTM k₂ Symbol State₂} {input out₁ out₂ : List Symbol} {t₁ t₂ s₁ s₂ : ℕ}
    (h₁ : tm₁.ComputesInTimeAndSpace input out₁ t₁ s₁)
    (h₂ : tm₂.ComputesInTimeAndSpace input out₂ t₂ s₂) :
    (tm₁.concatenate tm₂).ComputesInTimeAndSpace input (out₁ ++ out₂)
      (2 * t₁ + t₂ + 2) (s₁ + s₂ + 2 * (k₁ + k₂)) := by
  obtain ⟨d₁, cells₁, r₁, rfl, hs₁⟩ := computesInTimeAndSpace_iff_transformsWithinCells.mp h₁
  obtain ⟨d₂, cells₂, r₂, rfl, hs₂⟩ := computesInTimeAndSpace_iff_transformsWithinCells.mp h₂
  have h0 (l : Fin (k₁ + k₂)) : (0 : ℤ) ∈ Fin.append cells₁ cells₂ l := by
    cases l using Fin.addCases with
    | left i => simpa using r₁.head_mem i
    | right i => simpa using r₂.head_mem i
  let D₁ : Tapes (k₁ + k₂) Symbol input := ⟨d₁.inputPos, Fin.append d₁.workTapes fun _ _ => none,
    Fin.append d₁.workTapePos fun _ => 0, d₁.output⟩
  have ha : (tm₁.extendTapes (Fin.castAddEmb k₂)).TransformsWithinCells (.init _ input) D₁ t₁
      (Fin.append cells₁ cells₂) :=
    .extendTapes _ (by simpa [Tapes.restrict, Tapes.init, D₁] using r₁)
      (fun l hl => by cases l using Fin.addCases <;> simp_all [D₁, Tapes.init]) fun l _ => h0 l
  have hb : (tm₂.extendTapes (Fin.natAddEmb k₁)).TransformsWithinCells
      { D₁ with inputPos := 1 }
      ⟨d₂.inputPos, Fin.append d₁.workTapes d₂.workTapes,
        Fin.append d₁.workTapePos d₂.workTapePos, d₁.output ++ d₂.output⟩ t₂
      (Fin.append cells₁ cells₂) :=
    .extendTapes _ (by simpa [Tapes.restrict, Tapes.init, D₁] using r₂.prependOutput d₁.output)
      (fun l hl => by cases l using Fin.addCases <;> simp_all [D₁]) fun l _ => ha.last_mem l
  have hin : d₁.inputPos.val ≤ 1 + t₁ := by
    obtain ⟨p, hh, hl, ht, -⟩ := SetRel.reachesWithin_iff.mp r₁
    simpa [hh, hl, Tapes.init] using (inputPos_last_runPath_le p).trans (Nat.add_le_add_left ht _)
  exact computesInTimeAndSpace_iff_transformsWithinCells.mpr ⟨_, _,
    ((ha.seq (transformsWithinCells_rewindInput D₁ ha.last_mem)).seq hb).mono (by grind)
      le_rfl, rfl, by simp [Fin.sum_univ_add]; lia⟩

/-- Compute a function whose encoded output is the concatenation of two computed outputs.
The input encoding is shared; the output types and encodings may differ. -/
theorem ComputesFunInTimeAndSpace.concatenate {tm₁ : MultiTapeTM k₁ Symbol State₁}
    {tm₂ : MultiTapeTM k₂ Symbol State₂} {α β γ δ : Type*} {f₁ : α → β} {f₂ : α → γ} {f : α → δ}
    {encIn : α ↪ List Symbol} {enc₁ : β ↪ List Symbol} {enc₂ : γ ↪ List Symbol}
    {encOut : δ ↪ List Symbol}
    {t₁ t₂ s₁ s₂ : α → ℕ}
    (h₁ : tm₁.ComputesFunInTimeAndSpace encIn enc₁ f₁ t₁ s₁)
    (h₂ : tm₂.ComputesFunInTimeAndSpace encIn enc₂ f₂ t₂ s₂)
    (henc : ∀ x, encOut (f x) = enc₁ (f₁ x) ++ enc₂ (f₂ x)) :
    (tm₁.concatenate tm₂).ComputesFunInTimeAndSpace encIn encOut f
      (fun x => 2 * t₁ x + t₂ x + 2) (fun x => s₁ x + s₂ x + 2 * (k₁ + k₂)) :=
  fun x => henc x ▸ (h₁ x).concatenate (h₂ x)

/-- A function whose encoding concatenates two computed outputs is computable in time
`2 * t₁ + t₂ + 2` and space `3 * (s₁ + s₂)`. The result function and encoding are specified by
`henc`. -/
theorem ComputableInTimeAndSpace.concatenate {α β γ δ : Type*} {f₁ : α → β} {f₂ : α → γ} {f : α → δ}
    {encIn : α ↪ List Bool} {enc₁ : β ↪ List Bool} {enc₂ : γ ↪ List Bool}
    {encOut : δ ↪ List Bool}
    {t₁ t₂ s₁ s₂ : α → ℕ}
    (h₁ : ComputableInTimeAndSpace f₁ encIn enc₁ t₁ s₁)
    (h₂ : ComputableInTimeAndSpace f₂ encIn enc₂ t₂ s₂)
    (henc : ∀ x, encOut (f x) = enc₁ (f₁ x) ++ enc₂ (f₂ x)) :
    ComputableInTimeAndSpace f encIn encOut (fun x => 2 * t₁ x + t₂ x + 2)
      (fun x => 3 * (s₁ x + s₂ x)) := by
  obtain ⟨k₁, State₁, _, tm₁, hm₁⟩ := h₁
  obtain ⟨k₂, State₂, _, tm₂, hm₂⟩ := h₂
  exact ⟨k₁ + k₂, _, inferInstance, tm₁.concatenate tm₂,
    (hm₁.concatenate hm₂ henc).mono (fun _ => le_rfl) fun x => by
      grind [(hm₁ x).2.2.numTapes_le, (hm₂ x).2.2.numTapes_le]⟩

end Turing.MultiTapeTM
