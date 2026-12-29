/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Aviv Bar Natan
-/

module

public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.RewindInput

import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.Sequential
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

/-- Concatenating two computations adds their space bounds: the machines use disjoint work tapes.
Rewinding costs at most the first computation's time plus two steps. -/
theorem ComputesInTimeAndSpace.concatenate {tm₁ : MultiTapeTM k₁ Symbol State₁}
    {tm₂ : MultiTapeTM k₂ Symbol State₂} {input out₁ out₂ : List Symbol} {t₁ t₂ s₁ s₂ : ℕ}
    (h₁ : tm₁.ComputesInTimeAndSpace input out₁ t₁ s₁)
    (h₂ : tm₂.ComputesInTimeAndSpace input out₂ t₂ s₂) :
    (tm₁.concatenate tm₂).ComputesInTimeAndSpace input (out₁ ++ out₂)
      (2 * t₁ + t₂ + 2) (s₁ + s₂) := by
  obtain ⟨_, _, cells, ha, rfl, hrewind, hb, hout, hs⟩ :=
    h₁.disjointTapes h₂ le_rfl out₁
  exact computesInTimeAndSpace_iff_transformsWithinCells.mpr ⟨_, cells,
    ((ha.seq hrewind).seq hb).mono (by omega) le_rfl, hout, by simpa using hs⟩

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
      (fun x => 2 * t₁ x + t₂ x + 2) (fun x => s₁ x + s₂ x) :=
  fun x => henc x ▸ (h₁ x).concatenate (h₂ x)

/-- A function whose encoding concatenates two computed outputs is computable in time
`2 * t₁ + t₂ + 2` and space `s₁ + s₂`. The result function and encoding are specified by
`henc`. -/
theorem ComputableInTimeAndSpace.concatenate {α β γ δ : Type*} {f₁ : α → β} {f₂ : α → γ} {f : α → δ}
    {encIn : α ↪ List Bool} {enc₁ : β ↪ List Bool} {enc₂ : γ ↪ List Bool}
    {encOut : δ ↪ List Bool}
    {t₁ t₂ s₁ s₂ : α → ℕ}
    (h₁ : ComputableInTimeAndSpace f₁ encIn enc₁ t₁ s₁)
    (h₂ : ComputableInTimeAndSpace f₂ encIn enc₂ t₂ s₂)
    (henc : ∀ x, encOut (f x) = enc₁ (f₁ x) ++ enc₂ (f₂ x)) :
    ComputableInTimeAndSpace f encIn encOut (fun x => 2 * t₁ x + t₂ x + 2)
      (fun x => s₁ x + s₂ x) := by
  obtain ⟨k₁, State₁, _, tm₁, hm₁⟩ := h₁
  obtain ⟨k₂, State₂, _, tm₂, hm₂⟩ := h₂
  exact ⟨k₁ + k₂, _, inferInstance, tm₁.concatenate tm₂, hm₁.concatenate hm₂ henc⟩

end Turing.MultiTapeTM
