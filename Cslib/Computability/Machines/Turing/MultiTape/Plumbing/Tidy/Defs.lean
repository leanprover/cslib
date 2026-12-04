/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module

public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.TransformsTapes

/-!
# Tidy computations

A machine computes *tidily* if it clears its work tapes before halting and moves all tape heads
to their initial position.
This means tidy computations can easily be iterated and when applied to a subset of work tapes,
a combinator can run a tidy machine as a subroutine and rely on nothing but the word it emits.

A tidy computation is defined as a `Turing.MultiTapeTM.TransformsTapes` from blank work tapes to
blank work tapes, within cells that respect the space bound, so the lemmas about tape
transformations apply to it directly. The three
notions below add tidiness to `Turing.MultiTapeTM.ComputesInTimeAndSpace`,
`Turing.MultiTapeTM.ComputesFunInTimeAndSpace` and `Turing.MultiTapeTM.ComputableInTimeAndSpace`.

## Main definitions

* `Turing.MultiTapeTM.ComputesTidilyInTimeAndSpace`: a machine computes an output tidily.
* `Turing.MultiTapeTM.ComputesFunTidilyInTimeAndSpace`: a machine computes a function tidily.
* `Turing.MultiTapeTM.ComputableTidilyInTimeAndSpace`: some machine with binary alphabet and
  finitely many states computes a function tidily.
* `Turing.MultiTapeTM.ComputableTidilyInTimeAndSpaceOfLength`: the same, with bounds on the length
  of the encoded input.

## Main results

* `Turing.MultiTapeTM.computesTidily_iff`: a tidy computation is a single transformation of blank
  work tapes into blank work tapes within the time and space bounds.
-/

@[expose] public section

namespace Turing.MultiTapeTM

variable {k : ℕ} {Symbol State : Type*} {tm : MultiTapeTM k Symbol State} {t s : ℕ}

/-! ### Tidy computations -/

/-- `ComputesTidilyInTimeAndSpace tm input output t s`: started on `input` with blank work tapes,
`tm` halts within `t` steps and `s` work-tape cells, having emitted `output`, with every work tape
blank and every head back at its starting cell. -/
def ComputesTidilyInTimeAndSpace (tm : MultiTapeTM k Symbol State)
    (input output : List Symbol) (t s : ℕ) : Prop :=
  ∃ S, ∑ i, (S i).card ≤ s ∧ TransformsTapes tm (fun inp ws => inp = input ∧ ws = fun _ => [])
    (fun _ _ ws' emitted => ws' = (fun _ => []) ∧ emitted = output) t S

/-- A tidy computation is a single transformation of blank work tapes into blank work tapes,
which emits the output, within the time bound and within cells that respect the space bound. -/
theorem computesTidily_iff {input output : List Symbol} :
    tm.ComputesTidilyInTimeAndSpace input output t s ↔
      ∃ S, ∑ i, (S i).card ≤ s ∧ tm.TransformsWithin
        (.words input (fun _ => []) []) (.words input (fun _ => []) output) t S := by
  simp only [ComputesTidilyInTimeAndSpace, transformsTapes_iff_nil_output]
  refine exists_congr fun S => and_congr_right fun _ =>
    ⟨fun h => ?_, fun h inp ws ⟨hinp, hws⟩ => ?_⟩
  · obtain ⟨_, _, ⟨rfl, rfl⟩, r⟩ := h input (fun _ => []) ⟨rfl, rfl⟩
    exact r
  · subst hinp hws
    exact ⟨fun _ => [], output, ⟨rfl, rfl⟩, h⟩

/-- Resource bounds can be weakened. -/
theorem ComputesTidilyInTimeAndSpace.mono {input output : List Symbol} {t' s' : ℕ}
    (h : tm.ComputesTidilyInTimeAndSpace input output t s) (ht : t ≤ t') (hs : s ≤ s') :
    tm.ComputesTidilyInTimeAndSpace input output t' s' :=
  let ⟨S, hS, h⟩ := h
  ⟨S, hS.trans hs, h.mono ht fun _ => subset_rfl⟩

/-! ### Tidily computing a function -/

variable {α β : Type*}

/-- `ComputesFunTidilyInTimeAndSpace tm encIn encOut f t s`: for every `a`, the machine computes
`encOut (f a)` from `encIn a` tidily, within `t a` steps and `s a` cells. -/
def ComputesFunTidilyInTimeAndSpace (tm : MultiTapeTM k Symbol State)
    (encIn : α ↪ List Symbol) (encOut : β ↪ List Symbol) (f : α → β) (t s : α → ℕ) : Prop :=
  ∀ a, tm.ComputesTidilyInTimeAndSpace (encIn a) (encOut (f a)) (t a) (s a)

/-- Resource bounds can be weakened independently on every input. -/
theorem ComputesFunTidilyInTimeAndSpace.mono {encIn : α ↪ List Symbol} {encOut : β ↪ List Symbol}
    {f : α → β} {t s t' s' : α → ℕ} (h : ComputesFunTidilyInTimeAndSpace tm encIn encOut f t s)
    (ht : ∀ a, t a ≤ t' a) (hs : ∀ a, s a ≤ s' a) :
    ComputesFunTidilyInTimeAndSpace tm encIn encOut f t' s' :=
  fun a => (h a).mono (ht a) (hs a)

/-! ### Tidy computability -/

/-- Some machine with binary alphabet and finitely many states computes `f` tidily within the
bounds `t` and `s`. The bounds include the cost of restoring the tapes. -/
def ComputableTidilyInTimeAndSpace (f : α → β) (encIn : α ↪ List Bool) (encOut : β ↪ List Bool)
    (t s : α → ℕ) : Prop :=
  ∃ (k : ℕ) (State : Type) (_ : Finite State) (tm : MultiTapeTM k Bool State),
    ComputesFunTidilyInTimeAndSpace tm encIn encOut f t s

/-- `Turing.MultiTapeTM.ComputableTidilyInTimeAndSpace` with the bounds `t` and `s` evaluated at the
length of the encoded input: the tidy analog of
`Turing.MultiTapeTM.ComputableInTimeAndSpaceOfLength`. -/
abbrev ComputableTidilyInTimeAndSpaceOfLength (f : α → β) (encIn : α ↪ List Bool)
    (encOut : β ↪ List Bool) (t s : ℕ → ℕ) : Prop :=
  ComputableTidilyInTimeAndSpace f encIn encOut
    (fun a => t (encIn a).length) (fun a => s (encIn a).length)

/-- Tidy computability is monotone in the resource bounds. -/
theorem ComputableTidilyInTimeAndSpace.mono {f : α → β} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {t s t' s' : α → ℕ}
    (h : ComputableTidilyInTimeAndSpace f encIn encOut t s)
    (ht : ∀ a, t a ≤ t' a) (hs : ∀ a, s a ≤ s' a) :
    ComputableTidilyInTimeAndSpace f encIn encOut t' s' :=
  let ⟨k, State, hfinite, tm, htm⟩ := h
  ⟨k, State, hfinite, tm, htm.mono ht hs⟩

end Turing.MultiTapeTM
