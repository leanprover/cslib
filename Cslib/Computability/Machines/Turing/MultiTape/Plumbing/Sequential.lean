/-
Copyright (c) 2026 Christian Reitwiessner and Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger, Aviv Bar Natan
-/

module

public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.TransformsTapes
public import Cslib.Computability.Machines.Turing.MultiTape.RunsWithin

/-!
# Sequential composition of machines on shared tapes

`seq tm₀ tm₁` behaves like `tm₀` until `tm₀` would halt, at which point it continues as `tm₁`,
started in its initial state on the tapes as `tm₀` left them. The state space is
`State₀ ⊕ State₁`, and the *halting transition* of the first phase is mapped to the initial state
of the second, so the handoff costs no extra step.

At the specification level this is `transformsTapes_seq`: transformations compose, with the time
bounds adding. The postcondition of `TransformsTapes` is what makes the proof direct:
the first machine halts on `Tapes.words`, which are exactly starting tapes for the second.

## Main results

* `Turing.MultiTapeTM.seq`: the composed machine.
* `Turing.MultiTapeNTM.TransformsWithin.seq`: transformations of tapes compose, the times adding.
* `Turing.MultiTapeTM.transformsTapes_seq`: the same for `TransformsTapes`, the postcondition of
  the first implying the precondition of the second.
-/

@[expose] public section

namespace Turing

variable {k : ℕ} {Symbol State₀ State₁ : Type*} {input : List Symbol}

namespace MultiTapeTM

/-- The sequential composition of `tm₀` and `tm₁`: it behaves like `tm₀` until `tm₀` would halt,
at which point it switches to the initial state of `tm₁` and behaves like `tm₁`. The switch is
folded into the halting transition of `tm₀`, so it costs no step. -/
noncomputable abbrev seq (tm₀ : MultiTapeTM k Symbol State₀) (tm₁ : MultiTapeTM k Symbol State₁) :
    MultiTapeTM k Symbol (State₀ ⊕ State₁) :=
  combine tm₀ tm₁ (handOver tm₁.q₀) (Option.map .inr) (.inl tm₀.q₀)

end MultiTapeTM

variable {tm₀ : MultiTapeTM k Symbol State₀} {tm₁ : MultiTapeTM k Symbol State₁}

open MultiTapeTM in
/-- **Sequential composition of transformations.** If `tm₀` transforms `d` into `d'` and `tm₁`
transforms `d'` into `d''`, then `seq` transforms `d` into `d''`: it takes the running steps of
`tm₀`, then the steps of `tm₁`. The times add. -/
theorem MultiTapeNTM.TransformsWithin.seq {d d' d'' : Tapes k Symbol input} {t₀ t₁ : ℕ}
    {S : Fin k → Finset ℤ} (h₀ : tm₀.TransformsWithin d d' t₀ S)
    (h₁ : tm₁.TransformsWithin d' d'' t₁ S) : (tm₀.seq tm₁).TransformsWithin d d'' (t₀ + t₁) S := by
  let f : (tm₀.runningStepRel input).Hom ((tm₀.seq tm₁).stepRel input) :=
    combineLeftHom (handOver_some _)
  let g : (tm₁.stepRel input).Hom ((tm₀.seq tm₁).stepRel input) := combineRightHom
  exact (h₀.running.map f fun _ _ h => ⟨f.map_rel h.1, h.2⟩).trans
    (h₁.map g fun _ _ h => ⟨g.map_rel h.1, h.2⟩)

namespace MultiTapeTM

/-- **Sequential composition of transformations.** If the postcondition of the first
transformation implies the precondition of the second, the composed machine performs the two
transformations one after the other, with the time bounds adding and the emitted words
concatenating. -/
theorem transformsTapes_seq
    {P₀ P₁ : (input : List Symbol) → (Fin k → List Symbol) → Prop}
    {Q₀ Q₁ : (input : List Symbol) → (Fin k → List Symbol) → (Fin k → List Symbol) →
      List Symbol → Prop}
    {t₀ t₁ : ℕ} {S : Fin k → Finset ℤ}
    (h₀ : TransformsTapes tm₀ P₀ Q₀ t₀ S) (h₁ : TransformsTapes tm₁ P₁ Q₁ t₁ S)
    (hmid : ∀ input ws ws' e, P₀ input ws → Q₀ input ws ws' e → P₁ input ws') :
    TransformsTapes (tm₀.seq tm₁) P₀
      (fun input ws ws'' e => ∃ ws' e₀ e₁, Q₀ input ws ws' e₀ ∧ Q₁ input ws' ws'' e₁ ∧
        e = e₀ ++ e₁)
      (t₀ + t₁) S := by
  intro input ws out hP₀
  obtain ⟨ws', e₀, hQ₀, r₀⟩ := h₀ input ws out hP₀
  obtain ⟨ws'', e₁, hQ₁, r₁⟩ := h₁ input ws' (out ++ e₀) (hmid input ws ws' e₀ hP₀ hQ₀)
  exact ⟨ws'', e₀ ++ e₁, ⟨ws', e₀, e₁, hQ₀, hQ₁, rfl⟩, List.append_assoc out e₀ e₁ ▸ r₀.seq r₁⟩

end MultiTapeTM

end Turing
