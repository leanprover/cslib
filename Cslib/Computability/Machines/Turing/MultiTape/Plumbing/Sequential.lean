/-
Copyright (c) 2026 Christian Reitwiessner and Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module

public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.TransformsTapes

/-!
# Sequential composition of machines on shared tapes

`seq tm₀ tm₁` behaves like `tm₀` until `tm₀` would halt, at which point it continues as `tm₁`,
started in its initial state on the tapes as `tm₀` left them. The state space is
`State₀ ⊕ State₁`, and the *halting transition* of the first phase is mapped to the initial state
of the second, so the handoff costs no extra step.

At the specification level this is `transformsTapes_seq`: transformations compose, with the time
and space bounds adding. The postcondition of `TransformsTapes` is what makes the proof direct:
the first machine halts in a full `wordsCfg`, which is exactly a starting configuration for the
second.

## Main results

* `Turing.MultiTapeTM.seq`: the composed machine.
* `Turing.MultiTapeNTM.RunsWithin.seq`: runs compose, the times adding.
* `Turing.MultiTapeNTM.TransformsWithin.seq`: so do transformations of tapes.
* `Turing.MultiTapeTM.transformsTapes_seq`: transformations compose, bounds adding.
-/

@[expose] public section

namespace Turing.MultiTapeTM

variable {k : ℕ} {Symbol State₀ State₁ : Type*} {input : List Symbol}

/-- The sequential composition of `tm₀` and `tm₁`: it behaves like `tm₀` until `tm₀` would halt,
at which point it switches to the initial state of `tm₁` and behaves like `tm₁`. The switch is
folded into the halting transition of `tm₀`, so it costs no step. -/
noncomputable abbrev seq (tm₀ : MultiTapeTM k Symbol State₀) (tm₁ : MultiTapeTM k Symbol State₁) :
    MultiTapeTM k Symbol (State₀ ⊕ State₁) :=
  combine tm₀ tm₁ (handOver tm₁.q₀) (Option.map .inr) (.inl tm₀.q₀)

variable {tm₀ : MultiTapeTM k Symbol State₀} {tm₁ : MultiTapeTM k Symbol State₁}

/-- **Sequential composition of runs.** A run of `tm₀` to a halted configuration, followed by a run
of `tm₁` from there, is a run of `seq`: the running steps of `tm₀`, then the steps of `tm₁`. The
times add. -/
theorem _root_.Turing.MultiTapeNTM.RunsWithin.seq {c c' : Cfg k Symbol State₀ input}
    {c'' : Cfg k Symbol State₁ input} {t₀ t₁ : ℕ} {S : Fin k → Finset ℤ}
    (h₀ : tm₀.RunsWithin c c' t₀ S) (hc' : c'.Halted)
    (h₁ : tm₁.RunsWithin (c'.withState (some tm₁.q₀)) c'' t₁ S) :
    (tm₀.seq tm₁).RunsWithin (c.mapState (handOver tm₁.q₀)) (c''.mapState (Option.map .inr))
      (t₀ + t₁) S := by
  let f : (tm₀.runningStepRel input).Hom ((tm₀.seq tm₁).stepRel input) :=
    combineLeftHom (handOver_some _)
  let g : (tm₁.stepRel input).Hom ((tm₀.seq tm₁).stepRel input) := combineRightHom
  have h₀' : (tm₀.seq tm₁).RunsWithin (f c) (f c') t₀ S :=
    h₀.running.map f fun _ _ h => ⟨f.map_rel h.1, h.2⟩
  have h₁' : (tm₀.seq tm₁).RunsWithin (g _) (g c'') t₁ S :=
    h₁.map g fun _ _ h => ⟨g.map_rel h.1, h.2⟩
  rw [show g (c'.withState (some tm₁.q₀)) = f c' by
    simp [f, g, Cfg.mapState, Cfg.withState, hc']] at h₁'
  exact h₀'.trans h₁'

/-- **Sequential composition of transformations.** If `tm₀` transforms `d` into `d'` and `tm₁`
transforms `d'` into `d''`, then `seq` transforms `d` into `d''`. The times add. -/
theorem _root_.Turing.MultiTapeNTM.TransformsWithin.seq {d d' d'' : Tapes k Symbol input}
    {t₀ t₁ : ℕ} {S : Fin k → Finset ℤ} (h₀ : tm₀.TransformsWithin d d' t₀ S)
    (h₁ : tm₁.TransformsWithin d' d'' t₁ S) : (tm₀.seq tm₁).TransformsWithin d d'' (t₀ + t₁) S :=
  MultiTapeNTM.RunsWithin.seq h₀ rfl h₁

/-- **Sequential composition of transformations.** If the postcondition of the first
transformation implies the precondition of the second, the composed machine performs the two
transformations one after the other, with the time and space bounds adding and the emitted words
concatenating. -/
theorem transformsTapes_seq
    {P₀ P₁ : (input : List Symbol) → (Fin k → List Symbol) → Prop}
    {Q₀ Q₁ : (input : List Symbol) → (Fin k → List Symbol) → (Fin k → List Symbol) →
      List Symbol → Prop}
    {t₀ s₀ t₁ s₁ : ℕ}
    (h₀ : TransformsTapes tm₀ P₀ Q₀ t₀ s₀) (h₁ : TransformsTapes tm₁ P₁ Q₁ t₁ s₁)
    (hmid : ∀ input ws ws' e, P₀ input ws → Q₀ input ws ws' e → P₁ input ws') :
    TransformsTapes (tm₀.seq tm₁) P₀
      (fun input ws ws'' e => ∃ ws' e₀ e₁, Q₀ input ws ws' e₀ ∧ Q₁ input ws' ws'' e₁ ∧
        e = e₀ ++ e₁)
      (t₀ + t₁) (s₀ + s₁) := by
  intro input ws out hP₀
  obtain ⟨ws', e₀, S₀, hQ₀, h0₀, hs₀, r₀⟩ := h₀ input ws out hP₀
  obtain ⟨ws'', e₁, S₁, hQ₁, h0₁, hs₁, r₁⟩ :=
    h₁ input ws' (out ++ e₀) (hmid input ws ws' e₀ hP₀ hQ₀)
  exact ⟨ws'', e₀ ++ e₁, fun i => S₀ i ∪ S₁ i, ⟨ws', e₀, e₁, hQ₀, hQ₁, rfl⟩,
    fun i => Finset.mem_union_left _ (h0₀ i),
    (Finset.sum_le_sum fun _ _ => Finset.card_union_le _ _).trans
      (Finset.sum_add_distrib.trans_le (Nat.add_le_add hs₀ hs₁)),
    List.append_assoc out e₀ e₁ ▸ (r₀.mono le_rfl fun _ => Finset.subset_union_left).seq
      (r₁.mono le_rfl fun _ => Finset.subset_union_right)⟩

end Turing.MultiTapeTM
