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
* `Turing.MultiTapeTM.exists_runPath_seq`: run paths compose, and the composed path visits only
  cells that the two paths visit.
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

/-- **Sequential composition of runs.** A run path of `tm₀` to a halted configuration and a run path
of `tm₁` started where `tm₀` halted combine into a run path of `seq`: the first path up to its first
halted configuration, followed by the second. Time and space are bounded by the sums of the
component bounds, and the composed path visits only cells that they visit. -/
theorem exists_runPath_seq {p₀ : tm₀.RunPath input} (h₀ : p₀.last.Halted)
    {p₁ : tm₁.RunPath input} (h₁ : p₁.head = p₀.last.withState (some tm₁.q₀)) :
    ∃ p : (tm₀.seq tm₁).RunPath input, p.head = p₀.head.mapState (handOver tm₁.q₀) ∧
      p.last = p₁.last.mapState (Option.map .inr) ∧ p.length ≤ p₀.length + p₁.length ∧
      p.space ≤ p₀.space + p₁.space ∧
      ∀ i, p.visitedByTapeHead i ⊆ p₀.visitedByTapeHead i ∪ p₁.visitedByTapeHead i := by
  -- `seq` takes the running steps of `tm₀`, then the steps of `tm₁`
  obtain ⟨q₀, hh₀, hl₀, hlen₀, hmem₀⟩ := p₀.exists_running h₀
  let p : (tm₀.seq tm₁).RunPath input :=
    (q₀.map (combineLeftHom (handOver_some _))).smash (p₁.map combineRightHom)
    (by simp [hl₀, h₁, Cfg.mapState, Cfg.withState, show p₀.last.state = none from h₀])
  have hv : ∀ i, p.visitedByTapeHead i ⊆ p₀.visitedByTapeHead i ∪ p₁.visitedByTapeHead i := by
    intro i z hz
    obtain ⟨c, hc, rfl⟩ := p.mem_visitedByTapeHead.mp hz
    rcases RelSeries.mem_or_mem_of_mem_smash hc with hc | hc <;>
      obtain ⟨c', hc', rfl⟩ := RelSeries.exists_of_mem_map hc
    · exact Finset.mem_union_left _ (p₀.mem_visitedByTapeHead.mpr ⟨c', hmem₀ c' hc', rfl⟩)
    · exact Finset.mem_union_right _ (p₁.mem_visitedByTapeHead.mpr ⟨c', hc', rfl⟩)
  exact ⟨p, by simp [p, hh₀], by simp [p], by simp [p]; lia,
    (Finset.sum_le_sum fun i _ => (Finset.card_le_card (hv i)).trans
      (Finset.card_union_le _ _)).trans_eq Finset.sum_add_distrib, hv⟩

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
  obtain ⟨ws', e₀, hQ₀, p₀, hh₀, hl₀, ht₀, hs₀⟩ := h₀ input ws out hP₀
  obtain ⟨ws'', e₁, hQ₁, p₁, hh₁, hl₁, ht₁, hs₁⟩ :=
    h₁ input ws' (out ++ e₀) (hmid input ws ws' e₀ hP₀ hQ₀)
  obtain ⟨p, hh, hl, ht, hs, _⟩ := exists_runPath_seq (p₀ := p₀) (p₁ := p₁)
    (by rw [hl₀]; rfl) (by simp [hh₁, hl₀])
  exact ⟨ws'', e₀ ++ e₁, ⟨ws', e₀, e₁, hQ₀, hQ₁, rfl⟩, p, by simp [hh, hh₀]; rfl,
    by simp [hl, hl₁], ht.trans (Nat.add_le_add ht₀ ht₁),
    hs.trans (Nat.add_le_add hs₀ hs₁)⟩

end Turing.MultiTapeTM
