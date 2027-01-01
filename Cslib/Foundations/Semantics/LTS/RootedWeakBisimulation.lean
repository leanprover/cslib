/-
Copyright (c) 2026 Coleman Maher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Coleman Maher
-/

module

public import Cslib.Foundations.Semantics.LTS.Bisimulation

/-! # Rooted Weak Bisimilarity (Observational Congruence)

In process calculi with silent actions (`τ`), weak bisimilarity (`≈`) abstracts away from internal
computation, but fails in general to be preserved by nondeterministic choice (`+`), because an
initial `τ`-step may silently resolve a choice whereas a zero-step match in `STr` does not.

Following Milner [Milner80] and Sangiorgi [Sangiorgi2011] (Section 4.4), *rooted weak bisimilarity*
(also known as *observational congruence* or *weak bisimulation congruence*, denoted `≈ᶜ`) repairs
this by requiring every single-step challenge from the root state—including `τ`-steps—to be matched
by a non-reflexive saturated transition (`STrPlus`, performing at least one actual transition) whose
derivatives are weakly bisimilar.

## Main definitions

- `LTS.STrPlus lts s μ s'`: non-reflexive saturated transition (`s ⇒τ* · →μ · ⇒τ* s'`), performing
  at least one step even when `μ = τ`.
- `LTS.IsStable lts s`: `s` has no outgoing `τ`-transitions.
- `LTS.RootedWeakBisimilarity lts₁ lts₂`: states whose single-step transitions match via `STrPlus`
  into `WeakBisimilarity`.
- `LTS.HomRootedWeakBisimilarity lts`: homogeneous rooted weak bisimilarity on a single LTS.

## Notations

- `s₁ ≈ᶜ[lts₁,lts₂] s₂`: `s₁` and `s₂` are rooted weakly bisimilar between `lts₁` and `lts₂`.
- `s₁ ≈ᶜ[lts] s₂`: `s₁` and `s₂` are rooted weakly bisimilar in `lts`.

## Main statements

- `LTS.sTrPlus_iff_sTr_of_ne_τ`: for visible labels `μ ≠ τ`, `STrPlus` coincides with `STr`.
- `LTS.sTrPlus_τ_iff_transGen`: for `τ`, `STrPlus` is the transitive closure of `τ`-transitions.
- `LTS.Bisimilarity.weakBisimilarity`: strong bisimilarity implies weak bisimilarity.
- `LTS.Bisimilarity.rootedWeakBisimilarity`: strong bisimilarity implies rooted weak bisimilarity.
- `LTS.RootedWeakBisimilarity.weakBisimilarity`: rooted weak bisimilarity implies weak bisimilarity.
- `LTS.RootedWeakBisimilarity.follow_sTrPlus_fst`, `LTS.RootedWeakBisimilarity.follow_sTrPlus_snd`:
  rooted weak bisimilarity lifts across `STrPlus` challenges.
- `LTS.HomRootedWeakBisimilarity.eqv`: homogeneous rooted weak bisimilarity is an equivalence
  relation.
- `LTS.IsStable.weakBisimilarity_iff_rootedWeakBisimilarity`: on stable states, weak bisimilarity
  and rooted weak bisimilarity coincide.

## References

* [R. Milner, *A Calculus of Communicating Systems*][Milner80]
* [D. Sangiorgi, *Introduction to Bisimulation and Coinduction*][Sangiorgi2011]
-/

@[expose] public section

namespace Cslib.LTS

variable {State State₁ State₂ State₃ Label : Type*}
  {lts : LTS State Label} {lts₁ : LTS State₁ Label}
  {lts₂ : LTS State₂ Label} {lts₃ : LTS State₃ Label}

section STrPlus

/-! ## Non-reflexive saturated transitions and stability -/

/-- A non-reflexive saturated transition `s₁ ⇒τ* s₂ →μ s₃ ⇒τ* s₄`, requiring at least one actual
transition even when `μ = HasTau.τ`. This corresponds to `⇒μ` (as opposed to `⇒μ̂`) in
[Sangiorgi2011]. -/
@[mk_iff]
inductive STrPlus [HasTau Label] (lts : LTS State Label) : State → Label → State → Prop where
  | tr : lts.τSTr s₁ s₂ → lts.Tr s₂ μ s₃ → lts.τSTr s₃ s₄ → lts.STrPlus s₁ μ s₄

/-- Any single-step transition is a non-reflexive saturated transition. -/
theorem STrPlus.single [HasTau Label] {lts : LTS State Label} (h : lts.Tr s μ s') :
    lts.STrPlus s μ s' :=
  .tr .refl h .refl

/-- Every non-reflexive saturated transition is a saturated transition. -/
theorem STrPlus.toSTr [HasTau Label] {lts : LTS State Label} (h : lts.STrPlus s μ s') :
    lts.STr s μ s' := by
  rcases h with ⟨h₁, h₂, h₃⟩
  exact .tr h₁ h₂ h₃

/-- Every non-reflexive saturated `τ`-transition is a saturated `τ`-chain. -/
theorem STrPlus.to_τSTr [HasTau Label] {lts : LTS State Label} (h : lts.STrPlus s HasTau.τ s') :
    lts.τSTr s s' :=
  (lts.sTr_τSTr_iff).mp h.toSTr

/-- Prepending `τ`-transitions preserves `STrPlus`. -/
theorem STrPlus.prepend_τSTr [HasTau Label] {lts : LTS State Label}
    (h₁ : lts.τSTr s₁ s₂) (h₂ : lts.STrPlus s₂ μ s₃) : lts.STrPlus s₁ μ s₃ := by
  rcases h₂ with ⟨ha, hb, hc⟩
  exact .tr (h₁.trans ha) hb hc

/-- Appending `τ`-transitions preserves `STrPlus`. -/
theorem STrPlus.append_τSTr [HasTau Label] {lts : LTS State Label}
    (h₁ : lts.STrPlus s₁ μ s₂) (h₂ : lts.τSTr s₂ s₃) : lts.STrPlus s₁ μ s₃ := by
  rcases h₁ with ⟨ha, hb, hc⟩
  exact .tr ha hb (hc.trans h₂)

/-- Composing a non-reflexive saturated `τ`-transition with any saturated transition yields a
non-reflexive saturated transition. -/
theorem STrPlus.comp_sTr [HasTau Label] {lts : LTS State Label}
    (h₁ : lts.STrPlus s₁ HasTau.τ s₂) (h₂ : lts.STr s₂ μ s₃) : lts.STrPlus s₁ μ s₃ := by
  cases h₂ with
  | refl => exact h₁
  | tr ha hb hc => exact .tr (h₁.to_τSTr.trans ha) hb hc

/-- Composing a saturated transition with a non-reflexive saturated `τ`-transition on the right
yields a non-reflexive saturated transition. -/
theorem STrPlus.sTr_comp [HasTau Label] {lts : LTS State Label}
    (h₁ : lts.STr s₁ μ s₂) (h₂ : lts.STrPlus s₂ HasTau.τ s₃) : lts.STrPlus s₁ μ s₃ := by
  cases h₁ with
  | refl => exact h₂
  | tr ha hb hc => exact .tr ha hb (hc.trans h₂.to_τSTr)

/-- For any label other than `τ`, `STrPlus` and `STr` coincide. -/
theorem sTrPlus_iff_sTr_of_ne_τ [HasTau Label] {lts : LTS State Label} {s s' : State} {μ : Label}
    (hμ : μ ≠ HasTau.τ) : lts.STrPlus s μ s' ↔ lts.STr s μ s' := by
  refine ⟨STrPlus.toSTr, fun h => ?_⟩
  cases h with
  | refl => exact absurd rfl hμ
  | tr h₁ h₂ h₃ => exact .tr h₁ h₂ h₃

/-- Non-reflexive saturated `τ`-transitions are exactly nonempty `τ`-transition chains. -/
theorem sTrPlus_τ_iff_transGen [HasTau Label] {lts : LTS State Label} {s s' : State} :
    lts.STrPlus s HasTau.τ s' ↔ Relation.TransGen (Tr.toRelation lts HasTau.τ) s s' := by
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    exact Relation.TransGen.trans_right h₁ (Relation.TransGen.head' h₂ h₃)
  · intro h
    induction h with
    | single htr => exact .single htr
    | tail _ htr ih => exact ih.append_τSTr (.single htr)

/-- Head decomposition of a non-reflexive saturated transition: either the first step is already
a `μ`-transition followed by `τ*`, or the first step is a `τ`-transition followed by `STr`. -/
theorem STrPlus.first_step [HasTau Label] {lts : LTS State Label} {s s' : State} {μ : Label}
    (h : lts.STrPlus s μ s') :
    (∃ s₁, lts.Tr s μ s₁ ∧ lts.τSTr s₁ s') ∨
      (∃ s₁, lts.Tr s HasTau.τ s₁ ∧ lts.STr s₁ μ s') := by
  rcases h with ⟨hτ₁, htr, hτ₂⟩
  cases hτ₁ using Relation.ReflTransGen.head_induction_on with
  | refl => exact .inl ⟨_, htr, hτ₂⟩
  | head hstep hrest => exact .inr ⟨_, hstep, .tr hrest htr hτ₂⟩

/-- A state in an LTS is *stable* if it has no outgoing `τ`-transitions. -/
def IsStable [HasTau Label] (lts : LTS State Label) (s : State) : Prop :=
  ∀ s', ¬lts.Tr s HasTau.τ s'

/-- A stable state can reach only itself via `τ`-transitions. -/
theorem IsStable.τSTr_eq [HasTau Label] {lts : LTS State Label} {s s' : State}
    (hs : lts.IsStable s) (htr : lts.τSTr s s') : s' = s := by
  cases htr using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | head hstep _ => exact absurd hstep (hs _)

/-- A stable state can reach only itself via a saturated `τ`-transition. -/
theorem IsStable.sTr_τ_eq [HasTau Label] {lts : LTS State Label} {s s' : State}
    (hs : lts.IsStable s) (htr : lts.STr s HasTau.τ s') : s' = s :=
  hs.τSTr_eq ((lts.sTr_τSTr_iff).mp htr)

/-- From a stable state, a saturated transition with a visible label `μ ≠ τ` must begin
immediately with a `μ`-transition. -/
theorem IsStable.sTr_of_ne_τ [HasTau Label] {lts : LTS State Label} {s s' : State} {μ : Label}
    (hs : lts.IsStable s) (htr : lts.STr s μ s') (hμ : μ ≠ HasTau.τ) :
    ∃ s₁, lts.Tr s μ s₁ ∧ lts.τSTr s₁ s' := by
  cases htr with
  | refl => exact absurd rfl hμ
  | tr h₁ h₂ h₃ =>
    obtain rfl := hs.τSTr_eq h₁
    exact ⟨_, h₂, h₃⟩

end STrPlus

section WeakBisimilarityLemmas

/-! ## Additional properties of weak bisimulation and weak bisimilarity -/

/-- Every strong bisimulation is an sw-bisimulation. -/
theorem IsBisimulation.isSWBisimulation [HasTau Label]
    (h : IsBisimulation lts₁ lts₂ r) : IsSWBisimulation lts₁ lts₂ r := by
  intro s₁ s₂ hr μ
  refine ⟨fun s₁' htr => ?_, fun s₂' htr => ?_⟩
  · obtain ⟨s₂', htr₂, hr'⟩ := (h hr μ).1 s₁' htr
    exact ⟨s₂', .single htr₂, hr'⟩
  · obtain ⟨s₁', htr₁, hr'⟩ := (h hr μ).2 s₂' htr
    exact ⟨s₁', .single htr₁, hr'⟩

/-- Every strong bisimulation is a weak bisimulation. -/
theorem IsBisimulation.isWeakBisimulation [HasTau Label]
    (h : IsBisimulation lts₁ lts₂ r) : IsWeakBisimulation lts₁ lts₂ r :=
  h.isSWBisimulation.isWeakBisimulation

/-- Strong bisimilarity implies weak bisimilarity. -/
theorem Bisimilarity.weakBisimilarity [HasTau Label]
    (h : s₁ ~[lts₁,lts₂] s₂) : s₁ ≈[lts₁,lts₂] s₂ := by
  rcases h with ⟨r, hr, hbisim⟩
  exact ⟨r, hr, hbisim.isWeakBisimulation⟩

/-- Weak bisimilarity is itself a weak bisimulation. -/
theorem WeakBisimilarity.isWeakBisimulation [HasTau Label]
    (lts₁ : LTS State₁ Label) (lts₂ : LTS State₂ Label) :
    IsWeakBisimulation lts₁ lts₂ (WeakBisimilarity lts₁ lts₂) :=
  Bisimilarity.isBisimulation lts₁.saturate lts₂.saturate

/-- Weak bisimilarity is an sw-bisimulation. -/
theorem WeakBisimilarity.isSWBisimulation [HasTau Label]
    (lts₁ : LTS State₁ Label) (lts₂ : LTS State₂ Label) :
    IsSWBisimulation lts₁ lts₂ (WeakBisimilarity lts₁ lts₂) :=
  (WeakBisimilarity.isWeakBisimulation lts₁ lts₂).isSwBisimulation

/-- Follow a single transition of the first state across weak bisimilarity. -/
theorem WeakBisimilarity.follow_fst [HasTau Label]
    (h : s₁ ≈[lts₁,lts₂] s₂) (htr : lts₁.Tr s₁ μ s₁') :
    ∃ s₂', lts₂.STr s₂ μ s₂' ∧ s₁' ≈[lts₁,lts₂] s₂' :=
  ((WeakBisimilarity.isSWBisimulation lts₁ lts₂) h μ).1 s₁' htr

/-- Follow a single transition of the second state across weak bisimilarity. -/
theorem WeakBisimilarity.follow_snd [HasTau Label]
    (h : s₁ ≈[lts₁,lts₂] s₂) (htr : lts₂.Tr s₂ μ s₂') :
    ∃ s₁', lts₁.STr s₁ μ s₁' ∧ s₁' ≈[lts₁,lts₂] s₂' :=
  ((WeakBisimilarity.isSWBisimulation lts₁ lts₂) h μ).2 s₂' htr

/-- Follow a saturated transition of the first state across weak bisimilarity. -/
theorem WeakBisimilarity.follow_sTr_fst [HasTau Label]
    (h : s₁ ≈[lts₁,lts₂] s₂) (htr : lts₁.STr s₁ μ s₁') :
    ∃ s₂', lts₂.STr s₂ μ s₂' ∧ s₁' ≈[lts₁,lts₂] s₂' :=
  Bisimilarity.follow_fst h htr

/-- Follow a saturated transition of the second state across weak bisimilarity. -/
theorem WeakBisimilarity.follow_sTr_snd [HasTau Label]
    (h : s₁ ≈[lts₁,lts₂] s₂) (htr : lts₂.STr s₂ μ s₂') :
    ∃ s₁', lts₁.STr s₁ μ s₁' ∧ s₁' ≈[lts₁,lts₂] s₂' :=
  Bisimilarity.follow_snd h htr

/-- Follow a chain of `τ`-transitions of the first state across weak bisimilarity. -/
theorem WeakBisimilarity.follow_τSTr_fst [HasTau Label]
    (h : s₁ ≈[lts₁,lts₂] s₂) (htr : lts₁.τSTr s₁ s₁') :
    ∃ s₂', lts₂.τSTr s₂ s₂' ∧ s₁' ≈[lts₁,lts₂] s₂' := by
  obtain ⟨s₂', hstr, hr⟩ := h.follow_sTr_fst ((lts₁.sTr_τSTr_iff).mpr htr)
  exact ⟨s₂', (lts₂.sTr_τSTr_iff).mp hstr, hr⟩

/-- Follow a chain of `τ`-transitions of the second state across weak bisimilarity. -/
theorem WeakBisimilarity.follow_τSTr_snd [HasTau Label]
    (h : s₁ ≈[lts₁,lts₂] s₂) (htr : lts₂.τSTr s₂ s₂') :
    ∃ s₁', lts₁.τSTr s₁ s₁' ∧ s₁' ≈[lts₁,lts₂] s₂' := by
  obtain ⟨s₁', hstr, hr⟩ := h.follow_sTr_snd ((lts₂.sTr_τSTr_iff).mpr htr)
  exact ⟨s₁', (lts₁.sTr_τSTr_iff).mp hstr, hr⟩

/-- Any weak bisimulation is contained in weak bisimilarity. -/
theorem IsWeakBisimulation.le_weakBisimilarity [HasTau Label]
    (h : IsWeakBisimulation lts₁ lts₂ r) : r ≤ (· ≈[lts₁,lts₂] ·) :=
  fun _ _ hr => ⟨r, hr, h⟩

/-- Any sw-bisimulation is contained in weak bisimilarity. -/
theorem IsSWBisimulation.le_weakBisimilarity [HasTau Label]
    (h : IsSWBisimulation lts₁ lts₂ r) : r ≤ (· ≈[lts₁,lts₂] ·) :=
  h.isWeakBisimulation.le_weakBisimilarity

instance [HasTau Label] : IsEquiv State (· ≈[lts] ·) where
  refl := HomWeakBisimilarity.refl
  symm _ _ := WeakBisimilarity.symm
  trans _ _ _ := WeakBisimilarity.trans

/-- `calc` support for weak bisimilarity. -/
instance [HasTau Label] :
    Trans (· ≈[lts₁,lts₂] ·) (· ≈[lts₂,lts₃] ·) (· ≈[lts₁,lts₃] ·) where
  trans := WeakBisimilarity.trans

end WeakBisimilarityLemmas

section RootedWeakBisimilarity

/-! ## Rooted weak bisimilarity -/

/-- Two states `s₁` and `s₂` are *rooted weakly bisimilar* (or *observationally congruent*,
Definition 4.4.4 in [Sangiorgi2011]) if every single-step transition of either state can be
matched by a non-reflexive saturated transition (`STrPlus`) of the other to weakly bisimilar
derivatives. -/
def RootedWeakBisimilarity [HasTau Label] (lts₁ : LTS State₁ Label) (lts₂ : LTS State₂ Label)
    (s₁ : State₁) (s₂ : State₂) : Prop :=
  ∀ μ,
    (∀ s₁', lts₁.Tr s₁ μ s₁' → ∃ s₂', lts₂.STrPlus s₂ μ s₂' ∧ s₁' ≈[lts₁,lts₂] s₂') ∧
    (∀ s₂', lts₂.Tr s₂ μ s₂' → ∃ s₁', lts₁.STrPlus s₁ μ s₁' ∧ s₁' ≈[lts₁,lts₂] s₂')

/-- Notation for rooted weak bisimilarity between two LTSs. -/
scoped notation s:max " ≈ᶜ[" lts₁ "," lts₂ "] " s':max =>
  RootedWeakBisimilarity lts₁ lts₂ s s'

/-- Homogeneous rooted weak bisimilarity compares states in the same LTS. -/
abbrev HomRootedWeakBisimilarity [HasTau Label] (lts : LTS State Label) :=
  RootedWeakBisimilarity lts lts

/-- Notation for homogeneous rooted weak bisimilarity. -/
scoped notation s:max " ≈ᶜ[" lts "] " s':max => HomRootedWeakBisimilarity lts s s'

/-- Follow a transition of the first state across rooted weak bisimilarity. -/
theorem RootedWeakBisimilarity.follow_fst [HasTau Label]
    (h : s₁ ≈ᶜ[lts₁,lts₂] s₂) (htr : lts₁.Tr s₁ μ s₁') :
    ∃ s₂', lts₂.STrPlus s₂ μ s₂' ∧ s₁' ≈[lts₁,lts₂] s₂' :=
  (h μ).1 s₁' htr

/-- Follow a transition of the second state across rooted weak bisimilarity. -/
theorem RootedWeakBisimilarity.follow_snd [HasTau Label]
    (h : s₁ ≈ᶜ[lts₁,lts₂] s₂) (htr : lts₂.Tr s₂ μ s₂') :
    ∃ s₁', lts₁.STrPlus s₁ μ s₁' ∧ s₁' ≈[lts₁,lts₂] s₂' :=
  (h μ).2 s₂' htr

/-- Strong bisimilarity implies rooted weak bisimilarity (Lemma 4.4.6(2) in [Sangiorgi2011]). -/
theorem Bisimilarity.rootedWeakBisimilarity [HasTau Label]
    (h : s₁ ~[lts₁,lts₂] s₂) : s₁ ≈ᶜ[lts₁,lts₂] s₂ := by
  intro μ
  refine ⟨fun s₁' htr => ?_, fun s₂' htr => ?_⟩
  · obtain ⟨s₂', htr₂, h'⟩ := h.follow_fst htr
    exact ⟨s₂', .single htr₂, h'.weakBisimilarity⟩
  · obtain ⟨s₁', htr₁, h'⟩ := h.follow_snd htr
    exact ⟨s₁', .single htr₁, h'.weakBisimilarity⟩

/-- Rooted weak bisimilarity implies weak bisimilarity (Lemma 4.4.6(2) in [Sangiorgi2011]). -/
theorem RootedWeakBisimilarity.weakBisimilarity [HasTau Label]
    (h : s₁ ≈ᶜ[lts₁,lts₂] s₂) : s₁ ≈[lts₁,lts₂] s₂ := by
  let r : State₁ → State₂ → Prop := fun x₁ x₂ =>
    (x₁ = s₁ ∧ x₂ = s₂) ∨ x₁ ≈[lts₁,lts₂] x₂
  have hsw : IsSWBisimulation lts₁ lts₂ r := by
    rintro x₁ x₂ (⟨rfl, rfl⟩ | hweak) μ
    · refine ⟨fun x₁' htr => ?_, fun x₂' htr => ?_⟩
      · obtain ⟨x₂', hplus, h'⟩ := h.follow_fst htr
        exact ⟨x₂', hplus.toSTr, .inr h'⟩
      · obtain ⟨x₁', hplus, h'⟩ := h.follow_snd htr
        exact ⟨x₁', hplus.toSTr, .inr h'⟩
    · refine ⟨fun x₁' htr => ?_, fun x₂' htr => ?_⟩
      · obtain ⟨x₂', hstr, h'⟩ := hweak.follow_fst htr
        exact ⟨x₂', hstr, .inr h'⟩
      · obtain ⟨x₁', hstr, h'⟩ := hweak.follow_snd htr
        exact ⟨x₁', hstr, .inr h'⟩
  exact hsw.le_weakBisimilarity s₁ s₂ (.inl ⟨rfl, rfl⟩)

/-- Homogeneous rooted weak bisimilarity is reflexive. -/
@[refl]
theorem HomRootedWeakBisimilarity.refl [HasTau Label] {lts : LTS State Label} (s : State) :
    s ≈ᶜ[lts] s :=
  (HomBisimilarity.refl s).rootedWeakBisimilarity

/-- Rooted weak bisimilarity is symmetric. -/
@[symm]
theorem RootedWeakBisimilarity.symm [HasTau Label]
    (h : s₁ ≈ᶜ[lts₁,lts₂] s₂) : s₂ ≈ᶜ[lts₂,lts₁] s₁ := by
  intro μ
  refine ⟨fun s₂' htr => ?_, fun s₁' htr => ?_⟩
  · obtain ⟨s₁', hplus, h'⟩ := h.follow_snd htr
    exact ⟨s₁', hplus, h'.symm⟩
  · obtain ⟨s₂', hplus, h'⟩ := h.follow_fst htr
    exact ⟨s₂', hplus, h'.symm⟩

/-- Rooted weak bisimilarity lifts across non-reflexive saturated challenges from the first
state. -/
theorem RootedWeakBisimilarity.follow_sTrPlus_fst [HasTau Label]
    (h : s₁ ≈ᶜ[lts₁,lts₂] s₂) (htr : lts₁.STrPlus s₁ μ s₁') :
    ∃ s₂', lts₂.STrPlus s₂ μ s₂' ∧ s₁' ≈[lts₁,lts₂] s₂' := by
  rcases htr.first_step with ⟨a₁, hstep, hτ⟩ | ⟨a₁, hstep, hstr⟩
  · obtain ⟨a₂, hplus, ha⟩ := h.follow_fst hstep
    obtain ⟨s₂', hτ₂, hs⟩ := ha.follow_τSTr_fst hτ
    exact ⟨s₂', hplus.append_τSTr hτ₂, hs⟩
  · obtain ⟨a₂, hplus, ha⟩ := h.follow_fst hstep
    obtain ⟨s₂', hstr₂, hs⟩ := ha.follow_sTr_fst hstr
    exact ⟨s₂', hplus.comp_sTr hstr₂, hs⟩

/-- Rooted weak bisimilarity lifts across non-reflexive saturated challenges from the second
state. -/
theorem RootedWeakBisimilarity.follow_sTrPlus_snd [HasTau Label]
    (h : s₁ ≈ᶜ[lts₁,lts₂] s₂) (htr : lts₂.STrPlus s₂ μ s₂') :
    ∃ s₁', lts₁.STrPlus s₁ μ s₁' ∧ s₁' ≈[lts₁,lts₂] s₂' := by
  obtain ⟨s₁', hplus, h'⟩ := h.symm.follow_sTrPlus_fst htr
  exact ⟨s₁', hplus, h'.symm⟩

/-- Rooted weak bisimilarity is transitive (Lemma 4.4.6(1) in [Sangiorgi2011]). -/
theorem RootedWeakBisimilarity.trans [HasTau Label]
    (h₁₂ : s₁ ≈ᶜ[lts₁,lts₂] s₂) (h₂₃ : s₂ ≈ᶜ[lts₂,lts₃] s₃) :
    s₁ ≈ᶜ[lts₁,lts₃] s₃ := by
  intro μ
  refine ⟨fun s₁' htr => ?_, fun s₃' htr => ?_⟩
  · obtain ⟨s₂', hplus₂, hw₁₂⟩ := h₁₂.follow_fst htr
    obtain ⟨s₃', hplus₃, hw₂₃⟩ := h₂₃.follow_sTrPlus_fst hplus₂
    exact ⟨s₃', hplus₃, hw₁₂.trans hw₂₃⟩
  · obtain ⟨s₂', hplus₂, hw₂₃⟩ := h₂₃.follow_snd htr
    obtain ⟨s₁', hplus₁, hw₁₂⟩ := h₁₂.follow_sTrPlus_snd hplus₂
    exact ⟨s₁', hplus₁, hw₁₂.trans hw₂₃⟩

/-- Homogeneous rooted weak bisimilarity is an equivalence relation. -/
theorem HomRootedWeakBisimilarity.eqv [HasTau Label] {lts : LTS State Label} :
    Equivalence (· ≈ᶜ[lts] ·) where
  refl := HomRootedWeakBisimilarity.refl
  symm := RootedWeakBisimilarity.symm
  trans := RootedWeakBisimilarity.trans

instance [HasTau Label] : IsEquiv State (· ≈ᶜ[lts] ·) where
  refl := HomRootedWeakBisimilarity.refl
  symm _ _ := RootedWeakBisimilarity.symm
  trans _ _ _ := RootedWeakBisimilarity.trans

/-- `calc` support for rooted weak bisimilarity. -/
instance [HasTau Label] :
    Trans (· ≈ᶜ[lts₁,lts₂] ·) (· ≈ᶜ[lts₂,lts₃] ·) (· ≈ᶜ[lts₁,lts₃] ·) where
  trans := RootedWeakBisimilarity.trans

/-- On stable states (those with no outgoing `τ`-transitions), weak bisimilarity and rooted weak
bisimilarity coincide (Exercise 4.4.8 in [Sangiorgi2011]). -/
theorem IsStable.weakBisimilarity_iff_rootedWeakBisimilarity [HasTau Label]
    (h₁ : lts₁.IsStable s₁) (h₂ : lts₂.IsStable s₂) :
    s₁ ≈[lts₁,lts₂] s₂ ↔ s₁ ≈ᶜ[lts₁,lts₂] s₂ := by
  refine ⟨fun hw μ => ⟨fun s₁' htr => ?_, fun s₂' htr => ?_⟩,
    RootedWeakBisimilarity.weakBisimilarity⟩
  · have hμ : μ ≠ HasTau.τ := fun hτ => h₁ s₁' (hτ ▸ htr)
    obtain ⟨s₂', hstr, hw'⟩ := hw.follow_fst htr
    exact ⟨s₂', (sTrPlus_iff_sTr_of_ne_τ hμ).mpr hstr, hw'⟩
  · have hμ : μ ≠ HasTau.τ := fun hτ => h₂ s₂' (hτ ▸ htr)
    obtain ⟨s₁', hstr, hw'⟩ := hw.follow_snd htr
    exact ⟨s₁', (sTrPlus_iff_sTr_of_ne_τ hμ).mpr hstr, hw'⟩

end RootedWeakBisimilarity

end Cslib.LTS
