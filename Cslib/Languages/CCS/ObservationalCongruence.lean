/-
Copyright (c) 2026 Coleman Maher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Coleman Maher
-/

module

public import Cslib.Foundations.Data.HasFresh
public import Cslib.Foundations.Semantics.LTS.RootedWeakBisimulation
public import Cslib.Languages.CCS.BehaviouralTheory

/-! # Weak Behavioural Theory and Milner's Observational Congruence in CCS

In CCS [Milner80], weak bisimilarity (`≈`) satisfies `τ.P ≈ P` and is preserved by action prefix,
parallel composition, and restriction, yet fails to be preserved by nondeterministic choice (`+`).
Rooted weak bisimilarity (`≈ᶜ`, called *observational congruence* by Milner and *weak bisimulation
congruence* in [Sangiorgi2011], Section 4.4) restores congruence across all CCS contexts and
satisfies Milner's three equational `τ`-laws.

Furthermore, whenever a fresh visible action name is available (for instance when `[HasFresh Name]`
holds and the constant definitions reference finitely many names, including constant-free CCS or any
`[Finite Constant]`), Milner's full abstraction theorem holds: `P ≈ᶜ Q` if and only if
`P + R ≈ Q + R` for all `R`, if and only if `C[P] ≈ C[Q]` for all CCS contexts `C`. Consequently,
`≈ᶜ` is the coarsest (largest) congruence on CCS processes contained in weak bisimilarity `≈`.

## Main definitions

- `CCS.Act.nameList`, `CCS.Process.nameList`: syntactic list of channel names occurring in an
  action or process.
- `CCS.observationalCongruence`: `LawfulCongruence` instance for rooted weak bisimilarity `≈ᶜ` on
  CCS processes.

## Main results

- `CCS.weakBisimilarity_tau_pre`: `τ.P ≈ P`.
- `CCS.weakBisimilarity_congr_pre`, `CCS.weakBisimilarity_congr_par`,
  `CCS.weakBisimilarity_congr_res`: weak bisimilarity is preserved by prefix, parallel composition,
  and restriction (Theorem 4.2.13 in [Sangiorgi2011]).
- `CCS.weakBisimilarity_not_congr_choice`: weak bisimilarity is not preserved by choice (`+`):
  `τ.a.𝟎 ≈ a.𝟎` whereas `(τ.a.𝟎 + ā.𝟎) ≉ (a.𝟎 + ā.𝟎)`.
- `CCS.rootedWeakBisimilarity_is_congruence`: observational congruence `≈ᶜ` is preserved by all
  CCS contexts (Theorem 4.4.7 in [Sangiorgi2011]).
- `CCS.rootedWeakBisimilarity_tau_law₁`, `CCS.rootedWeakBisimilarity_tau_law₂`,
  `CCS.rootedWeakBisimilarity_tau_law₃`: Milner's three `τ`-laws for `≈ᶜ` (Lemma 4.4.12 in
  [Sangiorgi2011]):
  1. `μ.τ.P ≈ᶜ μ.P`
  2. `P + τ.P ≈ᶜ τ.P`
  3. `μ.(P + τ.Q) + μ.Q ≈ᶜ μ.(P + τ.Q)`
- `CCS.not_bisimilarity_tau_tau_nil`, `CCS.not_rootedWeakBisimilarity_tau_nil`: strict inclusions
  `~ ⊊ ≈ᶜ ⊊ ≈` on CCS processes.
- `CCS.rootedWeakBisimilarity_iff_forall_choice_weakBisimilarity`,
  `CCS.rootedWeakBisimilarity_iff_forall_context_weakBisimilarity`: Milner's full abstraction
  theorem for observational congruence (Theorem 4.4.11 in [Sangiorgi2011]).
- `CCS.le_rootedWeakBisimilarity_of_choice_congr`, `CCS.observationalCongruence_largest`:
  `≈ᶜ` is the coarsest congruence on CCS processes contained in weak bisimilarity `≈`.
- `CCS.bisimilarity_res_com_pre`, `CCS.bisimilarity_res_of_not_mem_nameList`,
  `CCS.weakBisimilarity_res_com_pre`, `CCS.rootedWeakBisimilarity_pre_res_com_pre`: private-channel
  handshake synchronisation and restriction-elimination laws (`(ν a)(a.P | ā.Q) ≈ P | Q` and
  `μ.(ν a)(a.P | ā.Q) ≈ᶜ μ.(P | Q)` when `a` is fresh).

## References

* [R. Milner, *A Calculus of Communicating Systems*][Milner80]
* [D. Sangiorgi, *Introduction to Bisimulation and Coinduction*][Sangiorgi2011]
-/

@[expose] public section

namespace Cslib.CCS

open LTS Process Act

universe u v

variable {Name : Type u} {Constant : Type v}
  {defs : Constant → Option (Process Name Constant)}

section SaturatedTransitions

/-! ## Saturated transitions of CCS operators -/

/-- A terminated CCS process is stable (has no outgoing `τ`-transitions). -/
theorem isStable_of_terminated {p : Process Name Constant} (hp : Terminated p) :
    (lts (defs := defs)).IsStable p :=
  fun _ htr => not_tr_of_terminated hp htr

/-- A prefix process `μ.P` with `μ ≠ τ` is stable. -/
theorem isStable_pre_of_ne_τ {μ : Act Name} (hμ : μ ≠ Act.τ) (p : Process Name Constant) :
    (lts (defs := defs)).IsStable (pre μ p) := by
  intro p' htr
  exact hμ (pre_tr htr).1

/-- Nondeterministic choice preserves stability. -/
theorem isStable_choice {p q : Process Name Constant}
    (hp : (lts (defs := defs)).IsStable p) (hq : (lts (defs := defs)).IsStable q) :
    (lts (defs := defs)).IsStable (choice p q) := by
  intro r htr
  cases htr with
  | choiceL h => exact hp r h
  | choiceR h => exact hq r h

/-- A non-reflexive saturated transition lifts into the left branch of `choice`, because its first
step resolves the choice. -/
theorem sTrPlus_choiceL {p p' : Process Name Constant} {μ : Act Name}
    (r : Process Name Constant) (h : (lts (defs := defs)).STrPlus p μ p') :
    (lts (defs := defs)).STrPlus (choice p r) μ p' := by
  rcases h.first_step with ⟨p₁, htr, hτ⟩ | ⟨p₁, htr, hstr⟩
  · exact .tr .refl (Tr.choiceL htr) hτ
  · exact (STrPlus.single (Tr.choiceL htr)).comp_sTr hstr

/-- A non-reflexive saturated transition lifts into the right branch of `choice`. -/
theorem sTrPlus_choiceR {q q' : Process Name Constant} {μ : Act Name}
    (p : Process Name Constant) (h : (lts (defs := defs)).STrPlus q μ q') :
    (lts (defs := defs)).STrPlus (choice p q) μ q' := by
  rcases h.first_step with ⟨q₁, htr, hτ⟩ | ⟨q₁, htr, hstr⟩
  · exact .tr .refl (Tr.choiceR htr) hτ
  · exact (STrPlus.single (Tr.choiceR htr)).comp_sTr hstr

/-- Saturated `τ`-chains lift into the left component of parallel composition. -/
theorem τSTr_parL {p p' : Process Name Constant} (r : Process Name Constant)
    (h : (lts (defs := defs)).τSTr p p') :
    (lts (defs := defs)).τSTr (par p r) (par p' r) := by
  induction h with
  | refl => exact .refl
  | tail _ htr ih => exact ih.tail (.parL htr)

/-- Saturated `τ`-chains lift into the right component of parallel composition. -/
theorem τSTr_parR {q q' : Process Name Constant} (p : Process Name Constant)
    (h : (lts (defs := defs)).τSTr q q') :
    (lts (defs := defs)).τSTr (par p q) (par p q') := by
  induction h with
  | refl => exact .refl
  | tail _ htr ih => exact ih.tail (.parR htr)

/-- Saturated transitions lift into the left component of parallel composition. -/
theorem sTr_parL {p p' : Process Name Constant} {μ : Act Name} (r : Process Name Constant)
    (h : (lts (defs := defs)).STr p μ p') :
    (lts (defs := defs)).STr (par p r) μ (par p' r) := by
  cases h with
  | refl => exact .refl
  | tr h₁ h₂ h₃ => exact .tr (τSTr_parL r h₁) (.parL h₂) (τSTr_parL r h₃)

/-- Saturated transitions lift into the right component of parallel composition. -/
theorem sTr_parR {q q' : Process Name Constant} {μ : Act Name} (p : Process Name Constant)
    (h : (lts (defs := defs)).STr q μ q') :
    (lts (defs := defs)).STr (par p q) μ (par p q') := by
  cases h with
  | refl => exact .refl
  | tr h₁ h₂ h₃ => exact .tr (τSTr_parR p h₁) (.parR h₂) (τSTr_parR p h₃)

/-- Non-reflexive saturated transitions lift into the left component of parallel composition. -/
theorem sTrPlus_parL {p p' : Process Name Constant} {μ : Act Name} (r : Process Name Constant)
    (h : (lts (defs := defs)).STrPlus p μ p') :
    (lts (defs := defs)).STrPlus (par p r) μ (par p' r) := by
  rcases h with ⟨h₁, h₂, h₃⟩
  exact .tr (τSTr_parL r h₁) (.parL h₂) (τSTr_parL r h₃)

/-- Non-reflexive saturated transitions lift into the right component of parallel composition. -/
theorem sTrPlus_parR {q q' : Process Name Constant} {μ : Act Name} (p : Process Name Constant)
    (h : (lts (defs := defs)).STrPlus q μ q') :
    (lts (defs := defs)).STrPlus (par p q) μ (par p q') := by
  rcases h with ⟨h₁, h₂, h₃⟩
  exact .tr (τSTr_parR p h₁) (.parR h₂) (τSTr_parR p h₃)

/-- Synchronisation of complementary non-reflexive saturated transitions yields a non-reflexive
saturated `τ`-transition of their parallel composition. -/
theorem sTrPlus_com {p p' q q' : Process Name Constant} {μ μ' : Act Name}
    (hco : μ.Co μ') (hp : (lts (defs := defs)).STrPlus p μ p')
    (hq : (lts (defs := defs)).STrPlus q μ' q') :
    (lts (defs := defs)).STrPlus (par p q) Act.τ (par p' q') := by
  rcases hp with ⟨hp₁, htr_p, hp₂⟩
  rcases hq with ⟨hq₁, htr_q, hq₂⟩
  exact .tr ((τSTr_parL q hp₁).trans (τSTr_parR _ hq₁)) (.com hco htr_p htr_q)
    ((τSTr_parL _ hp₂).trans (τSTr_parR p' hq₂))

/-- Synchronisation of complementary saturated transitions yields a non-reflexive saturated
`τ`-transition, since complementary actions are always visible (`≠ τ`). -/
theorem sTrPlus_of_sTr_com {p p' q q' : Process Name Constant} {μ μ' : Act Name}
    (hco : μ.Co μ') (hp : (lts (defs := defs)).STr p μ p')
    (hq : (lts (defs := defs)).STr q μ' q') :
    (lts (defs := defs)).STrPlus (par p q) Act.τ (par p' q') := by
  have hvis := Act.co_isVisible hco
  exact sTrPlus_com hco
    ((sTrPlus_iff_sTr_of_ne_τ (Act.isVisible_neq_τ hvis.1)).mpr hp)
    ((sTrPlus_iff_sTr_of_ne_τ (Act.isVisible_neq_τ hvis.2)).mpr hq)

/-- Saturated `τ`-chains lift under restriction. -/
theorem τSTr_res {p p' : Process Name Constant} (a : Name)
    (h : (lts (defs := defs)).τSTr p p') :
    (lts (defs := defs)).τSTr (res a p) (res a p') := by
  induction h with
  | refl => exact .refl
  | tail _ htr ih => exact ih.tail (.res (by simp) (by simp) htr)

/-- Saturated transitions with unblocked labels lift under restriction. -/
theorem sTr_res {p p' : Process Name Constant} {μ : Act Name} (a : Name)
    (hna : μ ≠ Act.name a) (hca : μ ≠ Act.coname a)
    (h : (lts (defs := defs)).STr p μ p') :
    (lts (defs := defs)).STr (res a p) μ (res a p') := by
  cases h with
  | refl => exact .refl
  | tr h₁ h₂ h₃ => exact .tr (τSTr_res a h₁) (.res hna hca h₂) (τSTr_res a h₃)

/-- Non-reflexive saturated transitions with unblocked labels lift under restriction. -/
theorem sTrPlus_res {p p' : Process Name Constant} {μ : Act Name} (a : Name)
    (hna : μ ≠ Act.name a) (hca : μ ≠ Act.coname a)
    (h : (lts (defs := defs)).STrPlus p μ p') :
    (lts (defs := defs)).STrPlus (res a p) μ (res a p') := by
  rcases h with ⟨h₁, h₂, h₃⟩
  exact .tr (τSTr_res a h₁) (.res hna hca h₂) (τSTr_res a h₃)

end SaturatedTransitions

section WeakBehaviouralTheory

/-! ## Weak bisimilarity in CCS and non-congruence for choice -/

/-- `τ.P ≈ P`: silent prefix is invisible to weak bisimilarity. -/
@[simp]
theorem weakBisimilarity_tau_pre (p : Process Name Constant) :
    (pre Act.τ p) ≈[lts (defs := defs)] p := by
  let r : Process Name Constant → Process Name Constant → Prop :=
    fun x y => (x = pre Act.τ p ∧ y = p) ∨ x = y
  have hsw : IsSWBisimulation (lts (defs := defs)) (lts (defs := defs)) r := by
    rintro x y (⟨rfl, rfl⟩ | rfl) μ
    · refine ⟨fun x' htr => ?_, fun y' htr => ?_⟩
      · obtain ⟨rfl, rfl⟩ := pre_tr htr
        exact ⟨_, .refl, .inr rfl⟩
      · exact ⟨y', .tr (.single .pre) htr .refl, .inr rfl⟩
    · exact ⟨fun x' htr => ⟨x', .single htr, .inr rfl⟩,
        fun y' htr => ⟨y', .single htr, .inr rfl⟩⟩
  exact hsw.le_weakBisimilarity _ _ (.inl ⟨rfl, rfl⟩)

/-- `τ.𝟎` is not rooted weakly bisimilar to `𝟎`, showing `≈ᶜ ⊊ ≈` in CCS. -/
theorem not_rootedWeakBisimilarity_tau_nil :
    ¬((pre Act.τ nil : Process Name Constant) ≈ᶜ[lts (defs := defs)] nil) := by
  intro h
  obtain ⟨s', ⟨hτ₁, htr, _⟩, _⟩ := h.follow_fst .pre
  obtain rfl := (isStable_of_terminated (defs := defs) .nil).τSTr_eq hτ₁
  exact not_tr_of_terminated .nil htr

/-- `τ.𝟎` is not strongly bisimilar to `𝟎`. -/
theorem not_bisimilarity_tau_nil :
    ¬((pre Act.τ nil : Process Name Constant) ~[lts (defs := defs)] nil) :=
  fun h => not_rootedWeakBisimilarity_tau_nil h.rootedWeakBisimilarity

/-- Action prefix promotes weak bisimilarity directly to observational congruence:
`P ≈ Q → μ.P ≈ᶜ μ.Q` (Lemma 4.4.6(3) in [Sangiorgi2011]). -/
theorem rootedWeakBisimilarity_of_weakBisimilarity_pre {p q : Process Name Constant}
    (μ : Act Name) (h : p ≈[lts (defs := defs)] q) :
    (pre μ p) ≈ᶜ[lts (defs := defs)] (pre μ q) := by
  intro μ'
  refine ⟨fun p' htr => ?_, fun q' htr => ?_⟩
  · obtain ⟨rfl, rfl⟩ := pre_tr htr
    exact ⟨q, .single .pre, h⟩
  · obtain ⟨rfl, rfl⟩ := pre_tr htr
    exact ⟨p, .single .pre, h⟩

/-- Weak bisimilarity is preserved by action prefix: `P ≈ Q → μ.P ≈ μ.Q`. -/
theorem weakBisimilarity_congr_pre {p q : Process Name Constant} {μ : Act Name}
    (h : p ≈[lts (defs := defs)] q) :
    (pre μ p) ≈[lts (defs := defs)] (pre μ q) :=
  (rootedWeakBisimilarity_of_weakBisimilarity_pre μ h).weakBisimilarity

private inductive ResWeakBisim (a : Name)
    (defs : Constant → Option (Process Name Constant)) :
    Process Name Constant → Process Name Constant → Prop where
  | res {p q : Process Name Constant} :
      (p ≈[lts (defs := defs)] q) → ResWeakBisim a defs (res a p) (res a q)

/-- Weak bisimilarity is preserved by restriction: `P ≈ Q → (ν a) P ≈ (ν a) Q`
(Theorem 4.2.13 in [Sangiorgi2011]). -/
theorem weakBisimilarity_congr_res {p q : Process Name Constant} {a : Name}
    (hpq : p ≈[lts (defs := defs)] q) :
    (res a p) ≈[lts (defs := defs)] (res a q) := by
  have hsw : IsSWBisimulation (lts (defs := defs)) (lts (defs := defs))
      (ResWeakBisim a defs) := by
    intro s₁ s₂ hr μ
    cases hr with
    | res h =>
      refine ⟨fun _ htr => ?_, fun _ htr => ?_⟩
      · cases htr with
        | res hna hca htr_p =>
          obtain ⟨q', hstr, h'⟩ := h.follow_fst htr_p
          exact ⟨res a q', sTr_res a hna hca hstr, .res h'⟩
      · cases htr with
        | res hna hca htr_q =>
          obtain ⟨p', hstr, h'⟩ := h.follow_snd htr_q
          exact ⟨res a p', sTr_res a hna hca hstr, .res h'⟩
  exact hsw.le_weakBisimilarity _ _ (.res hpq)

private inductive ParWeakBisim (defs : Constant → Option (Process Name Constant)) :
    Process Name Constant → Process Name Constant → Prop where
  | par {p q r : Process Name Constant} :
      (p ≈[lts (defs := defs)] q) → ParWeakBisim defs (par p r) (par q r)

/-- Weak bisimilarity is preserved on the left of parallel composition:
`P ≈ Q → P | R ≈ Q | R` (Theorem 4.2.13 in [Sangiorgi2011]). -/
theorem weakBisimilarity_congr_par {p q r : Process Name Constant}
    (hpq : p ≈[lts (defs := defs)] q) :
    (par p r) ≈[lts (defs := defs)] (par q r) := by
  have hsw : IsSWBisimulation (lts (defs := defs)) (lts (defs := defs))
      (ParWeakBisim defs) := by
    intro s₁ s₂ hr α
    cases hr with
    | @par p q r h =>
      refine ⟨fun _ htr => ?_, fun _ htr => ?_⟩
      · cases htr with
        | parL htr_p =>
          obtain ⟨q', hstr, h'⟩ := h.follow_fst htr_p
          exact ⟨par q' r, sTr_parL r hstr, .par h'⟩
        | parR htr_r =>
          exact ⟨par q _, .single (.parR htr_r), .par h⟩
        | com hco htr_p htr_r =>
          obtain ⟨q', hstr, h'⟩ := h.follow_fst htr_p
          exact ⟨par q' _, (sTrPlus_of_sTr_com hco hstr (.single htr_r)).toSTr, .par h'⟩
      · cases htr with
        | parL htr_q =>
          obtain ⟨p', hstr, h'⟩ := h.follow_snd htr_q
          exact ⟨par p' r, sTr_parL r hstr, .par h'⟩
        | parR htr_r =>
          exact ⟨par p _, .single (.parR htr_r), .par h⟩
        | com hco htr_q htr_r =>
          obtain ⟨p', hstr, h'⟩ := h.follow_snd htr_q
          exact ⟨par p' _, (sTrPlus_of_sTr_com hco hstr (.single htr_r)).toSTr, .par h'⟩
  exact hsw.le_weakBisimilarity _ _ (.par hpq)

/-- Weak bisimilarity is preserved on the right of parallel composition:
`P ≈ Q → R | P ≈ R | Q`. -/
theorem weakBisimilarity_congr_par_right {p q r : Process Name Constant}
    (hpq : p ≈[lts (defs := defs)] q) :
    (par r p) ≈[lts (defs := defs)] (par r q) :=
  calc
    (par r p) ≈[lts (defs := defs)] (par p r) := bisimilarity_par_comm.weakBisimilarity
    _ ≈[lts (defs := defs)] (par q r) := weakBisimilarity_congr_par hpq
    _ ≈[lts (defs := defs)] (par r q) := bisimilarity_par_comm.weakBisimilarity

/-- Weak bisimilarity is preserved in both arguments of parallel composition:
`P₁ ≈ Q₁ → P₂ ≈ Q₂ → P₁ | P₂ ≈ Q₁ | Q₂`. -/
theorem weakBisimilarity_congr_par_both {p₁ q₁ p₂ q₂ : Process Name Constant}
    (h₁ : p₁ ≈[lts (defs := defs)] q₁) (h₂ : p₂ ≈[lts (defs := defs)] q₂) :
    (par p₁ p₂) ≈[lts (defs := defs)] (par q₁ q₂) :=
  (weakBisimilarity_congr_par h₁).trans (weakBisimilarity_congr_par_right h₂)

/-- Weak bisimilarity is NOT a congruence for nondeterministic choice (`+`) in CCS: for any name
`a`, `τ.a.𝟎 ≈ a.𝟎` holds, yet `(τ.a.𝟎 + ā.𝟎) ≉ (a.𝟎 + ā.𝟎)`. -/
theorem weakBisimilarity_not_congr_choice (a : Name) :
    (pre Act.τ (pre (Act.name a) nil) : Process Name Constant) ≈[lts (defs := defs)]
      (pre (Act.name a) nil) ∧
    ¬((choice (pre Act.τ (pre (Act.name a) nil)) (pre (Act.coname a) nil))
      ≈[lts (defs := defs)]
      (choice (pre (Act.name a) nil) (pre (Act.coname a) nil))) := by
  refine ⟨weakBisimilarity_tau_pre _, fun hc => ?_⟩
  let q : Process Name Constant := pre (Act.name a) nil
  let r : Process Name Constant := pre (Act.coname a) nil
  have hstable_q : (lts (defs := defs)).IsStable q := isStable_pre_of_ne_τ (by simp) nil
  have hstable_qr : (lts (defs := defs)).IsStable (choice q r) :=
    isStable_choice hstable_q (isStable_pre_of_ne_τ (by simp) nil)
  obtain ⟨s', hstr_τ, hqs'⟩ := hc.follow_fst (.choiceL .pre)
  obtain rfl := hstable_qr.sTr_τ_eq hstr_τ
  obtain ⟨q', hstr_co, _⟩ := hqs'.follow_snd (.choiceR .pre)
  obtain ⟨q₁, htr_q, _⟩ := hstable_q.sTr_of_ne_τ hstr_co (by simp)
  have heq := (pre_tr htr_q).1
  simp at heq

end WeakBehaviouralTheory

section ObservationalCongruence

/-! ## Milner's observational congruence and `τ`-laws -/

/-- Observational congruence is preserved by action prefix: `P ≈ᶜ Q → μ.P ≈ᶜ μ.Q`. -/
theorem rootedWeakBisimilarity_congr_pre {p q : Process Name Constant} {μ : Act Name}
    (hpq : p ≈ᶜ[lts (defs := defs)] q) :
    (pre μ p) ≈ᶜ[lts (defs := defs)] (pre μ q) :=
  rootedWeakBisimilarity_of_weakBisimilarity_pre μ hpq.weakBisimilarity

/-- Observational congruence is preserved on the left of choice: `P ≈ᶜ Q → P + R ≈ᶜ Q + R`. -/
theorem rootedWeakBisimilarity_congr_choice {p q r : Process Name Constant}
    (hpq : p ≈ᶜ[lts (defs := defs)] q) :
    (choice p r) ≈ᶜ[lts (defs := defs)] (choice q r) := by
  intro μ
  refine ⟨fun s' htr => ?_, fun s' htr => ?_⟩
  · cases htr with
    | choiceL htr_p =>
      obtain ⟨q', hplus, hw⟩ := hpq.follow_fst htr_p
      exact ⟨q', sTrPlus_choiceL r hplus, hw⟩
    | choiceR htr_r =>
      exact ⟨s', .single (Tr.choiceR htr_r), HomWeakBisimilarity.refl s'⟩
  · cases htr with
    | choiceL htr_q =>
      obtain ⟨p', hplus, hw⟩ := hpq.follow_snd htr_q
      exact ⟨p', sTrPlus_choiceL r hplus, hw⟩
    | choiceR htr_r =>
      exact ⟨s', .single (Tr.choiceR htr_r), HomWeakBisimilarity.refl s'⟩

/-- Observational congruence is preserved on the right of choice: `P ≈ᶜ Q → R + P ≈ᶜ R + Q`. -/
theorem rootedWeakBisimilarity_congr_choice_right {p q r : Process Name Constant}
    (hpq : p ≈ᶜ[lts (defs := defs)] q) :
    (choice r p) ≈ᶜ[lts (defs := defs)] (choice r q) :=
  calc
    (choice r p) ≈ᶜ[lts (defs := defs)] (choice p r) :=
      bisimilarity_choice_comm.rootedWeakBisimilarity
    _ ≈ᶜ[lts (defs := defs)] (choice q r) := rootedWeakBisimilarity_congr_choice hpq
    _ ≈ᶜ[lts (defs := defs)] (choice r q) := bisimilarity_choice_comm.rootedWeakBisimilarity

/-- Observational congruence is preserved in both arguments of choice:
`P₁ ≈ᶜ Q₁ → P₂ ≈ᶜ Q₂ → P₁ + P₂ ≈ᶜ Q₁ + Q₂`. -/
theorem rootedWeakBisimilarity_congr_choice_both {p₁ q₁ p₂ q₂ : Process Name Constant}
    (h₁ : p₁ ≈ᶜ[lts (defs := defs)] q₁) (h₂ : p₂ ≈ᶜ[lts (defs := defs)] q₂) :
    (choice p₁ p₂) ≈ᶜ[lts (defs := defs)] (choice q₁ q₂) :=
  (rootedWeakBisimilarity_congr_choice h₁).trans (rootedWeakBisimilarity_congr_choice_right h₂)

/-- Observational congruence is preserved on the left of parallel composition:
`P ≈ᶜ Q → P | R ≈ᶜ Q | R`. -/
theorem rootedWeakBisimilarity_congr_par {p q r : Process Name Constant}
    (hpq : p ≈ᶜ[lts (defs := defs)] q) :
    (par p r) ≈ᶜ[lts (defs := defs)] (par q r) := by
  intro α
  refine ⟨fun _ htr => ?_, fun _ htr => ?_⟩
  · cases htr with
    | parL htr_p =>
      obtain ⟨q', hplus, hw⟩ := hpq.follow_fst htr_p
      exact ⟨par q' r, sTrPlus_parL r hplus, weakBisimilarity_congr_par hw⟩
    | parR htr_r =>
      exact ⟨par q _, .single (.parR htr_r), weakBisimilarity_congr_par hpq.weakBisimilarity⟩
    | com hco htr_p htr_r =>
      obtain ⟨q', hplus, hw⟩ := hpq.follow_fst htr_p
      exact ⟨par q' _, sTrPlus_com hco hplus (.single htr_r), weakBisimilarity_congr_par hw⟩
  · cases htr with
    | parL htr_q =>
      obtain ⟨p', hplus, hw⟩ := hpq.follow_snd htr_q
      exact ⟨par p' r, sTrPlus_parL r hplus, weakBisimilarity_congr_par hw⟩
    | parR htr_r =>
      exact ⟨par p _, .single (.parR htr_r), weakBisimilarity_congr_par hpq.weakBisimilarity⟩
    | com hco htr_q htr_r =>
      obtain ⟨p', hplus, hw⟩ := hpq.follow_snd htr_q
      exact ⟨par p' _, sTrPlus_com hco hplus (.single htr_r), weakBisimilarity_congr_par hw⟩

/-- Observational congruence is preserved on the right of parallel composition:
`P ≈ᶜ Q → R | P ≈ᶜ R | Q`. -/
theorem rootedWeakBisimilarity_congr_par_right {p q r : Process Name Constant}
    (hpq : p ≈ᶜ[lts (defs := defs)] q) :
    (par r p) ≈ᶜ[lts (defs := defs)] (par r q) :=
  calc
    (par r p) ≈ᶜ[lts (defs := defs)] (par p r) := bisimilarity_par_comm.rootedWeakBisimilarity
    _ ≈ᶜ[lts (defs := defs)] (par q r) := rootedWeakBisimilarity_congr_par hpq
    _ ≈ᶜ[lts (defs := defs)] (par r q) := bisimilarity_par_comm.rootedWeakBisimilarity

/-- Observational congruence is preserved in both arguments of parallel composition:
`P₁ ≈ᶜ Q₁ → P₂ ≈ᶜ Q₂ → P₁ | P₂ ≈ᶜ Q₁ | Q₂`. -/
theorem rootedWeakBisimilarity_congr_par_both {p₁ q₁ p₂ q₂ : Process Name Constant}
    (h₁ : p₁ ≈ᶜ[lts (defs := defs)] q₁) (h₂ : p₂ ≈ᶜ[lts (defs := defs)] q₂) :
    (par p₁ p₂) ≈ᶜ[lts (defs := defs)] (par q₁ q₂) :=
  (rootedWeakBisimilarity_congr_par h₁).trans (rootedWeakBisimilarity_congr_par_right h₂)

/-- Observational congruence is preserved by restriction: `P ≈ᶜ Q → (ν a) P ≈ᶜ (ν a) Q`. -/
theorem rootedWeakBisimilarity_congr_res {p q : Process Name Constant} {a : Name}
    (hpq : p ≈ᶜ[lts (defs := defs)] q) :
    (res a p) ≈ᶜ[lts (defs := defs)] (res a q) := by
  intro μ
  refine ⟨fun _ htr => ?_, fun _ htr => ?_⟩
  · cases htr with
    | res hna hca htr_p =>
      obtain ⟨q', hplus, hw⟩ := hpq.follow_fst htr_p
      exact ⟨res a q', sTrPlus_res a hna hca hplus, weakBisimilarity_congr_res hw⟩
  · cases htr with
    | res hna hca htr_q =>
      obtain ⟨p', hplus, hw⟩ := hpq.follow_snd htr_q
      exact ⟨res a p', sTrPlus_res a hna hca hplus, weakBisimilarity_congr_res hw⟩

/-- Observational congruence is preserved by arbitrary CCS contexts
(Theorem 4.4.7 in [Sangiorgi2011]). -/
theorem rootedWeakBisimilarity_is_congruence
    (p q : Process Name Constant) (c : Context Name Constant)
    (h : p ≈ᶜ[lts (defs := defs)] q) :
    (c.fill p) ≈ᶜ[lts (defs := defs)] (c.fill q) := by
  induction c with
  | hole => exact h
  | pre _ _ ih => exact rootedWeakBisimilarity_congr_pre ih
  | parL _ _ ih => exact rootedWeakBisimilarity_congr_par ih
  | parR _ _ ih => exact rootedWeakBisimilarity_congr_par_right ih
  | choiceL _ _ ih => exact rootedWeakBisimilarity_congr_choice ih
  | choiceR _ _ ih => exact rootedWeakBisimilarity_congr_choice_right ih
  | res _ _ ih => exact rootedWeakBisimilarity_congr_res ih

instance : Congruence (· ≈ᶜ[lts (defs := defs)] ·) := ⟨⟩

/-- Milner's observational congruence `≈ᶜ` is a `LawfulCongruence` on CCS processes. -/
instance observationalCongruence : LawfulCongruence (· ≈ᶜ[lts (defs := defs)] ·) where
  elim := fun c _ _ h => rootedWeakBisimilarity_is_congruence _ _ c h

/-- Milner's first `τ`-law for observational congruence: `μ.τ.P ≈ᶜ μ.P`
(Lemma 4.4.12(1) in [Sangiorgi2011]). -/
theorem rootedWeakBisimilarity_tau_law₁ (μ : Act Name) (p : Process Name Constant) :
    (pre μ (pre Act.τ p)) ≈ᶜ[lts (defs := defs)] (pre μ p) :=
  rootedWeakBisimilarity_of_weakBisimilarity_pre μ (weakBisimilarity_tau_pre p)

/-- Milner's second `τ`-law for observational congruence: `P + τ.P ≈ᶜ τ.P`
(Lemma 4.4.12(2) in [Sangiorgi2011]). -/
theorem rootedWeakBisimilarity_tau_law₂ (p : Process Name Constant) :
    (choice p (pre Act.τ p)) ≈ᶜ[lts (defs := defs)] (pre Act.τ p) := by
  intro μ
  refine ⟨fun s' htr => ?_, fun s' htr => ?_⟩
  · cases htr with
    | choiceL htr_p =>
      exact ⟨s', .tr (.single .pre) htr_p .refl, HomWeakBisimilarity.refl s'⟩
    | choiceR htr_τ =>
      obtain ⟨rfl, rfl⟩ := pre_tr htr_τ
      exact ⟨_, .single .pre, HomWeakBisimilarity.refl _⟩
  · obtain ⟨rfl, rfl⟩ := pre_tr htr
    exact ⟨_, .single (Tr.choiceR .pre), HomWeakBisimilarity.refl _⟩

/-- Milner's third `τ`-law for observational congruence: `μ.(P + τ.Q) + μ.Q ≈ᶜ μ.(P + τ.Q)`
(Lemma 4.4.12(3) in [Sangiorgi2011]). -/
theorem rootedWeakBisimilarity_tau_law₃ (μ : Act Name) (p q : Process Name Constant) :
    (choice (pre μ (choice p (pre Act.τ q))) (pre μ q)) ≈ᶜ[lts (defs := defs)]
      (pre μ (choice p (pre Act.τ q))) := by
  intro μ'
  refine ⟨fun s' htr => ?_, fun s' htr => ?_⟩
  · cases htr with
    | choiceL htr_l =>
      obtain ⟨rfl, rfl⟩ := pre_tr htr_l
      exact ⟨_, .single .pre, HomWeakBisimilarity.refl _⟩
    | choiceR htr_r =>
      obtain ⟨rfl, rfl⟩ := pre_tr htr_r
      exact ⟨_, .tr .refl .pre (.single (Tr.choiceR .pre)), HomWeakBisimilarity.refl _⟩
  · obtain ⟨rfl, rfl⟩ := pre_tr htr
    exact ⟨_, .single (Tr.choiceL .pre), HomWeakBisimilarity.refl _⟩

/-- `τ.τ.𝟎` is observationally congruent to `τ.𝟎`, yet not strongly bisimilar to `τ.𝟎`,
showing `~ ⊊ ≈ᶜ` in CCS. -/
theorem not_bisimilarity_tau_tau_nil :
    ¬((pre Act.τ (pre Act.τ nil) : Process Name Constant) ~[lts (defs := defs)]
      (pre Act.τ nil)) := by
  intro h
  obtain ⟨q', htr, h'⟩ := h.follow_fst .pre
  obtain ⟨_, rfl⟩ := pre_tr htr
  exact not_bisimilarity_tau_nil h'

end ObservationalCongruence

section FullAbstraction

/-! ## Syntactic name support and Milner's full abstraction theorem -/

/-- List of channel names syntactically occurring in a CCS action. -/
def Act.nameList : Act Name → List Name
  | Act.name a => [a]
  | Act.coname a => [a]
  | Act.τ => []

/-- List of channel names syntactically occurring in a CCS process. -/
def Process.nameList : Process Name Constant → List Name
  | nil => []
  | pre μ p => μ.nameList ++ p.nameList
  | par p q => p.nameList ++ q.nameList
  | choice p q => p.nameList ++ q.nameList
  | res a p => a :: p.nameList
  | «const» _ => []

/-- Transitions do not introduce names absent from the source process and all constant
definitions. -/
theorem not_mem_nameList_of_tr {p p' : Process Name Constant} {μ : Act Name} {a : Name}
    (hdefs : ∀ k r, defs k = some r → a ∉ r.nameList)
    (hp : a ∉ p.nameList) (htr : (lts (defs := defs)).Tr p μ p') :
    a ∉ μ.nameList ∧ a ∉ p'.nameList := by
  induction htr with
  | pre =>
    simp only [Process.nameList, List.mem_append, not_or] at hp
    exact hp
  | parL _ ih =>
    simp only [Process.nameList, List.mem_append, not_or] at hp ⊢
    exact ⟨(ih hp.1).1, (ih hp.1).2, hp.2⟩
  | parR _ ih =>
    simp only [Process.nameList, List.mem_append, not_or] at hp ⊢
    exact ⟨(ih hp.2).1, hp.1, (ih hp.2).2⟩
  | com _ _ _ ihp ihq =>
    simp only [Process.nameList, List.mem_append, not_or] at hp
    simp only [Act.nameList, List.not_mem_nil, not_false_eq_true, Process.nameList,
      List.mem_append, not_or]
    exact ⟨trivial, (ihp hp.1).2, (ihq hp.2).2⟩
  | choiceL _ ih =>
    simp only [Process.nameList, List.mem_append, not_or] at hp
    exact ih hp.1
  | choiceR _ ih =>
    simp only [Process.nameList, List.mem_append, not_or] at hp
    exact ih hp.2
  | res _ _ _ ih =>
    simp only [Process.nameList, List.mem_cons, not_or] at hp ⊢
    exact ⟨(ih hp.2).1, hp.1, (ih hp.2).2⟩
  | «const» hdef _ ih =>
    exact ih (hdefs _ _ hdef)

/-- Saturated `τ`-chains preserve absence of a name from `Process.nameList`. -/
theorem not_mem_nameList_of_τSTr {p p' : Process Name Constant} {a : Name}
    (hdefs : ∀ k r, defs k = some r → a ∉ r.nameList)
    (hp : a ∉ p.nameList) (htr : (lts (defs := defs)).τSTr p p') :
    a ∉ p'.nameList := by
  induction htr with
  | refl => exact hp
  | tail _ hstep ih => exact (not_mem_nameList_of_tr hdefs ih hstep).2

/-- A process cannot perform a saturated transition on `Act.name a` when `a` is absent from the
process and all constant definitions. -/
theorem not_sTr_name_of_not_mem_nameList {p p' : Process Name Constant} {a : Name}
    (hdefs : ∀ k r, defs k = some r → a ∉ r.nameList)
    (hp : a ∉ p.nameList) : ¬(lts (defs := defs)).STr p (Act.name a) p' := by
  rintro (_ | ⟨hτ₁, htr, _⟩)
  have hnot := (not_mem_nameList_of_tr hdefs (not_mem_nameList_of_τSTr hdefs hp hτ₁) htr).1
  simp [Act.nameList] at hnot

/-- Core step of Milner's full abstraction proof: if `x ≈ y` and `x + α.𝟎 ≈ y + α.𝟎` for a
visible action `α ≠ τ` that `x` cannot weakly perform, then every single-step transition of `x`
is matched by `y` via `STrPlus` into `≈`. -/
private theorem follow_sTrPlus_of_choice_weakBisimilarity
    {x y : Process Name Constant} {α : Act Name}
    (hxy : x ≈[lts (defs := defs)] y)
    (hchoice : (choice x (pre α nil)) ≈[lts (defs := defs)] (choice y (pre α nil)))
    (hα_τ : α ≠ Act.τ)
    (hα_x : ∀ x'', ¬(lts (defs := defs)).STr x α x'')
    {μ : Act Name} {x' : Process Name Constant}
    (htr : (lts (defs := defs)).Tr x μ x') :
    ∃ y', (lts (defs := defs)).STrPlus y μ y' ∧ x' ≈[lts (defs := defs)] y' := by
  by_cases hμ : μ = Act.τ
  · subst hμ
    obtain ⟨y', hstr, hx'y'⟩ := hchoice.follow_fst (.choiceL htr)
    have hτ := ((lts (defs := defs)).sTr_τSTr_iff).mp hstr
    cases hτ using Relation.ReflTransGen.head_induction_on with
    | refl =>
      obtain ⟨x'', hx''_str, _⟩ := hx'y'.follow_snd (.choiceR .pre)
      exact absurd (STr.comp (.single htr) hx''_str .refl) (hα_x x'')
    | head hfirst hrest =>
      cases hfirst with
      | choiceL htr_y => exact ⟨y', .tr .refl htr_y hrest, hx'y'⟩
      | choiceR htr_α => exact absurd (pre_tr htr_α).1 hα_τ
  · obtain ⟨y', hstr, hx'y'⟩ := hxy.follow_fst htr
    exact ⟨y', (sTrPlus_iff_sTr_of_ne_τ hμ).mpr hstr, hx'y'⟩

/-- Milner's full abstraction for an unused visible action: if `p` cannot weakly perform some
visible action `α ≠ τ`, then `p ≈ᶜ q` iff `p + r ≈ q + r` for all `r`
(Theorem 4.4.11 in [Sangiorgi2011]). -/
theorem rootedWeakBisimilarity_iff_forall_choice_weakBisimilarity_of_unused
    {p q : Process Name Constant} {α : Act Name}
    (hα_τ : α ≠ Act.τ) (hα_p : ∀ p', ¬(lts (defs := defs)).STr p α p') :
    p ≈ᶜ[lts (defs := defs)] q ↔
      ∀ r : Process Name Constant,
        (choice p r) ≈[lts (defs := defs)] (choice q r) := by
  refine ⟨fun hpq r => (rootedWeakBisimilarity_congr_choice hpq).weakBisimilarity, fun h => ?_⟩
  have hpq : p ≈[lts (defs := defs)] q :=
    calc
      p ≈[lts (defs := defs)] (choice p nil) := bisimilarity_choice_nil.symm.weakBisimilarity
      _ ≈[lts (defs := defs)] (choice q nil) := h nil
      _ ≈[lts (defs := defs)] q := bisimilarity_choice_nil.weakBisimilarity
  have hα_q : ∀ q', ¬(lts (defs := defs)).STr q α q' := by
    intro q' hstr
    obtain ⟨p', hp'_str, _⟩ := hpq.follow_sTr_snd hstr
    exact hα_p p' hp'_str
  intro μ
  exact ⟨fun _ htr => follow_sTrPlus_of_choice_weakBisimilarity hpq (h (pre α nil)) hα_τ hα_p htr,
    fun _ htr => by
      obtain ⟨p', hplus, hqp'⟩ := follow_sTrPlus_of_choice_weakBisimilarity
        hpq.symm (h (pre α nil)).symm hα_τ hα_q htr
      exact ⟨p', hplus, hqp'.symm⟩⟩

/-- When `[HasFresh Name]` holds and constant definitions use a bounded finite list of names,
every process admits a fresh visible action that it cannot weakly perform. -/
theorem exists_unused_visible_act [HasFresh Name]
    (hdefs : ∃ S : List Name, ∀ k r, defs k = some r → r.nameList ⊆ S)
    (p : Process Name Constant) :
    ∃ α : Act Name, α ≠ Act.τ ∧ ∀ p', ¬(lts (defs := defs)).STr p α p' := by
  classical
  obtain ⟨S, hS⟩ := hdefs
  let U : Finset Name := (p.nameList ++ S).toFinset
  let a : Name := fresh U
  have ha : a ∉ U := fresh_notMem U
  have ha_p : a ∉ p.nameList := fun hm =>
    ha (List.mem_toFinset.mpr (List.mem_append_left S hm))
  have ha_defs : ∀ k r, defs k = some r → a ∉ r.nameList := fun k r hk hm =>
    ha (List.mem_toFinset.mpr (List.mem_append_right p.nameList (hS k r hk hm)))
  exact ⟨Act.name a, by simp, fun p' => not_sTr_name_of_not_mem_nameList ha_defs ha_p⟩

/-- Any CCS system with finitely many process constants uses only finitely many names across all
constant definitions. -/
theorem exists_nameList_bound_of_finite [Finite Constant]
    (defs : Constant → Option (Process Name Constant)) :
    ∃ S : List Name, ∀ k r, defs k = some r → r.nameList ⊆ S := by
  cases nonempty_fintype Constant
  refine ⟨Finset.univ.toList.flatMap fun k => (defs k).elim [] Process.nameList,
    fun k r hk a ha => ?_⟩
  rw [List.mem_flatMap]
  refine ⟨k, Finset.mem_toList.mpr (Finset.mem_univ k), ?_⟩
  simp [hk, ha]

/-- Milner's full abstraction theorem via `choice`: when `[HasFresh Name]` holds and constant
definitions use finitely many names, `p ≈ᶜ q` iff `p + r ≈ q + r` for all `r`
(Theorem 4.4.11 in [Sangiorgi2011]). -/
theorem rootedWeakBisimilarity_iff_forall_choice_weakBisimilarity [HasFresh Name]
    (hdefs : ∃ S : List Name, ∀ k r, defs k = some r → r.nameList ⊆ S)
    {p q : Process Name Constant} :
    p ≈ᶜ[lts (defs := defs)] q ↔
      ∀ r : Process Name Constant,
        (choice p r) ≈[lts (defs := defs)] (choice q r) := by
  obtain ⟨α, hα_τ, hα_p⟩ := exists_unused_visible_act hdefs p
  exact rootedWeakBisimilarity_iff_forall_choice_weakBisimilarity_of_unused hα_τ hα_p

/-- Milner's full abstraction theorem across all CCS contexts: when `[HasFresh Name]` holds and
constant definitions use finitely many names, `p ≈ᶜ q` iff `c.fill p ≈ c.fill q` for every CCS
context `c` (Theorem 4.4.11 in [Sangiorgi2011]). -/
theorem rootedWeakBisimilarity_iff_forall_context_weakBisimilarity [HasFresh Name]
    (hdefs : ∃ S : List Name, ∀ k r, defs k = some r → r.nameList ⊆ S)
    {p q : Process Name Constant} :
    p ≈ᶜ[lts (defs := defs)] q ↔
      ∀ c : Context Name Constant,
        (c.fill p) ≈[lts (defs := defs)] (c.fill q) := by
  refine ⟨fun hpq c => (rootedWeakBisimilarity_is_congruence p q c hpq).weakBisimilarity,
    fun hc => ?_⟩
  rw [rootedWeakBisimilarity_iff_forall_choice_weakBisimilarity hdefs]
  exact fun r => hc (Context.choiceL Context.hole r)

/-- Specialization of Milner's full abstraction theorem to constant-free CCS
(`defs = fun _ => none`). -/
theorem rootedWeakBisimilarity_iff_forall_context_weakBisimilarity_none [HasFresh Name]
    {p q : Process Name Constant} :
    p ≈ᶜ[lts (defs := fun _ => none)] q ↔
      ∀ c : Context Name Constant,
        (c.fill p) ≈[lts (defs := fun _ => none)] (c.fill q) :=
  rootedWeakBisimilarity_iff_forall_context_weakBisimilarity ⟨[], by simp⟩

/-- Specialization of Milner's full abstraction theorem to CCS with finitely many constants
(`[Finite Constant]`), covering finite systems of mutually recursive definitions. -/
theorem rootedWeakBisimilarity_iff_forall_context_weakBisimilarity_of_finite [HasFresh Name]
    [Finite Constant] {p q : Process Name Constant} :
    p ≈ᶜ[lts (defs := defs)] q ↔
      ∀ c : Context Name Constant,
        (c.fill p) ≈[lts (defs := defs)] (c.fill q) :=
  rootedWeakBisimilarity_iff_forall_context_weakBisimilarity
    (exists_nameList_bound_of_finite defs)

/-- Coarsest congruence property with respect to `choice`: any relation `R` preserved on the left
of `choice` and contained in weak bisimilarity is contained in observational congruence `≈ᶜ`. -/
theorem le_rootedWeakBisimilarity_of_choice_congr [HasFresh Name]
    (hdefs : ∃ S : List Name, ∀ k r, defs k = some r → r.nameList ⊆ S)
    {R : Process Name Constant → Process Name Constant → Prop}
    (hle : R ≤ (· ≈[lts (defs := defs)] ·))
    (hchoice : ∀ p q r, R p q → R (choice p r) (choice q r)) :
    R ≤ (· ≈ᶜ[lts (defs := defs)] ·) := by
  intro p q hpq
  rw [rootedWeakBisimilarity_iff_forall_choice_weakBisimilarity hdefs]
  exact fun r => hle _ _ (hchoice p q r hpq)

/-- Milner's observational congruence `≈ᶜ` is the coarsest (largest) `LawfulCongruence` on CCS
processes contained in weak bisimilarity `≈`. -/
theorem observationalCongruence_largest [HasFresh Name]
    (hdefs : ∃ S : List Name, ∀ k r, defs k = some r → r.nameList ⊆ S)
    (R : Process Name Constant → Process Name Constant → Prop)
    [Congruence R] [hR : LawfulCongruence R]
    (hle : R ≤ (· ≈[lts (defs := defs)] ·)) :
    R ≤ (· ≈ᶜ[lts (defs := defs)] ·) :=
  le_rootedWeakBisimilarity_of_choice_congr hdefs hle fun _ _ r hpq =>
    hR.covariant.elim (Context.choiceL Context.hole r) hpq

/-! ## Private-channel handshake and restriction elimination laws -/

/-- Synchronisation on a restricted channel `a` reduces deterministically to an internal step:
`(ν a)(a.P | ā.Q) ~ τ.(ν a)(P | Q)`. -/
theorem bisimilarity_res_com_pre (a : Name) (p q : Process Name Constant) :
    (res a (par (pre (Act.name a) p) (pre (Act.coname a) q))) ~[lts (defs := defs)]
      (pre Act.τ (res a (par p q))) := by
  apply HomBisimilarity.of_image_eq
  ext μ s
  simp only [LTS.image, Set.mem_ofPred_eq]
  constructor
  · intro htr
    cases htr with
    | res hna hca hpar =>
      cases hpar with
      | parL h => exact absurd (pre_tr h).1.symm hna
      | parR h => exact absurd (pre_tr h).1.symm hca
      | com _ hp hq =>
        obtain ⟨_, rfl⟩ := pre_tr hp
        obtain ⟨_, rfl⟩ := pre_tr hq
        exact .pre
  · intro htr
    obtain ⟨rfl, rfl⟩ := pre_tr htr
    exact .res (by simp) (by simp) (.com .nc .pre .pre)

/-- Restricting a channel name absent from a process and all constant definitions has no
observable effect: `(ν a) P ~ P`. -/
theorem bisimilarity_res_of_not_mem_nameList {p : Process Name Constant} {a : Name}
    (hdefs : ∀ k r, defs k = some r → a ∉ r.nameList)
    (hp : a ∉ p.nameList) :
    (res a p) ~[lts (defs := defs)] p := by
  let r : Process Name Constant → Process Name Constant → Prop :=
    fun x y => ∃ s, a ∉ s.nameList ∧ x = res a s ∧ y = s
  refine ⟨r, ⟨p, hp, rfl, rfl⟩, ?_⟩
  rintro _ _ ⟨s, hs, rfl, rfl⟩ μ
  refine ⟨fun _ htr => ?_, fun s' htr => ?_⟩
  · cases htr with
    | res _ _ htr_s =>
      exact ⟨_, htr_s, _, (not_mem_nameList_of_tr hdefs hs htr_s).2, rfl, rfl⟩
  · have ⟨hμ, hs'⟩ := not_mem_nameList_of_tr hdefs hs htr
    have hna : μ ≠ Act.name a := by
      rintro rfl
      simp [Act.nameList] at hμ
    have hca : μ ≠ Act.coname a := by
      rintro rfl
      simp [Act.nameList] at hμ
    exact ⟨res a s', .res hna hca htr, s', hs', rfl, rfl⟩

/-- Private-channel handshake elimination under weak bisimilarity: when `a` does not occur in `P`,
`Q`, or constant definitions, `(ν a)(a.P | ā.Q) ≈ P | Q`. -/
theorem weakBisimilarity_res_com_pre {p q : Process Name Constant} {a : Name}
    (hdefs : ∀ k r, defs k = some r → a ∉ r.nameList)
    (hp : a ∉ p.nameList) (hq : a ∉ q.nameList) :
    (res a (par (pre (Act.name a) p) (pre (Act.coname a) q))) ≈[lts (defs := defs)]
      (par p q) := by
  have hpq : a ∉ (par p q).nameList := by
    simp only [Process.nameList, List.mem_append, not_or]
    exact ⟨hp, hq⟩
  exact calc
    (res a (par (pre (Act.name a) p) (pre (Act.coname a) q)))
      ≈[lts (defs := defs)] (pre Act.τ (res a (par p q))) :=
        (bisimilarity_res_com_pre a p q).weakBisimilarity
    _ ≈[lts (defs := defs)] (res a (par p q)) := weakBisimilarity_tau_pre _
    _ ≈[lts (defs := defs)] (par p q) :=
        (bisimilarity_res_of_not_mem_nameList hdefs hpq).weakBisimilarity

/-- Guarded private-channel handshake elimination under Milner's observational congruence: when
`a` does not occur in `P`, `Q`, or constant definitions, `μ.(ν a)(a.P | ā.Q) ≈ᶜ μ.(P | Q)`. -/
theorem rootedWeakBisimilarity_pre_res_com_pre {p q : Process Name Constant}
    {a : Name} (μ : Act Name)
    (hdefs : ∀ k r, defs k = some r → a ∉ r.nameList)
    (hp : a ∉ p.nameList) (hq : a ∉ q.nameList) :
    (pre μ (res a (par (pre (Act.name a) p) (pre (Act.coname a) q)))) ≈ᶜ[lts (defs := defs)]
      (pre μ (par p q)) :=
  rootedWeakBisimilarity_of_weakBisimilarity_pre μ (weakBisimilarity_res_com_pre hdefs hp hq)

end FullAbstraction

end Cslib.CCS
