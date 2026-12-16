/-
Copyright (c) 2026 Fabrizio Montesi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Montesi
-/

module

public import Cslib.Foundations.Data.Set.Nonempty
public import Cslib.Foundations.Semantics.FLTS.LTSToFLTS
public import Cslib.Foundations.Semantics.LTS.Iso
public import Cslib.Foundations.Semantics.LTS.Total

/-!
# Determinisation of LTSs

`LTS.determinize` applies the subset construction over nonempty sets of states: it is
deterministic, but not total.
-/

@[expose] public section

namespace Cslib.LTS

variable {State State₁ State₂ Label : Type*}
  {lts : LTS State Label} {lts₁ : LTS State₁ Label} {lts₂ : LTS State₂ Label}

/-- The determinisation of an LTS using the subset construction. Its states are the nonempty sets of
states of `lts`, and a set `S` moves along `μ` to its image `lts.setImage S μ`, whenever this image
is nonempty. -/
def determinize (lts : LTS State Label) : LTS {S : Set State // S.Nonempty} Label where
  Tr S μ S' := lts.setImage S μ = S'

@[simp, grind =]
theorem determinize_tr {S S' : {S : Set State // S.Nonempty}} {μ : Label} :
    lts.determinize.Tr S μ S' ↔ lts.setImage S μ = S' := .rfl

/-- A nonempty set of states has a `μ`-derivative in the determinisation of an LTS exactly when its
`μ`-image is nonempty. -/
theorem determinize_hasOutLabel_iff_nonempty {S : {S : Set State // S.Nonempty}} {μ : Label} :
    lts.determinize.HasOutLabel S μ ↔ (lts.setImage S μ).Nonempty :=
  ⟨fun ⟨S', h⟩ => h ▸ S'.property, fun h => ⟨⟨_, h⟩, rfl⟩⟩

/-- Determinisations are deterministic. -/
instance determinize.instDeterministic : lts.determinize.Deterministic where
  deterministic _ _ _ _ h₁ h₂ := Subtype.ext (h₁.symm.trans h₂)

/-- Totalising the determinisation of an LTS gives the subset construction, by identifying the
sink with the empty set. -/
noncomputable def determinizeTotalizeIso (lts : LTS State Label) :
    lts.determinize.totalize ≃lts lts.toSubsetLTS where
  toFun s := s.elim ∅ Subtype.val
  invFun S := open Classical in if h : S.Nonempty then some ⟨S, h⟩ else none
  left_inv s := by rcases s with _ | ⟨S, h⟩ <;> simp [*]
  right_inv S := by by_cases h : S.Nonempty <;> simp_all [Set.not_nonempty_iff_eq_empty]
  map_tr_iff' {s μ s'} := by
    rcases s with _ | S <;> rcases s' with _ | S' <;>
      grind [determinize_hasOutLabel_iff_nonempty, Set.not_nonempty_iff_eq_empty]

@[simp, grind =]
theorem determinizeTotalizeIso_none : lts.determinizeTotalizeIso none = ∅ := rfl

@[simp, grind =]
theorem determinizeTotalizeIso_some (S : {S : Set State // S.Nonempty}) :
    lts.determinizeTotalizeIso (some S) = S := rfl

/-- Through `determinizeTotalizeIso`, the transition function chosen for the totalised
determinisation is the functional subset construction. -/
theorem determinizeTotalizeIso_chooseFLTS_tr (s : Option {S : Set State // S.Nonempty})
    (μ : Label) :
    lts.determinizeTotalizeIso (lts.determinize.totalize.chooseFLTS.tr s μ) =
      lts.toSubsetFLTS.tr (lts.determinizeTotalizeIso s) μ :=
  (lts.determinizeTotalizeIso.map_tr_iff.mpr (Total.chooseFLTS _ s μ)).symm

/-- The multistep transitions of a determinisation correspond to multistep images. -/
@[grind =]
theorem determinize_mTr {S S' : {S : Set State // S.Nonempty}} {μs : List Label} :
    lts.determinize.MTr S μs S' ↔ lts.setImageMultistep S μs = S' := by
  grind [=_ totalize.nonsink_mtr_iff, =_ lts.determinizeTotalizeIso.map_mTr_iff]

/-- The traces of a state in a determinisation are the traces of its members. -/
@[simp, grind =]
theorem determinize_traces (S : {S : Set State // S.Nonempty}) :
    lts.determinize.traces S = ⋃ s ∈ S.val, lts.traces s := by
  ext μs
  simp only [mem_traces_iff, determinize_mTr, Set.mem_iUnion₂]
  constructor
  · rintro ⟨⟨_, ⟨s', hs'⟩⟩, hS'⟩
    grind
  · rintro ⟨s, hs, s', hmtr⟩
    exact ⟨⟨_, s', mem_setImageMultistep.mpr ⟨s, hs, hmtr⟩⟩, rfl⟩

/-- Determinisation preserves the traces of each state, seen as a singleton. -/
theorem determinize_traces_singleton (s : State) : lts.determinize.traces {s} = lts.traces s := by
  simp [determinize_traces]

/-- Two nonempty sets of states are bisimilar in the determinisations exactly when their members
have the same traces altogether. -/
theorem determinize_bisimilarity_iff {S₁ : {S : Set State₁ // S.Nonempty}}
    {S₂ : {S : Set State₂ // S.Nonempty}} :
    S₁ ~[lts₁.determinize,lts₂.determinize] S₂ ↔
      ⋃ s₁ ∈ S₁.val, lts₁.traces s₁ = ⋃ s₂ ∈ S₂.val, lts₂.traces s₂ := by
  rw [← determinize_traces, ← determinize_traces]
  exact ⟨Bisimilarity.le_traceEq S₁ S₂, Bisimilarity.deterministic_traceEq_bisim⟩

/-- In a deterministic LTS, every state is bisimilar to its singleton in the determinisation. -/
theorem Deterministic.bisimilarity_determinize_singleton [lts.Deterministic] (s : State) :
    s ~[lts,lts.determinize] {s} :=
  Bisimilarity.deterministic_traceEq_bisim (determinize_traces_singleton s).symm

/-- Under determinisation, membership is a simulation. -/
theorem isSimulation_mem_determinize :
    IsSimulation lts lts.determinize (fun s S => s ∈ S.val) := by
  intro s S hs μ s' htr
  have hs' := tr_setImage hs htr
  exact ⟨⟨_, s', hs'⟩, rfl, hs'⟩

/-- Every state is simulated by any nonempty set of states that contains it. -/
theorem similarity_determinize_of_mem {s : State} {S : {S : Set State // S.Nonempty}}
    (h : s ∈ S.val) : s ≤[lts,lts.determinize] S :=
  ⟨_, h, isSimulation_mem_determinize⟩

/-- Every state is simulated by its singleton in the determinisation. -/
theorem similarity_determinize_singleton (s : State) : s ≤[lts,lts.determinize] {s} :=
  similarity_determinize_of_mem rfl

/-- Determinisation transports simulations: if `r` is a simulation, then so is its lifting to
nonempty sets of states, which relates `S₁` and `S₂` when every member of `S₁` is related to some
member of `S₂`. -/
theorem IsSimulation.determinize {r : State₁ → State₂ → Prop} (h : IsSimulation lts₁ lts₂ r) :
    IsSimulation lts₁.determinize lts₂.determinize
      fun S₁ S₂ => ∀ s₁ ∈ S₁.val, ∃ s₂ ∈ S₂.val, r s₁ s₂ := by
  rintro S₁ S₂ hS μ S₁' hS₁'
  have himg : ∀ s₁' ∈ S₁'.val, ∃ s₂' ∈ lts₂.setImage S₂ μ, r s₁' s₂' := by
    grind [IsSimulation]
  obtain ⟨s₁', hs₁'⟩ := S₁'.property
  obtain ⟨s₂', hs₂', -⟩ := himg s₁' hs₁'
  exact ⟨⟨_, s₂', hs₂'⟩, rfl, himg⟩

/-- Determinisation transports bisimulations: if `r` is a bisimulation, then so is its lifting to
nonempty sets of states, which relates `S₁` and `S₂` when every member of `S₁` is related to some
member of `S₂` and vice versa. -/
theorem IsBisimulation.determinize {r : State₁ → State₂ → Prop}
    (h : IsBisimulation lts₁ lts₂ r) :
    IsBisimulation lts₁.determinize lts₂.determinize fun S₁ S₂ =>
      (∀ s₁ ∈ S₁.val, ∃ s₂ ∈ S₂.val, r s₁ s₂) ∧ ∀ s₂ ∈ S₂.val, ∃ s₁ ∈ S₁.val, r s₁ s₂ := by
  have h₁ := h.isSimulation.determinize
  have h₂ := h.flip_isSimulation.determinize
  refine IsBisimulation.isSimulation_iff.mpr ⟨?_, ?_⟩
  · intro S₁ S₂ hS μ S₁' hS₁'
    obtain ⟨S₂', hS₂', hS'⟩ := h₁ hS.1 μ S₁' hS₁'
    exact ⟨S₂', hS₂', hS',
      h₂.match_deterministic hS.2 (Deterministic.deterministic S₁ μ) hS₂' hS₁'⟩
  · intro S₂ S₁ hS μ S₂' hS₂'
    obtain ⟨S₁', hS₁', hS'⟩ := h₂ hS.2 μ S₂' hS₂'
    exact ⟨S₁', hS₁',
      h₁.match_deterministic hS.1 (Deterministic.deterministic S₂ μ) hS₁' hS₂', hS'⟩

end Cslib.LTS
