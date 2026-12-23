/-
Copyright (c) 2026 Franck Cassez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Franck Cassez
-/

module

public import Cslib.Foundations.Semantics.LTS.Basic
public import Cslib.Foundations.Semantics.PetriNet.Basic

/-!
# Marking transition systems

Provides the labelled transition system of a weighted P/T net. Its states
are markings, its labels are net transitions, and its steps are valid firings.
-/

@[expose] public section

namespace Cslib.PetriNet

variable {P T : Type*}

/-- The semantics of `net` is a labelled transition system over all
markings. Transitions of the weighted P/T net are the labels of the transition
system. -/
def WeightedNet.toMarkingLTS (net : WeightedNet P T) :
    Cslib.LTS (Marking P) T where
  Tr := net.Fires

/-- A transition of the semantics is exactly a firing of the weighted P/T net. -/
@[simp]
theorem WeightedNet.toMarkingLTS_tr_iff (net : WeightedNet P T)
    (src : Marking P) (t : T) (tgt : Marking P) :
    net.toMarkingLTS.Tr src t tgt ↔ net.Fires src t tgt :=
  Iff.rfl

/-- A transition is enabled at a marking exactly when the marking LTS has an
outgoing edge carrying that transition as its label. -/
theorem WeightedNet.toMarkingLTS_enabled_iff_exists_tr
    (net : WeightedNet P T) (m : Marking P) (t : T) :
    net.Enabled m t ↔ ∃ m', net.toMarkingLTS.Tr m t m' := by
  constructor
  · intro henabled
    exact ⟨net.firingResult m t, (net.enabled_iff_fires_firingResult m t).mp henabled⟩
  · rintro ⟨_, hfires⟩
    exact hfires.1

/-- The marking LTS has at most one successor for each marking and transition. -/
instance (net : WeightedNet P T) : net.toMarkingLTS.Deterministic where
  deterministic _ _ _ _ h₁ h₂ := net.fires_is_deterministic h₁ h₂

/-- A marking is dead in the weighted P/T net exactly when it is terminal in the
marking LTS. -/
theorem WeightedNet.isDead_iff_toMarkingLTS_isTerminal
    (net : WeightedNet P T) (m : Marking P) :
    net.IsDead m ↔ net.toMarkingLTS.IsTerminal m := by
  constructor
  · intro hterminal t m' hfires
    exact hterminal t hfires.1
  · intro hterminal t henabled
    exact hterminal t (net.firingResult m t)
      ((net.enabled_iff_fires_firingResult m t).mp henabled)

end Cslib.PetriNet
