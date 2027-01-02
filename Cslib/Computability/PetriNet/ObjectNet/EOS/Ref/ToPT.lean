/-
Copyright (c) 2026 Luis Henrique Costa Neto, Edward Hermann Haeusler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luis Henrique Costa Neto, Edward Hermann Haeusler
-/

module

public import Cslib.Computability.PetriNet.ObjectNet.EOS.Ref.Semantics
public import Cslib.Computability.PetriNet.MarkingLTS
public import Cslib.Foundations.Semantics.LTS.Bisimulation

/-!
# Equivalence of EOS under reference semantics and P/T nets

This file constructs, for every EOS `E` under reference semantics, an equivalent P/T net
`E.equivNet`, and shows that relating an EOS marking to its translation in that net is a
bisimulation between the labelled transition systems they generate, with the same labels on
both sides.

## Main definitions

- `EOS.Ref.equivNet E`: the equivalent P/T net.
- `EOS.Ref.toPTMarking E`: the translation of EOS markings into markings of that net.

## Main statements

- `EOS.Ref.equivNet_enabled_iff`: an action is enabled in the EOS iff it is enabled, as a
  transition, in the equivalent net.
- `EOS.Ref.equivNet_firingResult`: firing commutes with the translation of markings.
- `EOS.Ref.isBisimulation_stateRel`: the main theorem.
- `EOS.Ref.toPTMarking_injective`: the translation of markings is injective.

## References

* [R. Valk, *Object Petri Nets: Using the Nets-within-Nets Paradigm*][Valk2004]
-/

@[expose] public section

namespace Cslib.PetriNet.EOS.Ref

variable {k : ℕ} (E : EOS.Ref k)

/-- The places of the equivalent P/T net: one copy of each object place per object net,
the black token places, and the places of all object nets. -/
def Places : Type _ :=
  (E.Pob × Fin k) ⊕ E.Pbt ⊕ Σ i, E.Pobj i

/-- The weights of the equivalent net, built from the weights `ws` of the system net and
`wo i` of object net `i` (both extended with `τ`). -/
def equivWeight (ws : E.Pob ⊕ E.Pbt → Option E.Tsys → ℕ)
    (wo : (i : Fin k) → E.Pobj i → Option (E.Tobj i) → ℕ) :
    E.Places → E.ValidAction → ℕ
  | .inl (p, i), a => if i = a.val.netIdx then ws (.inl p) a.val.tSys else 0
  | .inr (.inl p), a => ws (.inr p) a.val.tSys
  | .inr (.inr ⟨i, p⟩), a =>
    if h : i = a.val.netIdx then wo a.val.netIdx (h ▸ p) a.val.tObj else 0

/-- The equivalent P/T net, whose transitions are the valid actions. -/
def equivNet : WeightedNet E.Places E.ValidAction where
  pre := E.equivWeight E.sys.withTau.pre fun i => (E.obj i).withTau.pre
  post := E.equivWeight E.sys.withTau.post fun i => (E.obj i).withTau.post

/-- The marking of the equivalent P/T net corresponding to an EOS marking. -/
def toPTMarking (m : E.Marking) : PetriNet.Marking E.Places
  | .inl (p, i) => m.sys.ob p i
  | .inr (.inl p) => m.sys.bt p
  | .inr (.inr ⟨i, p⟩) => m.obj i p

/-- An EOS marking and a marking of the equivalent P/T net are related iff the latter is
the translation of the former. -/
def StateRel (m : E.Marking) (m' : PetriNet.Marking E.Places) : Prop :=
  m' = E.toPTMarking m

/-- Firing an action in the equivalent net corresponds to firing it in the EOS. -/
theorem equivNet_firingResult (m : E.Marking) (a : E.ValidAction) :
    E.equivNet.firingResult (E.toPTMarking m) a = E.toPTMarking (a.val.fire m) := by
  obtain ⟨⟨tSys, j, tObj⟩, ha⟩ := a
  funext p
  rcases p with ⟨p, i⟩ | p | ⟨i, p⟩
  · by_cases h : i = j
    · subst h
      simp [WeightedNet.firingResult, toPTMarking, equivNet, equivWeight, Action.fire,
          SysMarking.proj]
    · simp [WeightedNet.firingResult, toPTMarking, equivNet, equivWeight, Action.fire, h]
  · simp [WeightedNet.firingResult, toPTMarking, equivNet, equivWeight, Action.fire,
      SysMarking.proj]
  · by_cases h : i = j
    · subst h
      simp [WeightedNet.firingResult, toPTMarking, equivNet, equivWeight, Action.fire]
    · simp [WeightedNet.firingResult, toPTMarking, equivNet, equivWeight, Action.fire, h]

/-- An action is enabled in the EOS iff it is enabled, as a transition, in the equivalent
P/T net. -/
theorem equivNet_enabled_iff (m : E.Marking) (a : E.ValidAction) :
    E.equivNet.Enabled (E.toPTMarking m) a ↔ a.val.Enabled m := by
  obtain ⟨⟨tSys, j, tObj⟩, ha⟩ := a
  constructor
  · intro h
    refine ⟨fun p => ?_, fun p => ?_⟩
    · simpa [toPTMarking, equivNet, equivWeight] using h (.inr (.inr ⟨j, p⟩))
    · rcases p with p | p
      · simpa [toPTMarking, equivNet, equivWeight, SysMarking.proj] using h (.inl (p, j))
      · simpa [toPTMarking, equivNet, equivWeight, SysMarking.proj] using h (.inr (.inl p))
  · rintro ⟨hobj, hsys⟩ p
    rcases p with ⟨p, i⟩ | p | ⟨i, p⟩
    · by_cases h : i = j
      · subst h
        simpa [toPTMarking, equivNet, equivWeight, SysMarking.proj] using hsys (.inl p)
      · simp [toPTMarking, equivNet, equivWeight, h]
    · simpa [toPTMarking, equivNet, equivWeight, SysMarking.proj] using hsys (.inr p)
    · by_cases h : i = j
      · subst h
        simpa [toPTMarking, equivNet, equivWeight] using hobj p
      · simp [toPTMarking, equivNet, equivWeight, h]

/-- **Main theorem.** `E.StateRel` is a bisimulation between the LTS of the EOS and the LTS
of its equivalent P/T net. -/
theorem isBisimulation_stateRel :
    LTS.IsBisimulation E.toLTS E.equivNet.toMarkingLTS E.StateRel := by
  intro m m' hrel a
  subst hrel
  constructor
  · rintro n ⟨hen, rfl⟩
    refine ⟨E.toPTMarking (a.val.fire m), ⟨?_, fun p => ?_⟩, rfl⟩
    · exact (E.equivNet_enabled_iff m a).mpr hen
    · rw [E.equivNet_firingResult m a]
  · rintro n' hfires
    refine ⟨a.val.fire m, ⟨(E.equivNet_enabled_iff m a).mp hfires.1, rfl⟩, ?_⟩
    rw [StateRel, hfires.eq_firingResult, E.equivNet_firingResult m a]

/-- The translation of markings is injective. -/
theorem toPTMarking_injective : Function.Injective E.toPTMarking := by
  rintro ⟨⟨ob₁, bt₁⟩, obj₁⟩ ⟨⟨ob₂, bt₂⟩, obj₂⟩ h
  have hob : ob₁ = ob₂ := funext fun p => funext fun i => congrFun h (.inl (p, i))
  have hbt : bt₁ = bt₂ := funext fun p => congrFun h (.inr (.inl p))
  have hobj : obj₁ = obj₂ := funext fun i => funext fun p => congrFun h (.inr (.inr ⟨i, p⟩))
  subst hob hbt hobj
  rfl

end Cslib.PetriNet.EOS.Ref
