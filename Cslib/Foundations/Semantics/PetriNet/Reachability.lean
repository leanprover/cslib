/-
Copyright (c) 2026 Franck Cassez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Franck Cassez
-/

module

public import Cslib.Foundations.Semantics.PetriNet.MarkingLTS

/-!
# Petri net reachability

Provides finite firing sequences and reachability for weighted P/T nets,
together with their correspondence to multistep transitions and reachability
in the marking LTS.
-/

@[expose] public section

namespace Cslib.PetriNet

variable {P T : Type*}

/-- `net.FiresSequence src ts tgt` means that firing the transitions in `ts`
from first to last takes marking `src` to marking `tgt`. -/
inductive WeightedNet.FiresSequence (net : WeightedNet P T) :
    Marking P → List T → Marking P → Prop where
  /-- The empty sequence leaves a marking unchanged. -/
  | nil (m) : net.FiresSequence m [] m
  /-- A nonempty sequence fires its head transition to the next
  marking `i`, then fires its tail from `i` to `tgt`. -/
  | cons {ts : List T} {src i tgt : Marking P} {t : T}
      (head : net.Fires src t i)
      (tail : net.FiresSequence i ts tgt) :
      net.FiresSequence src (t :: ts) tgt

/-- A marking `tgt` is reachable from `src` if a finite firing sequence
takes `src` to `tgt`. -/
def WeightedNet.Reachable (net : WeightedNet P T) (src tgt : Marking P) : Prop :=
  ∃ ts : List T, net.FiresSequence src ts tgt

/-- A multistep transition of the marking LTS is exactly a weighted P/T net firing
sequence with the same source, transition list, and target. -/
theorem WeightedNet.toMarkingLTS_mTr_iff (net : WeightedNet P T)
    {src tgt : Marking P} {ts : List T} :
    net.toMarkingLTS.MTr src ts tgt ↔ net.FiresSequence src ts tgt := by
  constructor
  · intro h
    induction h with
    | refl => exact WeightedNet.FiresSequence.nil _
    | stepL head _ ih => exact WeightedNet.FiresSequence.cons head ih
  · intro h
    induction h with
    | nil => exact Cslib.LTS.MTr.refl
    | cons head _ ih => exact Cslib.LTS.MTr.stepL head ih

/-- Reachability in the marking LTS is exactly weighted P/T net reachability. -/
theorem WeightedNet.toMarkingLTS_canReach_iff
    (net : WeightedNet P T) {src tgt : Marking P} :
    net.toMarkingLTS.CanReach src tgt ↔ net.Reachable src tgt := by
  constructor
  · rintro ⟨ts, hts⟩
    exact ⟨ts, net.toMarkingLTS_mTr_iff.mp hts⟩
  · rintro ⟨ts, hts⟩
    exact ⟨ts, net.toMarkingLTS_mTr_iff.mpr hts⟩

end Cslib.PetriNet
