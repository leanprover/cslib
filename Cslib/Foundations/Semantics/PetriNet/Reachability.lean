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
abbrev WeightedNet.FiresSequence (net : WeightedNet P T) :
    Marking P → List T → Marking P → Prop :=
  net.toMarkingLTS.MTr

/-- A marking `tgt` is reachable from `src` if a finite firing sequence
takes `src` to `tgt`. -/
abbrev WeightedNet.Reachable (net : WeightedNet P T) :
    Marking P → Marking P → Prop :=
  net.toMarkingLTS.CanReach

end Cslib.PetriNet
