/-
Copyright (c) 2026 Luis Henrique Costa Neto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luis Henrique Costa Neto
-/
import Cslib.Computability.PetriNet.ObjectNet.EOS.Ref.ToPT
import CslibTests.PetriNetEOS

/-! # Tests for the equivalence between EOS and P/T nets -/

namespace CslibTests

open Cslib PetriNet EOS.Ref

-- The bisimulation yields the matching step of the equivalent P/T net.
example : ∃ n, syncEOS.equivNet.toMarkingLTS.Tr (syncEOS.toPTMarking syncMarking)
    ⟨syncAction, syncAction_valid⟩ n :=
  let ⟨n, h, _⟩ := (syncEOS.isBisimulation_stateRel rfl _).1 _ syncStep
  ⟨n, h⟩

end CslibTests
