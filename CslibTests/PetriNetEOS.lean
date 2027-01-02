/-
Copyright (c) 2026 Luis Henrique Costa Neto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luis Henrique Costa Neto
-/
import Cslib.Computability.PetriNet.ObjectNet.EOS.Ref.Semantics

/-!
# Tests for EOS under reference semantics

`syncEOS` has one object place and one object net with a single place; the system net
transition `t̂` and the object net transition `t` both consume and produce one token, and
`(t̂, t)` is in the interaction relation.
-/

namespace CslibTests

open Cslib PetriNet EOS.Ref

def syncEOS : EOS.Ref 1 where
  Pob := Unit
  Pbt := Empty
  Tsys := Unit
  sys := ⟨fun _ _ => 1, fun _ _ => 1⟩
  Pobj _ := Unit
  Tobj _ := Unit
  obj _ := ⟨fun _ _ => 1, fun _ _ => 1⟩
  rho := {((), ⟨0, ()⟩)}

/-- The synchronised action `(t̂, 0, t)`. -/
def syncAction : syncEOS.Action := ⟨some (), 0, some ()⟩

theorem syncAction_valid : syncAction.Valid := Set.mem_singleton _

/-- One reference to object net `0` in the object place, one token in the object net. -/
def syncMarking : syncEOS.Marking :=
  ⟨⟨fun _ _ => 1, Empty.elim⟩, fun _ _ => 1⟩

theorem syncAction_enabled : syncAction.Enabled syncMarking := by
  refine ⟨fun _ => ?_, fun p => ?_⟩
  · simp [WeightedNet.withTau, syncAction, syncEOS, syncMarking]
  · rcases p with _ | ⟨⟨⟩⟩
    exact le_rfl

/-- The synchronised action is a step of the EOS. -/
theorem syncStep : syncEOS.toLTS.Tr syncMarking ⟨syncAction, syncAction_valid⟩
    (syncAction.fire syncMarking) :=
  ⟨syncAction_enabled, rfl⟩

-- The object transition interacts, so it cannot fire on its own.
example : ¬ (⟨none, 0, some ()⟩ : syncEOS.Action).Valid :=
  fun h => h () (Set.mem_singleton _)

-- The empty action is not valid.
example : ¬ (⟨none, 0, none⟩ : syncEOS.Action).Valid := id

-- Without the interaction pair, the synchronised action is not valid.
example : ¬ (⟨some (), 0, some ()⟩ : ({ syncEOS with rho := ∅ } : EOS.Ref 1).Action).Valid :=
  Set.notMem_empty _

-- Without the interaction pair, the object transition can fire on its own.
example : (⟨none, 0, some ()⟩ : ({ syncEOS with rho := ∅ } : EOS.Ref 1).Action).Valid :=
  fun _ => Set.notMem_empty _

end CslibTests
