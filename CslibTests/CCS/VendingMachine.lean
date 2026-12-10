/-
Copyright (c) 2026 Fabrizio Montesi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Montesi
-/

module

public import Cslib.Algorithms.CCS.VendingMachine

namespace CslibTests

open Cslib CCS Process Algorithms.CCS.VendingMachine

/-- The deterministic vending machine can perform a coin action. -/
example : ltsD.Tr vm Coin `(CCS| (Tea. const .vm) + (Coffee. const .vm)) :=
  Tr.const rfl Tr.pre

open LTS Logic Modal in
/-- The deterministic and nondeterministic vending machines are not bisimilar, proven by invoking
invariance under bisimulation of HML satisfiability. -/
example : ¬(vm ~[ltsD, ltsND] vm) := fun h =>
  vm_modelND_not_choiceAfterCoin
    ((bisimilarity_satisfies_iff h choiceAfterCoin).mp vm_modelD_choiceAfterCoin)

end CslibTests
