/-
Copyright (c) 2026 Luis Henrique Costa Neto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luis Henrique Costa Neto
-/
import Cslib.Languages.PetriNet.Semantics
import Cslib.Languages.PetriNet.Multiset

/-!
# Tests for `WeightedNet`, `Enabled`, `firingResult`, and LTS semantics.

Two concrete nets are used: `loopNet` (single-place self-loop) and `transferNet`
(two-place token transfer).
-/

namespace CslibTests

open Cslib.PetriNet
open Cslib.PetriNet.WeightedNet

/-! ### loopNet: single place `Unit`, single transition `Unit` -/

def loopNet : WeightedNet Unit Unit where
  pre  _ _ := 1
  post _ _ := 1

-- Enabled in a marking with one token.
example : loopNet.Enabled (fun _ => 1) () := by decide

-- Firing the loop transition preserves the token count.
example : loopNet.firingResult (fun _ => 1) () = fun _ => 1 := by
  funext p; cases p; simp [loopNet]

-- Token balance at the single place.
example (p : Unit) :
    loopNet.firingResult (fun _ => 1) () p + loopNet.pre p () =
    (fun _ => 1 : Marking Unit) p + loopNet.post p () := by
  cases p; simp [loopNet]

-- Enabledness is monotone: one token → two tokens still enables the transition.
example : loopNet.Enabled (fun _ => 2) () :=
  Enabled.mono (by decide : loopNet.Enabled (fun _ => 1) ())
    (fun _ => Nat.le_succ 1)

-- The LTS transition holds between two equal markings.
example : loopNet.markingLTS.Tr (fun _ => 1) () (fun _ => 1) :=
  ⟨by decide, fun p => by cases p; simp [loopNet]⟩

-- The LTS of loopNet is deterministic.
example : loopNet.markingLTS.Deterministic := inferInstance

/-! ### transferNet: two places `Bool`, single transition `Unit` -/

/-- A net with source place `false` and destination place `true`.
The single transition consumes one token from `false` and produces one in `true`. -/
def transferNet : WeightedNet Bool Unit where
  pre  | false, _ => 1 | true, _ => 0
  post | false, _ => 0 | true, _ => 1

def initMark : Marking Bool
  | false => 1
  | true  => 0

def targetMark : Marking Bool
  | false => 0
  | true  => 1

-- The transfer is enabled in the initial marking.
example : transferNet.Enabled initMark () := by decide

-- The transfer is NOT enabled in the zero marking.
example : ¬ transferNet.Enabled (fun _ => 0) () := by decide

-- Firing moves the token from source to destination.
example : transferNet.firingResult initMark () = targetMark := by decide

-- Token balance at the source place.
example :
    transferNet.firingResult initMark () false + transferNet.pre false () =
    initMark false + transferNet.post false () := by decide

-- The target marking is reachable from the initial marking.
example : transferNet.markingLTS.CanReach initMark targetMark := by
  have hfire : transferNet.firingResult initMark () = targetMark := by decide
  exact ⟨[()], .stepL ⟨by decide, fun p => (congrFun hfire p).symm⟩ .refl⟩

-- The LTS of transferNet is deterministic.
example : transferNet.markingLTS.Deterministic := inferInstance

-- As a multiset, the initial marking holds one token in the source place.
example : (Marking.equivMultiset initMark).count false = 1 := by simp [initMark]

-- The order on markings matches multiset inclusion.
example : Marking.equivMultiset targetMark ≤ Marking.equivMultiset (fun _ => 1) :=
  Marking.equivMultiset_le_iff.mpr fun p => by cases p <;> decide

end CslibTests
