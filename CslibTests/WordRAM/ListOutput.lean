/-
Copyright (c) 2026 Erkan Tairi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erkan Tairi
-/

import Cslib.Computability.Machines.WordRAM.ListOutput

/-!
# Word-RAM list-output tests

Exercises the list-output convention (`outputList`, `ExecutesList`): returning the input, a
straight-line program that writes a two-entry array, uniqueness of the output and the instruction
count, transfer from `Semantics.exact` to `Semantics.totalNat`, and the condition that the array
does not wrap around the address space.
-/

namespace CslibTests.WordRAM.ListOutput

open Cslib.WordRAM

/-! ## Returning the input -/

/-- Halting at once on a register that holds `0#w` returns the input, which the initial memory
holds as a length-prefixed array at address `0#w`. -/
example {w : ℕ} {input : List (BitVec w)} (hlen : input.length < 2 ^ w) :
    ExecutesList .exact w [.halt (0 : Fin 1)] (.init input hlen) input 1 :=
  ⟨Data.init input hlen, 0#w, .of_step (step_halt (s := State.init input hlen) rfl),
    outputList_init input hlen, by simpa using hlen⟩

/-! ## A program that writes a list -/

/-- Writes the length-prefixed array `[5, 7]` at addresses `10, 11, 12` and returns address `10`. -/
private def writePair : Program standardSignature 2 :=
  [.const 0 10, .const 1 2, .store 0 1,
   .const 0 11, .const 1 5, .store 0 1,
   .const 0 12, .const 1 7, .store 0 1,
   .const 0 10, .halt 0]

/-- `writePair` returns `[5, 7]` in `11` instructions at word width `8`, the final `halt`
included. -/
private theorem writePair_executesList :
    ExecutesList .exact 8 writePair default [5#8, 7#8] 11 :=
  ⟨_, _,
    .head rfl <| .head rfl <| .head rfl <| .head rfl <| .head rfl <| .head rfl <|
      .head rfl <| .head rfl <| .head rfl <| .head rfl <| .of_step rfl,
    by decide, by decide⟩

/-- The output list and the instruction count of `writePair` are unique. -/
example {l : List (BitVec 8)} {n : ℕ} (h : ExecutesList .exact 8 writePair default l n) :
    l = [5#8, 7#8] ∧ n = 11 :=
  h.unique writePair_executesList

/-- List-valued runs under `Semantics.exact` transfer to `Semantics.totalNat`. -/
example : ExecutesList .totalNat 8 writePair default [5#8, 7#8] 11 :=
  writePair_executesList.of_refines Semantics.exact_refines_totalNat

/-! ## The array must not wrap around -/

/-- At word width `2`, stores the length `1` at address `3` and returns address `3`. The single
entry would be at address `3 + 1 = 4`, which wraps around to `0`. -/
private def wrapAround : Program standardSignature 2 :=
  [.const 0 3, .const 1 1, .store 0 1, .halt 0]

/-- `wrapAround` halts after `4` instructions, returning address `3`, whose cell holds `1`. -/
private theorem wrapAround_terminates :
    ∃ d : Data 2 2, Terminates .exact 2 wrapAround default (.halt d 3#2) 4 ∧
      (d.mem 3#2).toNat = 1 :=
  ⟨_, .head rfl <| .head rfl <| .head rfl <| .of_step rfl, by decide⟩

/-- `wrapAround` halts, but it returns no list: its array would wrap around. -/
example {l : List (BitVec 2)} {n : ℕ} : ¬ExecutesList .exact 2 wrapAround default l n := by
  rintro ⟨d, v, ht, rfl, hfit⟩
  obtain ⟨d', ht', hmem⟩ := wrapAround_terminates
  obtain ⟨hout, rfl⟩ := ht.unique ht'
  obtain ⟨rfl, rfl⟩ := Terminal.halt.inj hout
  rw [length_outputList, hmem] at hfit
  exact absurd hfit (by decide)

end CslibTests.WordRAM.ListOutput
