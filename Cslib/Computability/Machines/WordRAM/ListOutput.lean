/-
Copyright (c) 2026 Samuel Schlesinger, Erkan Tairi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erkan Tairi
-/

module

public import Cslib.Computability.Machines.WordRAM.Execution

/-!
# List-valued outputs of word RAMs

A word-RAM program returns one word with `halt`. A list is returned through memory: `halt` returns
an address `v`, and the output is the length-prefixed array `[mem (v + 1), …, mem (v + mem v)]` of
the final memory (`outputList`). This mirrors the input convention of `Data.init`, which stores the
input length at address `0#w` and the input words at `1#w, …, (input.length)#w`: the initial memory
holds the input as a length-prefixed array at address `0#w` (`outputList_init`).

`ExecutesList S w p s l n` states that running `p` from `s` halts after exactly `n` instructions,
the final `halt` included, returning an address `v` at which the final memory holds `l`. The array
must not wrap around the address space: `v.toNat + l.length < 2 ^ w`, so the header and the entries
occupy the distinct addresses `v, v + 1, …, v + l.length`.

The convention is adapted from the `ListOutput` module of
[cslib-frontier](https://github.com/cslib-community/cslib-frontier), which states it for words
represented by natural numbers.
-/

@[expose] public section

namespace Cslib.WordRAM

universe u

variable {σ : Signature.{u}} {w r : ℕ}

/-! ## The output convention -/

/-- The length-prefixed array at address `v`: the entries `mem (v + 1), …, mem (v + mem v)`, with
addresses computed in `BitVec w`. -/
def outputList (mem : BitVec w → BitVec w) (v : BitVec w) : List (BitVec w) :=
  (List.range (mem v).toNat).map fun i => mem (v + BitVec.ofNat w (i + 1))

/-- The array at `v` has `(mem v).toNat` entries. -/
@[simp]
theorem length_outputList (mem : BitVec w → BitVec w) (v : BitVec w) :
    (outputList mem v).length = (mem v).toNat := by
  simp [outputList]

/-- Entry `i` of the array at `v` is the memory cell at address `v + (i + 1)`. -/
@[simp]
theorem getElem_outputList (mem : BitVec w → BitVec w) (v : BitVec w) (i : ℕ)
    (hi : i < (outputList mem v).length) :
    (outputList mem v)[i] = mem (v + BitVec.ofNat w (i + 1)) := by
  simp [outputList]

/-- The array at `v` is `l` exactly when `v` holds the length of `l` and the following cells hold
its entries. -/
theorem outputList_eq_iff {mem : BitVec w → BitVec w} {v : BitVec w} {l : List (BitVec w)} :
    outputList mem v = l ↔
      (mem v).toNat = l.length ∧
        ∀ (i : ℕ) (hi : i < l.length), mem (v + BitVec.ofNat w (i + 1)) = l[i] := by
  constructor
  · rintro rfl
    exact ⟨(length_outputList mem v).symm, fun i hi => (getElem_outputList mem v i hi).symm⟩
  · rintro ⟨hlen, hl⟩
    refine List.ext_getElem (by rw [length_outputList, hlen]) fun i _ hi => ?_
    rw [getElem_outputList]
    exact hl i hi

/-- The initial memory holds the input as a length-prefixed array at address `0#w`. -/
@[simp]
theorem outputList_init (input : List (BitVec w)) (hlen : input.length < 2 ^ w) :
    outputList (Data.init input hlen : Data w r).mem 0#w = input := by
  refine outputList_eq_iff.2 ⟨?_, fun i hi => ?_⟩
  · rw [Data.init_mem_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen]
  · rw [BitVec.zero_add, Data.init_mem_ofNat_succ_of_lt hlen hi]

/-! ## List-valued executions -/

/-- `ExecutesList S w p s l n`: running `p` under `S` at word width `w` from `s` halts after exactly
`n` instructions, the final `halt` included, returning an address `v` at which the final memory
holds `l` as a length-prefixed array (`outputList`). The array must not wrap around the address
space: its last address `v + l.length` (the header address when `l` is empty) is below `2 ^ w`. -/
def ExecutesList (S : Semantics σ) (w : ℕ) (p : Program σ r) (s : State w r)
    (l : List (BitVec w)) (n : ℕ) : Prop :=
  ∃ d v, Terminates S w p s (.halt d v) n ∧ outputList d.mem v = l ∧ v.toNat + l.length < 2 ^ w

namespace ExecutesList

variable {S S₁ S₂ : Semantics σ} {p : Program σ r} {s : State w r} {l l' : List (BitVec w)}
  {n n' : ℕ}

/-- A halting run whose returned address holds an array that does not wrap around is a
list-valued run. -/
theorem of_terminates {d : Data w r} {v : BitVec w} (h : Terminates S w p s (.halt d v) n)
    (hfit : v.toNat + (outputList d.mem v).length < 2 ^ w) :
    ExecutesList S w p s (outputList d.mem v) n :=
  ⟨d, v, h, rfl, hfit⟩

/-- A list-valued run is in particular a halting run, returning the address of the list. -/
theorem terminates (h : ExecutesList S w p s l n) : ∃ d v, Terminates S w p s (.halt d v) n :=
  let ⟨d, v, ht, _⟩ := h
  ⟨d, v, ht⟩

/-- Determinism: the output list and the instruction count of a list-valued run are unique. -/
theorem unique (h : ExecutesList S w p s l n) (h' : ExecutesList S w p s l' n') :
    l = l' ∧ n = n' := by
  obtain ⟨d, v, ht, rfl, -⟩ := h
  obtain ⟨d', v', ht', rfl, -⟩ := h'
  obtain ⟨hout, rfl⟩ := ht.unique ht'
  obtain ⟨rfl, rfl⟩ := Terminal.halt.inj hout
  exact ⟨rfl, rfl⟩

/-- List-valued runs are preserved under semantic refinement. In particular, they transfer from
`Semantics.exact` to `Semantics.totalNat` (`Semantics.exact_refines_totalNat`). -/
theorem of_refines (h : ExecutesList S₁ w p s l n) (href : S₁.Refines S₂) :
    ExecutesList S₂ w p s l n :=
  let ⟨d, v, ht, hl, hfit⟩ := h
  ⟨d, v, ht.of_refines href, hl, hfit⟩

end ExecutesList

attribute [scoped grind =] length_outputList getElem_outputList outputList_init

end Cslib.WordRAM
