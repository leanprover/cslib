/-
Copyright (c) 2026 Erik Demaine, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Samuel Schlesinger
-/

module

public import Cslib.Computability.Machines.WordRAM.Operations
public import Mathlib.Data.Fin.VecNotation

/-!
# Word-RAM programs, states, and input conventions

Defines the syntax and state representation of the bounded-word random-access machine (word RAM),
adapted from the Lean formalization accompanying [MIT–ULB CompGeom Group][Tromino2025].
Operational semantics, execution relations, computable interpreters, and metatheory live in
`Cslib.Computability.Machines.WordRAM.Execution`.

## Main definitions

* `Cslib.WordRAM.Cond`: branch conditions comparing two registers (`eq`, `lt`) and `Cond.Holds`.
* `Cslib.WordRAM.Instr`, `Cslib.WordRAM.Program`: width-independent flat instructions and programs
  parameterized by a `Signature` and finite register count `r`.
* `Cslib.WordRAM.Data`, `Cslib.WordRAM.State`: `w`-bit register file `Fin r → BitVec w`, memory
  `BitVec w → BitVec w`, and program counter `pc : ℕ`, with updates (`setReg`, `setMem`) and
  zero-extension widening (`setWidth`).
* `Cslib.WordRAM.Data.zero`, `Cslib.WordRAM.State.zero`: zeroed machine data and state.
* `Cslib.WordRAM.Data.init`, `Cslib.WordRAM.State.init`: initial state for an input word list
  `input : List (BitVec w)` with `input.length < 2 ^ w`, placing `input.length` at address `0#w`
  and entries at `1#w, …, (input.length)#w` with all remaining memory `0#w`.

## Design choices

* **Width-independent syntax, width-indexed states.** `Program σ r` does not index over the word
  width `w`, so a single fixed program runs at every word width. Machine states `Data w r` and
  `State w r` store `BitVec w` registers, memory cells, and memory addresses directly, enforcing
  word-width bounds syntactically without an extrinsic `Data.Bounded` or `InputFits` invariant;
  states are compared across widths `w ≤ w'` by zero-extension (`Data.setWidth`, `State.setWidth`).
* **Relation to `Cslib.URM`.** `Cslib.URM` uses unbounded natural-number registers (with inputs in
  registers) and halts on falling off the end of the program. `Cslib.WordRAM` instead uses a fixed
  finite register count `r`, indirectly addressed `w`-bit memory for arbitrary-length inputs,
  configurable ALU operations, and explicit `halt`.

## References

* [MIT–ULB CompGeom Group, *Undecidability of tiling with a tromino*][Tromino2025]
-/

@[expose] public section

namespace Cslib.WordRAM

universe u

variable {σ : Signature.{u}} {w r : ℕ}

/-! ## Branch conditions, instructions, and programs -/

/-- Branch conditions comparing two registers. -/
inductive Cond (r : ℕ) where
  /-- Registers `i` and `j` hold equal words. -/
  | eq (i j : Fin r)
  /-- Register `i` holds a strictly smaller unsigned word than register `j`. -/
  | lt (i j : Fin r)
  deriving DecidableEq, Repr

/-- Flat word-RAM instructions over operation signature `σ` and `r` registers. Jump and branch
targets are zero-based instruction indices. -/
inductive Instr (σ : Signature.{u}) (r : ℕ) where
  /-- `const dst val` writes `BitVec.ofNat w val` into register `dst`, faulting if `2 ^ w ≤ val`. -/
  | const (dst : Fin r) (val : ℕ)
  /-- `copy dst src` copies register `src` into register `dst`. -/
  | copy (dst src : Fin r)
  /-- `alu op dst args` applies operation `op` to registers `args` and writes the result to `dst`,
  faulting if `op` returns `none`. -/
  | alu (op : σ.Op) (dst : Fin r) (args : Fin (σ.arity op) → Fin r)
  /-- `load dst addr` loads the memory cell addressed by register `addr` into register `dst`. -/
  | load (dst addr : Fin r)
  /-- `store addr src` stores register `src` into the memory cell addressed by register `addr`. -/
  | store (addr src : Fin r)
  /-- Unconditionally jump to instruction index `target`. -/
  | jump (target : ℕ)
  /-- Jump to instruction index `target` if `cond` holds, and advance `pc` by `1` otherwise. -/
  | branch (cond : Cond r) (target : ℕ)
  /-- Halt with the contents of register `reg` as scalar output (preserving final data). -/
  | halt (reg : Fin r)

/-- Decidable equality on `Instr σ r` whenever `σ.Op` has decidable equality. -/
instance [DecidableEq σ.Op] : DecidableEq (Instr σ r) := fun a b => by
  cases a <;> cases b
  case const.const d₁ v₁ d₂ v₂ => exact decidable_of_iff (d₁ = d₂ ∧ v₁ = v₂) (by simp)
  case copy.copy d₁ s₁ d₂ s₂ => exact decidable_of_iff (d₁ = d₂ ∧ s₁ = s₂) (by simp)
  case alu.alu f₁ d₁ a₁ f₂ d₂ a₂ =>
    exact if hf : f₁ = f₂ then by
      subst hf
      exact decidable_of_iff (d₁ = d₂ ∧ ∀ i, a₁ i = a₂ i) (by simp [funext_iff])
    else isFalse (by simp [hf])
  case load.load d₁ a₁ d₂ a₂ => exact decidable_of_iff (d₁ = d₂ ∧ a₁ = a₂) (by simp)
  case store.store a₁ s₁ a₂ s₂ => exact decidable_of_iff (a₁ = a₂ ∧ s₁ = s₂) (by simp)
  case jump.jump t₁ t₂ => exact decidable_of_iff (t₁ = t₂) (by simp)
  case branch.branch c₁ t₁ c₂ t₂ => exact decidable_of_iff (c₁ = c₂ ∧ t₁ = t₂) (by simp)
  case halt.halt i₁ i₂ => exact decidable_of_iff (i₁ = i₂) (by simp)
  all_goals exact isFalse nofun

/-- Apply binary operation `f` of `standardSignature` to registers `i` and `j`, writing to `dst`. -/
abbrev Instr.bin (f : BinOp) (dst i j : Fin r) : Instr standardSignature r :=
  .alu (.bin f) dst ![i, j]

/-- Write the word width `w` into register `dst` under `standardSignature`. -/
abbrev Instr.width (dst : Fin r) : Instr standardSignature r :=
  .alu .width dst ![]

/-- A flat word-RAM program over operation signature `σ` and `r` registers is a list of instructions
indexed by the program counter. -/
abbrev Program (σ : Signature.{u}) (r : ℕ) := List (Instr σ r)

/-! ## Data and states -/

/-- Register file and indirectly addressed memory of a `w`-bit machine with `r` registers. -/
@[ext]
structure Data (w r : ℕ) where
  /-- Contents of the `r` registers (`w`-bit words). -/
  regs : Fin r → BitVec w
  /-- Contents of memory, indexed by `w`-bit addresses. -/
  mem : BitVec w → BitVec w

/-- All-zero machine data (all registers and memory cells `0#w`). -/
def Data.zero : Data w r where
  regs _ := 0#w
  mem _ := 0#w

/-- All registers are `0#w` in `Data.zero`. -/
@[simp]
theorem Data.zero_regs (i : Fin r) : (Data.zero : Data w r).regs i = 0#w := rfl

/-- All memory cells are `0#w` in `Data.zero`. -/
@[simp]
theorem Data.zero_mem (a : BitVec w) : (Data.zero : Data w r).mem a = 0#w := rfl

/-- Update register `i` to `val`. -/
def Data.setReg (x : Data w r) (i : Fin r) (val : BitVec w) : Data w r :=
  ⟨Function.update x.regs i val, x.mem⟩

/-- Update memory address `addr` to `val`. -/
def Data.setMem (x : Data w r) (addr val : BitVec w) : Data w r :=
  ⟨x.regs, Function.update x.mem addr val⟩

/-- Reading register `i` after `setReg i val` returns `val`. -/
@[simp]
theorem Data.setReg_regs_self (x : Data w r) (i : Fin r) (val : BitVec w) :
    (x.setReg i val).regs i = val := by
  simp [setReg]

/-- Reading register `j ≠ i` after `setReg i val` returns `x.regs j`. -/
@[simp]
theorem Data.setReg_regs_of_ne {x : Data w r} {i j : Fin r} {val : BitVec w} (h : j ≠ i) :
    (x.setReg i val).regs j = x.regs j := by
  simp [setReg, h]

/-- Setting a register leaves memory unchanged. -/
@[simp]
theorem Data.setReg_mem (x : Data w r) (i : Fin r) (val : BitVec w) :
    (x.setReg i val).mem = x.mem := rfl

/-- Reading address `addr` after `setMem addr val` returns `val`. -/
@[simp]
theorem Data.setMem_mem_self (x : Data w r) (addr val : BitVec w) :
    (x.setMem addr val).mem addr = val := by
  simp [setMem]

/-- Reading address `b ≠ addr` after `setMem addr val` returns `x.mem b`. -/
@[simp]
theorem Data.setMem_mem_of_ne {x : Data w r} {addr b val : BitVec w} (h : b ≠ addr) :
    (x.setMem addr val).mem b = x.mem b := by
  simp [setMem, h]

/-- Writing to memory leaves registers unchanged. -/
@[simp]
theorem Data.setMem_regs (x : Data w r) (addr val : BitVec w) :
    (x.setMem addr val).regs = x.regs := rfl

/-- Setting a register to its current value leaves `Data` unchanged. -/
@[simp]
theorem Data.setReg_eq_self (x : Data w r) (i : Fin r) : x.setReg i (x.regs i) = x :=
  Data.ext (Function.update_eq_self i x.regs) rfl

/-- Setting the same register twice keeps the second value. -/
@[simp]
theorem Data.setReg_setReg (x : Data w r) (i : Fin r) (u val : BitVec w) :
    (x.setReg i u).setReg i val = x.setReg i val :=
  Data.ext (Function.update_idem ..) rfl

/-- Writing a memory cell to its current value leaves `Data` unchanged. -/
@[simp]
theorem Data.setMem_eq_self (x : Data w r) (addr : BitVec w) : x.setMem addr (x.mem addr) = x :=
  Data.ext rfl (Function.update_eq_self addr x.mem)

/-- Writing the same memory cell twice keeps the second value. -/
@[simp]
theorem Data.setMem_setMem (x : Data w r) (addr u val : BitVec w) :
    (x.setMem addr u).setMem addr val = x.setMem addr val :=
  Data.ext rfl (Function.update_idem ..)

/-- Register updates and memory writes commute. -/
theorem Data.setReg_setMem (x : Data w r) (i : Fin r) (u addr val : BitVec w) :
    (x.setReg i u).setMem addr val = (x.setMem addr val).setReg i u := rfl

/-- Widen `Data w r` to `Data w' r` by zero-extending every register and every memory cell below
`2 ^ w`, and setting addresses `≥ 2 ^ w` to `0#w'`. -/
def Data.setWidth (w' : ℕ) (x : Data w r) : Data w' r where
  regs i := (x.regs i).setWidth w'
  mem a := if a.toNat < 2 ^ w then (x.mem (a.setWidth w)).setWidth w' else 0#w'

/-- Widening `Data` zero-extends every register. -/
@[simp]
theorem Data.setWidth_regs (w' : ℕ) (x : Data w r) (i : Fin r) :
    (x.setWidth w').regs i = (x.regs i).setWidth w' := rfl

/-- At `w ≤ w'`, reading a widened address `a.setWidth w'` from `x.setWidth w'` returns
`(x.mem a).setWidth w'`. -/
theorem Data.setWidth_mem_setWidth {w' : ℕ} (x : Data w r) (a : BitVec w) (hw : w ≤ w') :
    (x.setWidth w').mem (a.setWidth w') = (x.mem a).setWidth w' := by
  have hlt : (a.setWidth w').toNat < 2 ^ w := by
    rw [toNat_setWidth_of_le _ hw]
    exact a.isLt
  have hback : (a.setWidth w').setWidth w = a := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, toNat_setWidth_of_le _ hw, Nat.mod_eq_of_lt a.isLt]
  simp only [setWidth, hlt, ↓reduceIte, hback]

/-- Addresses at or above `2 ^ w` hold `0#w'` in `x.setWidth w'`. -/
theorem Data.setWidth_mem_of_le {w' : ℕ} (x : Data w r) {a : BitVec w'} (ha : 2 ^ w ≤ a.toNat) :
    (x.setWidth w').mem a = 0#w' := by
  simp only [setWidth, Nat.not_lt.2 ha, ↓reduceIte]

/-- Widening `Data` to its own width is the identity. -/
@[simp]
theorem Data.setWidth_self (x : Data w r) : x.setWidth w = x := by
  ext i : 2
  · simp [setWidth]
  · simp [setWidth, i.isLt]

/-- `Data.setWidth` commutes with `Data.setReg`. -/
theorem Data.setWidth_setReg (w' : ℕ) (x : Data w r) (i : Fin r) (val : BitVec w) :
    (x.setReg i val).setWidth w' = (x.setWidth w').setReg i (val.setWidth w') := by
  ext j : 2
  · rcases eq_or_ne j i with rfl | hj
    · simp [setWidth]
    · simp [setWidth, hj]
  · rfl

/-- At `w ≤ w'`, `Data.setWidth` commutes with `Data.setMem`. -/
theorem Data.setWidth_setMem {w' : ℕ} (x : Data w r) (addr val : BitVec w) (hw : w ≤ w') :
    (x.setMem addr val).setWidth w' =
      (x.setWidth w').setMem (addr.setWidth w') (val.setWidth w') := by
  ext a : 2
  · rfl
  · by_cases hlt : a.toNat < 2 ^ w
    · have ha : (a.setWidth w).setWidth w' = a := by
        apply BitVec.eq_of_toNat_eq
        rw [toNat_setWidth_of_le _ hw, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt]
      by_cases heq : a = addr.setWidth w'
      · subst heq
        rw [setWidth_mem_setWidth _ _ hw, setMem_mem_self, setMem_mem_self]
      · have hne : a.setWidth w ≠ addr := fun h => heq (by rw [← ha, h])
        simp only [setWidth, hlt, ↓reduceIte, setMem_mem_of_ne hne, setMem_mem_of_ne heq]
    · have hne : a ≠ addr.setWidth w' := by
        intro h
        subst h
        exact hlt (by rw [toNat_setWidth_of_le _ hw]; exact addr.isLt)
      simp only [setWidth, hlt, ↓reduceIte, setMem_mem_of_ne hne]

/-- A `w`-bit machine state: the program counter and the register/memory data. -/
@[ext]
structure State (w r : ℕ) where
  /-- Zero-based index of the next instruction to execute. -/
  pc : ℕ
  /-- Current `w`-bit register and memory contents. -/
  data : Data w r

/-- Zeroed machine state (`pc = 0` and `Data.zero`). -/
@[simps]
def State.zero : State w r := ⟨0, .zero⟩

/-- Widen a `w`-bit machine state to `w'` bits, preserving `pc` and widening `data`. -/
@[simps]
def State.setWidth (w' : ℕ) (s : State w r) : State w' r := ⟨s.pc, s.data.setWidth w'⟩

/-- Widening a `State` to its own width is the identity. -/
@[simp]
theorem State.setWidth_self (s : State w r) : s.setWidth w = s := by
  ext <;> simp

/-- Whether a branch condition holds of the register file. -/
def Cond.Holds : Cond r → Data w r → Prop
  | .eq i j, x => x.regs i = x.regs j
  | .lt i j, x => x.regs i < x.regs j

/-- Decidability of `Cond.Holds`. -/
instance (c : Cond r) (x : Data w r) : Decidable (c.Holds x) :=
  match c with
  | .eq i j => inferInstanceAs (Decidable (x.regs i = x.regs j))
  | .lt i j => inferInstanceAs (Decidable (x.regs i < x.regs j))

/-- `Cond.eq i j` holds iff registers `i` and `j` hold equal words. -/
@[simp]
theorem Cond.holds_eq {i j : Fin r} {x : Data w r} : (Cond.eq i j).Holds x ↔ x.regs i = x.regs j :=
  Iff.rfl

/-- `Cond.lt i j` holds iff register `i` is strictly less than register `j`. -/
@[simp]
theorem Cond.holds_lt {i j : Fin r} {x : Data w r} : (Cond.lt i j).Holds x ↔ x.regs i < x.regs j :=
  Iff.rfl

/-- Zero-extension to `w' ≥ w` preserves and reflects branch conditions. -/
theorem Cond.holds_setWidth_iff {w' : ℕ} {c : Cond r} {x : Data w r} (hw : w ≤ w') :
    c.Holds (x.setWidth w') ↔ c.Holds x := by
  cases c with
  | eq i j => exact (setWidth_injective_of_le hw).eq_iff
  | lt i j => exact setWidth_lt_setWidth_iff hw

/-! ## Input convention -/

/-- Initial machine data for an input word list `input : List (BitVec w)` whose length fits in `w`
bits (`input.length < 2 ^ w`): all registers `0#w`, `BitVec.ofNat w input.length` at memory
address `0#w`, the input words at addresses `1#w, …, (input.length)#w`, and `0#w` elsewhere.
Placing the input and zero-initializing memory beyond `input.length` are uncharged calling
conventions. -/
def Data.init (input : List (BitVec w)) (_hlen : input.length < 2 ^ w) : Data w r where
  regs _ := 0#w
  mem a := if a = 0#w then BitVec.ofNat w input.length else input[a.toNat - 1]?.getD 0#w

/-- Initial machine state for an input word list: program counter `0` and `Data.init input hlen`. -/
@[simps]
def State.init (input : List (BitVec w)) (hlen : input.length < 2 ^ w) : State w r :=
  ⟨0, .init input hlen⟩

/-- Default `Data w r` (`Data.zero`). -/
instance : Inhabited (Data w r) := ⟨.zero⟩

/-- Default `State w r` (`State.zero`). -/
instance : Inhabited (State w r) := ⟨.zero⟩

/-- `Data.init` on the empty input equals `Data.zero`. -/
@[simp]
theorem Data.init_nil (hlen : ([] : List (BitVec w)).length < 2 ^ w) :
    (Data.init ([] : List (BitVec w)) hlen : Data w r) = .zero := by
  ext a : 2
  · rfl
  · simp [init, zero]

/-- All registers start at `0#w` in `Data.init`. -/
@[simp]
theorem Data.init_regs (input : List (BitVec w)) (hlen : input.length < 2 ^ w) (i : Fin r) :
    (Data.init input hlen).regs i = 0#w := rfl

/-- Memory address `0#w` holds `BitVec.ofNat w input.length` in `Data.init`. -/
@[simp]
theorem Data.init_mem_zero (input : List (BitVec w)) (hlen : input.length < 2 ^ w) :
    (Data.init input hlen : Data w r).mem 0#w = BitVec.ofNat w input.length := rfl

/-- Any nonzero address `a` holds `input[a.toNat - 1]?.getD 0#w` in `Data.init`. -/
theorem Data.init_mem_of_ne_zero (input : List (BitVec w)) (hlen : input.length < 2 ^ w)
    {a : BitVec w} (ha : a ≠ 0#w) :
    (Data.init input hlen : Data w r).mem a = input[a.toNat - 1]?.getD 0#w := by
  simp only [init, ha, ↓reduceIte]

/-- For `a + 1 < 2 ^ w`, memory address `BitVec.ofNat w (a + 1)` holds `input[a]?.getD 0#w` in
`Data.init`. -/
theorem Data.init_mem_ofNat_succ (input : List (BitVec w)) (hlen : input.length < 2 ^ w)
    {a : ℕ} (ha : a + 1 < 2 ^ w) :
    (Data.init input hlen : Data w r).mem (BitVec.ofNat w (a + 1)) = input[a]?.getD 0#w := by
  have hne : BitVec.ofNat w (a + 1) ≠ 0#w := by
    intro h
    have hval := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.zero_mod] at hval
    omega
  rw [init_mem_of_ne_zero input hlen hne, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.add_sub_cancel]

/-- For `a < input.length`, memory address `BitVec.ofNat w (a + 1)` holds `input[a]` in
`Data.init`. -/
theorem Data.init_mem_ofNat_succ_of_lt {input : List (BitVec w)} (hlen : input.length < 2 ^ w)
    {a : ℕ} (ha : a < input.length) :
    (Data.init input hlen : Data w r).mem (BitVec.ofNat w (a + 1)) = input[a] := by
  rw [init_mem_ofNat_succ input hlen (by omega), List.getElem?_eq_getElem ha, Option.getD_some]

/-- For `input.length ≤ a` with `a + 1 < 2 ^ w`, memory address `BitVec.ofNat w (a + 1)` is `0#w`
in `Data.init`. -/
theorem Data.init_mem_ofNat_succ_of_le {input : List (BitVec w)} (hlen : input.length < 2 ^ w)
    {a : ℕ} (hle : input.length ≤ a) (ha : a + 1 < 2 ^ w) :
    (Data.init input hlen : Data w r).mem (BitVec.ofNat w (a + 1)) = 0#w := by
  rw [init_mem_ofNat_succ input hlen ha, List.getElem?_eq_none hle, Option.getD_none]

/-- Widening `Data.init input hlen` to `w' ≥ w` yields `Data.init` on the zero-extended input. -/
theorem Data.setWidth_init {w' : ℕ} (input : List (BitVec w)) (hlen : input.length < 2 ^ w)
    (hw : w ≤ w') :
    (Data.init input hlen : Data w r).setWidth w' =
      Data.init (input.map (BitVec.setWidth w'))
        (by simpa only [List.length_map] using
          hlen.trans_le (Nat.pow_le_pow_right Nat.two_pos hw)) := by
  ext a : 2
  · simp [setWidth, init]
  · by_cases ha0 : a = 0#w'
    · subst ha0
      have h0 : (0#w').toNat < 2 ^ w := by simpa using Nat.two_pow_pos w
      have h0w : (0#w').setWidth w = 0#w := by simp
      simp only [setWidth, h0, ↓reduceIte, h0w, init_mem_zero, List.length_map,
        setWidth_ofNat_of_lt hlen hw]
    · have ha_pos : 0 < a.toNat := Nat.pos_of_ne_zero fun h0 =>
        ha0 (BitVec.eq_of_toNat_eq (by simpa using h0))
      by_cases hlt : a.toNat < 2 ^ w
      · have hne : a.setWidth w ≠ 0#w := by
          intro h
          have hval := congrArg BitVec.toNat h
          rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt, BitVec.toNat_zero] at hval
          omega
        simp only [setWidth, hlt, ↓reduceIte, init_mem_of_ne_zero _ _ hne,
          init_mem_of_ne_zero _ _ ha0, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt,
          List.getElem?_map]
        cases input[a.toNat - 1]? with
        | none => simp
        | some v => simp
      · have hge : input.length ≤ a.toNat - 1 := by omega
        simp only [setWidth, hlt, ↓reduceIte, init_mem_of_ne_zero _ _ ha0, List.getElem?_map,
          List.getElem?_eq_none hge, Option.map_none, Option.getD_none]

/-- Widening `State.init input hlen` to `w' ≥ w` yields `State.init` on the zero-extended input. -/
theorem State.setWidth_init {w' : ℕ} (input : List (BitVec w)) (hlen : input.length < 2 ^ w)
    (hw : w ≤ w') :
    (State.init input hlen : State w r).setWidth w' =
      State.init (input.map (BitVec.setWidth w'))
        (by simpa only [List.length_map] using
          hlen.trans_le (Nat.pow_le_pow_right Nat.two_pos hw)) :=
  State.ext rfl (Data.setWidth_init input hlen hw)

-- Standalone `attribute [scoped grind =]` attaches these dotted declarations (`Data.*`, `Cond.*`,
-- `State.*`) to `Cslib.WordRAM` rather than their inner prefix sub-namespaces, so
-- `open Cslib.WordRAM` activates them.
attribute [scoped grind =]
  Data.zero_regs Data.zero_mem
  Data.setReg_regs_self Data.setReg_regs_of_ne Data.setReg_mem
  Data.setMem_mem_self Data.setMem_mem_of_ne Data.setMem_regs
  Data.setWidth_regs
  Cond.holds_eq Cond.holds_lt
  State.zero_pc State.zero_data
  State.setWidth_pc State.setWidth_data
  State.init_pc State.init_data
  Data.init_regs Data.init_mem_zero Data.init_mem_ofNat_succ_of_lt Data.init_mem_ofNat_succ_of_le

end Cslib.WordRAM
