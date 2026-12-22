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

Defines width-independent instructions (`Instr`, `Program`) and `w`-bit machine states (`Data`,
`State`) for the bounded-word RAM, adapted from [MIT–ULB CompGeom Group][Tromino2025].
The operational semantics lives in `WordRAM.Execution`.

`Program σ r` does not index over the word width `w`, so one fixed program runs at every word
width while `Data w r` and `State w r` store `BitVec w` registers, memory cells, and addresses
directly. `Data.init` places `input.length` at address `0#w` and input words at
`1#w, …, (input.length)#w` (requiring `input.length < 2 ^ w`).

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
  /-- `copy dst src` copies register `src` into register `dst`. -/
  | copy (dst src : Fin r)
  /-- `alu op dst args` applies operation `op` to registers `args` and writes the result to `dst`,
  faulting if `op` returns `none`. -/
  | alu (op : σ.Op) (dst : Fin r) (args : Fin (σ.Arity op) → Fin r)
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
instance [DecidableEq σ.Op] : DecidableEq (Instr σ r) := fun a b =>
  if h : a.ctorIdx = b.ctorIdx then
    match a, b, h with
    | .copy d₁ s₁, .copy d₂ s₂, _ => decidable_of_iff (d₁ = d₂ ∧ s₁ = s₂) (by simp)
    | .alu f₁ d₁ a₁, .alu f₂ d₂ a₂, _ =>
      match f₂, a₂, decEq f₁ f₂ with
      | _, a₂, isTrue rfl => decidable_of_iff (d₁ = d₂ ∧ ∀ i, a₁ i = a₂ i) (by simp [funext_iff])
      | _, _, isFalse hf => isFalse (by simp [hf])
    | .load d₁ a₁, .load d₂ a₂, _ => decidable_of_iff (d₁ = d₂ ∧ a₁ = a₂) (by simp)
    | .store a₁ s₁, .store a₂ s₂, _ => decidable_of_iff (a₁ = a₂ ∧ s₁ = s₂) (by simp)
    | .jump t₁, .jump t₂, _ => decidable_of_iff (t₁ = t₂) (by simp)
    | .branch c₁ t₁, .branch c₂ t₂, _ => decidable_of_iff (c₁ = c₂ ∧ t₁ = t₂) (by simp)
    | .halt i₁, .halt i₂, _ => decidable_of_iff (i₁ = i₂) (by simp)
  else
    isFalse fun heq => h (congrArg Instr.ctorIdx heq)

/-- Load a literal via a nullary ALU instruction. Both standard semantics fault if it overflows. -/
abbrev Instr.const (dst : Fin r) (val : ℕ) : Instr standardSignature r :=
  .alu (.const val) dst ![]

/-- Apply binary operation `f` of `standardSignature` to registers `i` and `j`, writing to `dst`. -/
abbrev Instr.bin (f : BinOp) (dst i j : Fin r) : Instr standardSignature r :=
  .alu (.bin f) dst ![i, j]

/-- Write the word width `w` into register `dst` under `standardSignature`. -/
abbrev Instr.width (dst : Fin r) : Instr standardSignature r :=
  .alu .width dst ![]

/-- A flat word-RAM program over operation signature `σ` and `r` registers is a list of instructions
indexed by the program counter. -/
abbrev Program (σ : Signature.{u}) (r : ℕ) := List (Instr σ r)

/-! ## Data, states, and input convention -/

/-- Register file and indirectly addressed memory of a `w`-bit machine with `r` registers. -/
@[ext]
structure Data (w r : ℕ) where
  /-- Contents of the `r` registers (`w`-bit words). -/
  regs : Fin r → BitVec w
  /-- Contents of memory, indexed by `w`-bit addresses. -/
  mem : BitVec w → BitVec w

/-- Update register `i` to `val`. -/
@[simps]
def Data.setReg (x : Data w r) (i : Fin r) (val : BitVec w) : Data w r :=
  { x with regs := Function.update x.regs i val }

/-- Update memory address `addr` to `val`. -/
@[simps]
def Data.setMem (x : Data w r) (addr val : BitVec w) : Data w r :=
  { x with mem := Function.update x.mem addr val }

/-- A `w`-bit machine state: the program counter and the register/memory data. -/
@[ext]
structure State (w r : ℕ) where
  /-- Zero-based index of the next instruction to execute. -/
  pc : ℕ
  /-- Current `w`-bit register and memory contents. -/
  data : Data w r

/-- Whether a branch condition holds of the register file. -/
@[simp]
def Cond.Holds : Cond r → Data w r → Prop
  | .eq i j, x => x.regs i = x.regs j
  | .lt i j, x => x.regs i < x.regs j

/-- Decidability of `Cond.Holds`. -/
instance (c : Cond r) (x : Data w r) : Decidable (c.Holds x) :=
  match c with
  | .eq i j => inferInstanceAs (Decidable (x.regs i = x.regs j))
  | .lt i j => inferInstanceAs (Decidable (x.regs i < x.regs j))

/-- Initial machine data for an input word list `input : List (BitVec w)` with
`input.length < 2 ^ w`: all registers `0#w`, `BitVec.ofNat w input.length` at memory address `0#w`,
the input words at addresses `1#w, …, (input.length)#w`, and `0#w` elsewhere. -/
@[simps regs]
def Data.init (input : List (BitVec w)) (hlen : input.length < 2 ^ w) : Data w r where
  regs _ := 0#w
  mem a := if a = 0#w then BitVec.ofNatLT input.length hlen else input[a.toNat - 1]?.getD 0#w

/-- Initial machine state for an input word list: program counter `0` and `Data.init input hlen`. -/
@[simps]
def State.init (input : List (BitVec w)) (hlen : input.length < 2 ^ w) : State w r :=
  ⟨0, .init input hlen⟩

/-- Default `Data w r`: empty-input initial data (all registers and memory cells `0#w`). -/
instance : Inhabited (Data w r) := ⟨.init [] (Nat.two_pow_pos w)⟩

/-- Default `State w r`: empty-input initial state (`pc = 0`, all registers and memory `0#w`). -/
instance : Inhabited (State w r) := ⟨.init [] (Nat.two_pow_pos w)⟩

/-- Memory address `0#w` holds `BitVec.ofNat w input.length` in `Data.init`. -/
@[simp]
theorem Data.init_mem_zero {input : List (BitVec w)} (hlen : input.length < 2 ^ w) :
    (Data.init input hlen : Data w r).mem 0#w = BitVec.ofNat w input.length :=
  BitVec.ofNatLT_eq_ofNat hlen

/-- Any nonzero address `a` holds `input[a.toNat - 1]?.getD 0#w` in `Data.init`. -/
theorem Data.init_mem_of_ne_zero {input : List (BitVec w)} (hlen : input.length < 2 ^ w)
    {a : BitVec w} (ha : a ≠ 0#w) :
    (Data.init input hlen : Data w r).mem a = input[a.toNat - 1]?.getD 0#w := by
  simp only [init, ha, ↓reduceIte]

/-- For `a + 1 < 2 ^ w`, memory address `BitVec.ofNat w (a + 1)` holds `input[a]?.getD 0#w` in
`Data.init`. -/
theorem Data.init_mem_ofNat_succ {input : List (BitVec w)} (hlen : input.length < 2 ^ w)
    {a : ℕ} (ha : a + 1 < 2 ^ w) :
    (Data.init input hlen : Data w r).mem (BitVec.ofNat w (a + 1)) = input[a]?.getD 0#w := by
  have hne : BitVec.ofNat w (a + 1) ≠ 0#w := by
    simp [BitVec.toNat_eq, Nat.mod_eq_of_lt ha]
  rw [init_mem_of_ne_zero hlen hne, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.add_sub_cancel]

/-- For `a < input.length`, memory address `BitVec.ofNat w (a + 1)` holds `input[a]` in
`Data.init`. -/
theorem Data.init_mem_ofNat_succ_of_lt {input : List (BitVec w)} (hlen : input.length < 2 ^ w)
    {a : ℕ} (ha : a < input.length) :
    (Data.init input hlen : Data w r).mem (BitVec.ofNat w (a + 1)) = input[a] := by
  rw [init_mem_ofNat_succ hlen (by lia), List.getElem?_eq_getElem ha, Option.getD_some]

-- Standalone `attribute [scoped grind =]` attaches these dotted declarations (`Data.*`, `Cond.*`,
-- `State.*`) to `Cslib.WordRAM` rather than their inner prefix sub-namespaces, so
-- `open Cslib.WordRAM` activates them.
attribute [scoped grind =]
  Data.setReg_regs Data.setReg_mem
  Data.setMem_regs Data.setMem_mem
  Cond.Holds
  State.init_pc State.init_data
  Data.init_regs Data.init_mem_zero Data.init_mem_ofNat_succ_of_lt

end Cslib.WordRAM
