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
* `Cslib.WordRAM.Data`, `Cslib.WordRAM.State`: register file `Fin r → ℕ`, memory `ℕ → ℕ`, and
  program counter `pc : ℕ`, with checked (`trySetReg`) and unchecked (`setReg`, `setMem`) updates.
* `Cslib.WordRAM.Data.init`, `Cslib.WordRAM.State.init`, `Cslib.WordRAM.InputFits`: initial state
  placing the input length at address `0` and entries at `1, …, n` with all remaining memory `0`.
* `Cslib.WordRAM.Data.Bounded`: invariant that every register and memory cell holds a `w`-bit word.

## Design choices

* **Width-independent syntax and states.** `Program σ r` and `State r` do not index over the word
  width `w` (using `ℕ` with `Data.Bounded w` rather than `Fin (2 ^ w)` or `BitVec w`), so one
  program and one state can be compared directly across word widths without dependent casts.
* **Relation to `Cslib.URM`.** `Cslib.URM` uses unbounded natural-number registers (with inputs in
  registers) and halts on falling off the end of the program. `Cslib.WordRAM` instead uses a fixed
  finite register count `r`, indirectly addressed memory for arbitrary-length inputs, configurable
  ALU operations, and explicit `halt`.

## References

* [MIT–ULB CompGeom Group, *Undecidability of tiling with a tromino*][Tromino2025]
-/

@[expose] public section

namespace Cslib.WordRAM

universe u

variable {σ : Signature.{u}} {r : ℕ}

/-! ## Branch conditions, instructions, and programs -/

/-- Branch conditions comparing two registers. -/
inductive Cond (r : ℕ) where
  /-- Registers `i` and `j` hold equal words. -/
  | eq (i j : Fin r)
  /-- Register `i` holds a strictly smaller word than register `j`. -/
  | lt (i j : Fin r)
  deriving DecidableEq, Repr

/-- Flat word-RAM instructions over operation signature `σ` and `r` registers. Jump and branch
targets are zero-based instruction indices. -/
inductive Instr (σ : Signature.{u}) (r : ℕ) where
  /-- `const dst val` writes `val` into register `dst`, faulting if `¬Fits w val`. -/
  | const (dst : Fin r) (val : ℕ)
  /-- `copy dst src` copies register `src` into register `dst`. -/
  | copy (dst src : Fin r)
  /-- `alu op dst args` applies operation `op` to registers `args` and writes the result to `dst`,
  faulting if `op` is undefined or the result does not fit in `w` bits. -/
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

/-- Register file and indirectly addressed memory of a machine with `r` registers. -/
@[ext]
structure Data (r : ℕ) where
  /-- Contents of the `r` registers. -/
  regs : Fin r → ℕ
  /-- Contents of memory, indexed by natural-number addresses. -/
  mem : ℕ → ℕ

/-- Unchecked update of register `i` to `val`. -/
def Data.setReg (x : Data r) (i : Fin r) (val : ℕ) : Data r :=
  ⟨Function.update x.regs i val, x.mem⟩

/-- Unchecked update of memory address `addr` to `val`. -/
def Data.setMem (x : Data r) (addr val : ℕ) : Data r :=
  ⟨x.regs, Function.update x.mem addr val⟩

/-- Reading register `i` after `setReg i val` returns `val`. -/
@[simp]
theorem Data.setReg_regs_self (x : Data r) (i : Fin r) (val : ℕ) :
    (x.setReg i val).regs i = val := by
  simp [setReg]

/-- Reading register `j ≠ i` after `setReg i val` returns `x.regs j`. -/
@[simp]
theorem Data.setReg_regs_of_ne {x : Data r} {i j : Fin r} {val : ℕ} (h : j ≠ i) :
    (x.setReg i val).regs j = x.regs j := by
  simp [setReg, h]

/-- Setting a register leaves memory unchanged. -/
@[simp]
theorem Data.setReg_mem (x : Data r) (i : Fin r) (val : ℕ) :
    (x.setReg i val).mem = x.mem := rfl

/-- Reading address `addr` after `setMem addr val` returns `val`. -/
@[simp]
theorem Data.setMem_mem_self (x : Data r) (addr val : ℕ) :
    (x.setMem addr val).mem addr = val := by
  simp [setMem]

/-- Reading address `b ≠ addr` after `setMem addr val` returns `x.mem b`. -/
@[simp]
theorem Data.setMem_mem_of_ne {x : Data r} {addr b val : ℕ} (h : b ≠ addr) :
    (x.setMem addr val).mem b = x.mem b := by
  simp [setMem, h]

/-- Writing to memory leaves registers unchanged. -/
@[simp]
theorem Data.setMem_regs (x : Data r) (addr val : ℕ) :
    (x.setMem addr val).regs = x.regs := rfl

/-- Setting a register to its current value leaves `Data` unchanged. -/
@[simp]
theorem Data.setReg_eq_self (x : Data r) (i : Fin r) : x.setReg i (x.regs i) = x :=
  Data.ext (Function.update_eq_self i x.regs) rfl

/-- Setting the same register twice keeps the second value. -/
@[simp]
theorem Data.setReg_setReg (x : Data r) (i : Fin r) (u val : ℕ) :
    (x.setReg i u).setReg i val = x.setReg i val :=
  Data.ext (Function.update_idem ..) rfl

/-- Writing a memory cell to its current value leaves `Data` unchanged. -/
@[simp]
theorem Data.setMem_eq_self (x : Data r) (addr : ℕ) : x.setMem addr (x.mem addr) = x :=
  Data.ext rfl (Function.update_eq_self addr x.mem)

/-- Writing the same memory cell twice keeps the second value. -/
@[simp]
theorem Data.setMem_setMem (x : Data r) (addr u val : ℕ) :
    (x.setMem addr u).setMem addr val = x.setMem addr val :=
  Data.ext rfl (Function.update_idem ..)

/-- Register updates and memory writes commute. -/
theorem Data.setReg_setMem (x : Data r) (i : Fin r) (u addr val : ℕ) :
    (x.setReg i u).setMem addr val = (x.setMem addr val).setReg i u := rfl

/-- Checked update of register `i` to `val` at word width `w`: succeeds if `Fits w val` and
faults (`none`) otherwise. -/
def Data.trySetReg (x : Data r) (w : ℕ) (i : Fin r) (val : ℕ) : Option (Data r) :=
  if Fits w val then some (x.setReg i val) else none

/-- When `val` fits in `w` bits, `trySetReg` succeeds and updates register `i`. -/
@[simp]
theorem Data.trySetReg_of_fits {x : Data r} {w : ℕ} {i : Fin r} {val : ℕ} (h : Fits w val) :
    x.trySetReg w i val = some (x.setReg i val) := by
  simp [trySetReg, h]

/-- When `val` does not fit in `w` bits, `trySetReg` returns `none`. -/
@[simp]
theorem Data.trySetReg_of_not_fits {x : Data r} {w : ℕ} {i : Fin r} {val : ℕ} (h : ¬Fits w val) :
    x.trySetReg w i val = none := by
  simp [trySetReg, h]

/-- `x.trySetReg w i val = some y` iff `val` fits in `w` bits and `x.setReg i val = y`. -/
@[simp]
theorem Data.trySetReg_eq_some_iff {x y : Data r} {w : ℕ} {i : Fin r} {val : ℕ} :
    x.trySetReg w i val = some y ↔ Fits w val ∧ x.setReg i val = y := by
  simp only [trySetReg, Option.ite_none_right_eq_some, Option.some.injEq]

/-- `x.trySetReg w i val = none` iff `val` does not fit in `w` bits. -/
@[simp]
theorem Data.trySetReg_eq_none_iff {x : Data r} {w : ℕ} {i : Fin r} {val : ℕ} :
    x.trySetReg w i val = none ↔ ¬Fits w val := by
  simp only [trySetReg, ite_eq_right_iff, reduceCtorEq, imp_false]

/-- A machine state: the program counter and the register/memory data. -/
@[ext]
structure State (r : ℕ) where
  /-- Zero-based index of the next instruction to execute. -/
  pc : ℕ
  /-- Current register and memory contents. -/
  data : Data r

/-- Whether a branch condition holds of the register file. -/
def Cond.Holds : Cond r → Data r → Prop
  | .eq i j, x => x.regs i = x.regs j
  | .lt i j, x => x.regs i < x.regs j

/-- Decidability of `Cond.Holds`. -/
instance (c : Cond r) (x : Data r) : Decidable (c.Holds x) :=
  match c with
  | .eq i j => inferInstanceAs (Decidable (x.regs i = x.regs j))
  | .lt i j => inferInstanceAs (Decidable (x.regs i < x.regs j))

/-- `Cond.eq i j` holds iff registers `i` and `j` hold equal values. -/
@[simp]
theorem Cond.holds_eq {i j : Fin r} {x : Data r} : (Cond.eq i j).Holds x ↔ x.regs i = x.regs j :=
  Iff.rfl

/-- `Cond.lt i j` holds iff register `i` is strictly less than register `j`. -/
@[simp]
theorem Cond.holds_lt {i j : Fin r} {x : Data r} : (Cond.lt i j).Holds x ↔ x.regs i < x.regs j :=
  Iff.rfl

/-! ## Input convention and word bounds -/

/-- Initial machine data for an input word list: all registers `0`, `input.length` at memory
address `0`, the input words at addresses `1, …, input.length`, and `0` elsewhere. Placing the
input and zero-initializing memory beyond `input.length` are uncharged calling conventions. -/
def Data.init (input : List ℕ) : Data r where
  regs _ := 0
  mem a := if a = 0 then input.length else input[a - 1]?.getD 0

/-- Initial machine state for an input word list: program counter `0` and `Data.init input`. -/
@[simps]
def State.init (input : List ℕ) : State r := ⟨0, .init input⟩

/-- Default `Data r` (empty input, all registers and memory `0`). -/
instance : Inhabited (Data r) := ⟨.init []⟩

/-- Default `State r` (`pc = 0`, all registers and memory `0`). -/
instance : Inhabited (State r) := ⟨.init []⟩

/-- All registers start at `0` in `Data.init`. -/
@[simp]
theorem Data.init_regs (input : List ℕ) (i : Fin r) : (Data.init input).regs i = 0 := rfl

/-- Memory address `0` holds `input.length` in `Data.init`. -/
@[simp]
theorem Data.init_mem_zero (input : List ℕ) : (Data.init input : Data r).mem 0 = input.length :=
  rfl

/-- Memory address `a + 1` holds `input[a]?.getD 0` in `Data.init`. -/
@[simp]
theorem Data.init_mem_succ (input : List ℕ) (a : ℕ) :
    (Data.init input : Data r).mem (a + 1) = input[a]?.getD 0 := rfl

/-- For `a < input.length`, memory address `a + 1` holds `input[a]` in `Data.init`. -/
theorem Data.init_mem_succ_of_lt {input : List ℕ} {a : ℕ} (ha : a < input.length) :
    (Data.init input : Data r).mem (a + 1) = input[a] := by
  simp [ha]

/-- For `input.length ≤ a`, memory address `a + 1` is `0` in `Data.init`. -/
theorem Data.init_mem_succ_of_le {input : List ℕ} {a : ℕ} (ha : input.length ≤ a) :
    (Data.init input : Data r).mem (a + 1) = 0 := by
  simp [ha]

-- Standalone `attribute [scoped grind =]` attaches these dotted declarations (`Data.*`, `Cond.*`,
-- `State.*`) to `Cslib.WordRAM` rather than their inner prefix sub-namespaces, so
-- `open Cslib.WordRAM` activates them.
attribute [scoped grind =]
  Data.setReg_regs_self Data.setReg_regs_of_ne Data.setReg_mem
  Data.setMem_mem_self Data.setMem_mem_of_ne Data.setMem_regs
  Data.trySetReg_eq_some_iff Data.trySetReg_eq_none_iff
  Cond.holds_eq Cond.holds_lt
  State.init_pc State.init_data
  Data.init_regs Data.init_mem_zero Data.init_mem_succ_of_lt Data.init_mem_succ_of_le

/-- An input fits word width `w` when its length and every entry fit in `w` bits. -/
def InputFits (w : ℕ) (input : List ℕ) : Prop :=
  Fits w input.length ∧ ∀ x ∈ input, Fits w x

/-- Decidability of `InputFits w input`. -/
instance (w : ℕ) (input : List ℕ) : Decidable (InputFits w input) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The empty input fits in every word width `w`. -/
@[simp, scoped grind .]
theorem inputFits_nil (w : ℕ) : InputFits w [] :=
  ⟨fits_zero w, by simp⟩

/-- An input that fits in `w` bits also fits in every larger word width `w'`. -/
theorem InputFits.mono {w w' : ℕ} {input : List ℕ} (h : InputFits w input) (hw : w ≤ w') :
    InputFits w' input :=
  ⟨h.1.mono hw, fun x hx => (h.2 x hx).mono hw⟩

/-- Every finite input list fits at some word width at least any prescribed lower bound. -/
theorem exists_inputFits (input : List ℕ) (lower : ℕ) :
    ∃ w, lower ≤ w ∧ InputFits w input := by
  refine ⟨max lower (max input.length (input.max?.getD 0)), le_max_left _ _,
    (fits_self _).of_le ((le_max_left _ _).trans (le_max_right _ _)), fun x hx => ?_⟩
  cases hmax : input.max? with
  | none => cases List.max?_eq_none_iff.1 hmax ▸ hx
  | some m =>
    have hxm : x ≤ m := (List.max?_eq_some_iff.1 hmax).2 x hx
    exact (fits_self _).of_le ((hxm.trans (le_max_right _ _)).trans (le_max_right _ _))

/-- Every register and every memory cell of `x` holds a `w`-bit word. -/
def Data.Bounded (x : Data r) (w : ℕ) : Prop :=
  (∀ i, Fits w (x.regs i)) ∧ ∀ a, Fits w (x.mem a)

/-- Word-bounded data remains bounded at every larger word width. -/
theorem Data.Bounded.mono {x : Data r} {w w' : ℕ} (hx : x.Bounded w) (hw : w ≤ w') :
    x.Bounded w' :=
  ⟨fun i => (hx.1 i).mono hw, fun a => (hx.2 a).mono hw⟩

/-- Initial data for `input` is word-bounded at width `w` iff `InputFits w input`. -/
@[simp]
theorem Data.bounded_init_iff {w : ℕ} {input : List ℕ} :
    (Data.init input : Data r).Bounded w ↔ InputFits w input := by
  constructor
  · intro hb
    refine ⟨hb.2 0, fun x hx => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
    simpa [hi] using hb.2 (i + 1)
  · intro hi
    refine ⟨fun _ => fits_zero w, fun a => ?_⟩
    rcases a with _ | a
    · exact hi.1
    · rw [init_mem_succ]
      cases hv : input[a]? with
      | none => exact fits_zero w
      | some val => exact hi.2 val (List.mem_of_getElem? hv)

/-- Initial data for a fitting input is word-bounded. -/
theorem InputFits.bounded_init {w : ℕ} {input : List ℕ} (h : InputFits w input) :
    (Data.init input : Data r).Bounded w :=
  Data.bounded_init_iff.2 h

/-- Setting a register to a `w`-bit word preserves `Data.Bounded w`. -/
theorem Data.Bounded.setReg {x : Data r} {w : ℕ} (hx : x.Bounded w) {i : Fin r} {val : ℕ}
    (hv : Fits w val) : (x.setReg i val).Bounded w := by
  refine ⟨fun j => ?_, hx.2⟩
  rcases eq_or_ne j i with rfl | hj
  · simp [hv]
  · simp [hj, hx.1 j]

/-- Writing a `w`-bit word to memory preserves `Data.Bounded w`. -/
theorem Data.Bounded.setMem {x : Data r} {w : ℕ} (hx : x.Bounded w) {addr val : ℕ}
    (hv : Fits w val) : (x.setMem addr val).Bounded w := by
  refine ⟨hx.1, fun b => ?_⟩
  rcases eq_or_ne b addr with rfl | hb
  · simp [hv]
  · simp [hb, hx.2 b]

end Cslib.WordRAM
