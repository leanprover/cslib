/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import Cslib.Computability.Circuit.Depth

/-! # Circuit tests

These tests exercise zero-gate wiring, shared internal gates, multiple outputs,
program fold order, and the size and depth conventions of the generic circuit model.
-/

namespace CslibTests.Circuits

open Cslib.Circuits

inductive NandOp where
  | nand

abbrev nandSignature : Signature where
  Op := NandOp
  Arity := fun _ => 2

def nandInterpretation : Interpretation nandSignature Bool
  | .nand, input => !(input 0 && input 1)

def nandInputs : Line nandSignature 2 0 where
  op := .nand
  wires := Fin.cases (Wire.input 0) fun _ => Wire.input 1

def nandResultTwice : Line nandSignature 2 1 where
  op := .nand
  wires := fun _ => Wire.gate 0

def andProgram : Program nandSignature 2 2 :=
  .gate (.gate .empty nandInputs) nandResultTwice

-- Recording each line's gate count distinguishes the two traversal directions.
example : andProgram.foldl (fun {k} acc _ => k :: acc) [] = [1, 0] := rfl

example : andProgram.foldr (fun {k} _ acc => k :: acc) [] = [0, 1] := rfl

/-- The first output is AND and the second is NAND. Both reuse the first gate. -/
def andNandCircuit : Circuit nandSignature 2 2 where
  program := andProgram
  outputs := Fin.cases (Wire.gate 1) fun _ => Wire.gate 0

def allTrue : Fin 2 → Bool := fun _ => true

def trueFalse : Fin 2 → Bool := Fin.cases true fun _ => false

example : andNandCircuit.eval nandInterpretation allTrue 0 = true := rfl

example : andNandCircuit.eval nandInterpretation allTrue 1 = false := rfl

example : andNandCircuit.eval nandInterpretation trueFalse 0 = false := rfl

example : andNandCircuit.eval nandInterpretation trueFalse 1 = true := rfl

example : andNandCircuit.size = 2 := rfl

example : andNandCircuit.depth = 2 := rfl

/-- A later unused gate contributes to program depth but not to circuit depth. -/
def firstGateOnly : Circuit nandSignature 2 1 := ⟨andProgram, fun _ => Wire.gate 0⟩

example : firstGateOnly.depth = 1 := rfl

example : firstGateOnly.depth < firstGateOnly.program.depth := by decide

example : andNandCircuit.FanInAtMost 2 := by decide

example : ¬ andNandCircuit.FanInAtMost 1 := by decide

example : andNandCircuit.computation nandInterpretation allTrue 0 = false := rfl

example : andNandCircuit.computation nandInterpretation allTrue 1 = true := rfl

example : andNandCircuit.computation nandInterpretation allTrue 2 = true := rfl

example : andNandCircuit.computation nandInterpretation allTrue 3 = false := rfl

example : andNandCircuit.trace nandInterpretation allTrue 1 = true := rfl

example : andNandCircuit.trace nandInterpretation allTrue 2 = false := rfl

example : andNandCircuit.trace nandInterpretation allTrue 3 = true := rfl

example : andNandCircuit.trace nandInterpretation allTrue 4 = true := rfl

/-- A zero-gate circuit can permute inputs without introducing artificial gates. -/
def swap : Circuit nandSignature 2 2 := Circuit.wiring nandSignature (Fin.cases 1 fun _ => 0)

example : swap.eval nandInterpretation trueFalse 0 = false := rfl

example : swap.eval nandInterpretation trueFalse 1 = true := rfl

example : swap.size = 0 := rfl

example : swap.depth = 0 := rfl

example (select : Fin 3 → Fin 2) : (Circuit.wiring nandSignature select).depth = 0 := by simp

example (select : Fin 3 → Fin 2) : (Circuit.wiring nandSignature select).FanInAtMost 0 := by
  simp

example (x : Fin 2 → Bool) : swap.eval nandInterpretation x 0 = x 1 := by simp [swap]

/-- Duplicating an output wire is also free. -/
def duplicateFirst : Circuit nandSignature 2 2 := Circuit.wiring nandSignature fun _ => 0

example : duplicateFirst.eval nandInterpretation trueFalse 0 = true := rfl

example : duplicateFirst.eval nandInterpretation trueFalse 1 = true := rfl

example : duplicateFirst.size = 0 := rfl

example : duplicateFirst.Computes nandInterpretation fun x _ => x 0 :=
  Circuit.wiring_computes _ _

example : (Circuit.id nandSignature 2).Computes nandInterpretation fun x => x := by
  intro x
  simp

def noOutputs : Circuit nandSignature 2 0 := ⟨andProgram, Fin.elim0⟩

-- The size is determined by the program's type.
example : noOutputs.size = 2 := rfl

example : noOutputs.depth = 0 := rfl

inductive ConstantOp where
  | truth

def constantSignature : Signature where
  Op := ConstantOp
  Arity := fun _ => 0

def constantInterpretation : Interpretation constantSignature Bool
  | .truth, _ => true

def truthLine : Line constantSignature 0 0 where
  op := .truth
  wires := Fin.elim0

def truthProgram : Program constantSignature 0 1 :=
  .gate .empty truthLine

def truthCircuit : Circuit constantSignature 0 1 where
  program := truthProgram
  outputs := fun _ => Wire.gate 0

example : truthCircuit.eval constantInterpretation Fin.elim0 0 = true := rfl

example : truthCircuit.FanInAtMost 0 := by decide

example : truthCircuit.depth = 1 := rfl

-- A depth bound for selected outputs follows from the public maximum characterization.
example {σ : Signature} {n m k : Nat} (c : Circuit σ n m) (select : Fin k → Fin m) :
    (⟨c.program, c.outputs ∘ select⟩ : Circuit σ n k).depth ≤ c.depth := by
  apply (Circuit.depth_le_iff _).mpr
  intro j
  exact c.outputDepths_le_depth (select j)

-- The line bound accounts for constant gates even though their argument bounds are vacuous.
example {σ : Signature} {n g : Nat} (line : Line σ n g) (h : σ.Arity line.op = 0)
    (depths : Wire n g → Nat) : line.depth depths = 1 := by
  apply Nat.le_antisymm
  · apply (line.depth_le_add_one_iff depths).mpr
    intro j
    exact (Fin.cast h j).elim0
  · exact line.depth_pos depths

/-! ### Compiled evaluation of shared gates -/

private inductive AddOp where
  | add

private abbrev addSignature : Signature where
  Op := AddOp
  Arity := fun _ => 2

private def addInterpretation : Interpretation addSignature Nat
  | .add, input => input 0 + input 1

/-- Fibonacci DAG program: gate `0` adds inputs `0` and `1`, gate `1` adds input `1` and gate `0`,
and gate `k + 2` adds gates `k` and `k + 1`. Every earlier gate is shared by two later gates. -/
private def fibProgram : (n : Nat) → Program addSignature 2 (n + 2)
  | 0 =>
      let l0 : Line addSignature 2 0 :=
        ⟨.add, Fin.cases (.input 0) fun _ => .input 1⟩
      let l1 : Line addSignature 2 1 :=
        ⟨.add, Fin.cases (.input 1) fun _ => .gate 0⟩
      .gate (.gate .empty l0) l1
  | n + 1 =>
      let prev := fibProgram n
      let lk : Line addSignature 2 (n + 2) :=
        ⟨.add, Fin.cases (.gate ⟨n, by omega⟩) fun _ => .gate ⟨n + 1, by omega⟩⟩
      .gate prev lk

/-- info: (165580141, 40, 40) -/
#guard_msgs in
#eval
  let p := fibProgram 38
  let last : Fin 40 := ⟨39, by omega⟩
  (p.eval addInterpretation (Fin.cases 0 fun _ => 1) last, p.depths last, p.depth)

private def readTracedOutputs (c : Circuit addSignature 2 4) : List Nat :=
  let tracedAdd : Interpretation addSignature Nat := fun op args =>
    dbgTrace "add" fun _ => addInterpretation op args
  List.ofFn (c.eval tracedAdd (Fin.cases 0 fun _ => 1))

-- Four outputs read the same gate. Each gate is evaluated once.
/--
info: add
add
add
add
---
info: [5, 5, 5, 5]
-/
#guard_msgs in
#eval readTracedOutputs ⟨fibProgram 2, fun _ => .gate 3⟩

-- Direct inputs can be read without forcing any gates.
/-- info: [1, 1, 1, 1] -/
#guard_msgs in
#eval readTracedOutputs ⟨fibProgram 2, fun _ => .input 1⟩

end CslibTests.Circuits
