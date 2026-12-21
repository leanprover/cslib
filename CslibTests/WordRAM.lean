/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import Cslib.Computability.Machines.WordRAM.SetWidth

/-!
# Word-RAM tests

Exercises the bounded-word RAM operational semantics: overflow faults, out-of-bounds fetches,
non-termination, zero-width and zero-register edge cases, width-guarded left shifts,
`Semantics.exact` vs. `Semantics.totalNat` and modular wrap-around semantics via
`Semantics.Refines`, width monotonicity (`Program.WidthMono`, `Terminates.mono_width_init`), and a
verified array-summation loop program with an exact instruction count.
-/

namespace CslibTests.WordRAM

open Cslib.WordRAM

/-! ## Local tail-recursive test evaluator -/

private inductive EvalResult (w : ℕ) where
  | halt (val : BitVec w) (steps : ℕ)
  | fault (steps : ℕ)
  | outOfFuel
  deriving DecidableEq

private def eval {σ : Signature} {r : ℕ} (S : Semantics σ) (w : ℕ) (p : Program σ r)
    (fuel : ℕ) (s : State w r) : EvalResult w :=
  go fuel 0 s
where
  go : ℕ → ℕ → State w r → EvalResult w
    | 0, _, _ => .outOfFuel
    | fuel + 1, acc, s =>
      match step S w p s with
      | .next t => go fuel (acc + 1) t
      | .stop (.halt _ val) => .halt val (acc + 1)
      | .stop .fault => .fault (acc + 1)

/-! ## Overflow, faults, edge cases, and instructions -/

/-- Literal and arithmetic overflow faults. -/
example :
    eval .exact 3 [.const (0 : Fin 1) 8, .halt 0] 5 default = .fault 1 ∧
    eval .exact 3 [.const (0 : Fin 1) 7, .halt 0] 5 default = .halt 7#3 2 ∧
    eval .exact 3 [.const (0 : Fin 1) 5, .bin .add 0 0 0, .halt 0] 5 default = .fault 2 ∧
    eval .exact 3 [.const (0 : Fin 1) 3, .bin .mul 0 0 0, .halt 0] 5 default = .fault 2 ∧
    eval .totalNat 3 [.const (0 : Fin 1) 5, .bin .add 0 0 0, .halt 0] 5 default = .fault 2 ∧
    eval .totalNat 3 [.const (0 : Fin 1) 3, .bin .mul 0 0 0, .halt 0] 5 default = .fault 2 ∧
    eval .totalNat 4 [.const (0 : Fin 2) 4, .const 1 2, .bin .shiftLeft 0 0 1, .halt 0] 10 default =
      .fault 3 := by
  decide

/-- Out-of-bounds fetches, non-termination, and zero-register / zero-width edge cases. -/
example :
    eval .exact 8 [.const (0 : Fin 1) 5] 5 default = .fault 2 ∧
    eval .exact 8 ([] : Program standardSignature 1) 5 default = .fault 1 ∧
    eval .exact 8 ([.jump 5] : Program standardSignature 1) 5 default = .fault 2 ∧
    eval .exact 8 ([.jump 0] : Program standardSignature 1) 5 default = .outOfFuel ∧
    eval .exact 8 ([] : Program standardSignature 0) 5 default = .fault 1 ∧
    eval .exact 8 ([.jump 5] : Program standardSignature 0) 5 default = .fault 2 ∧
    eval .exact 8 ([.jump 0] : Program standardSignature 0) 5 default = .outOfFuel ∧
    eval .exact 0 [.const (0 : Fin 1) 0, .halt 0] 5 default = .halt 0#0 2 ∧
    eval .exact 0 [.const (0 : Fin 1) 1, .halt 0] 5 default = .fault 1 ∧
    eval .exact 0 [.width (0 : Fin 1), .halt 0] 5 default = .halt 0#0 2 ∧
    eval .exact 4 [.width (0 : Fin 1), .halt 0] 5 default = .halt 4#4 2 ∧
    eval .exact 5 [.width (0 : Fin 1), .halt 0] 5 default = .halt 5#5 2 := by
  decide

/-- Width-guarded left shifts and logical right shifts, including large shift counts. -/
example :
    eval .exact 4 [.const (0 : Fin 2) 4, .const 1 2, .bin .shiftLeft 0 0 1, .halt 0] 10 default =
      .fault 3 ∧
    eval .exact 64
      [.const (0 : Fin 2) 1, .const 1 (2 ^ 30), .bin .shiftLeft 0 0 1, .halt 0] 10 default =
      .fault 3 ∧
    eval .exact 64
      [.const (0 : Fin 2) 0, .const 1 (2 ^ 30), .bin .shiftLeft 0 0 1, .halt 0] 10 default =
      .halt 0#64 4 ∧
    eval .exact 64
      [.const (0 : Fin 2) 1, .const 1 (2 ^ 30), .bin .shiftRight 0 0 1, .halt 0] 10 default =
      .halt 0#64 4 := by
  decide

/-- Input layout, memory round-trips, copies, and taken / fall-through branches. -/
example :
    eval .exact 8 [.load (1 : Fin 2) 0, .halt 1] 5 (.init [5#8, 6#8, 7#8] (by decide)) =
      .halt 3#8 2 ∧
    eval .exact 8 [.const (0 : Fin 2) 4, .load 1 0, .halt 1] 5 (.init [5#8, 6#8, 7#8] (by decide)) =
      .halt 0#8 3 ∧
    eval .exact 8
      [.const (0 : Fin 2) 10, .const 1 42, .store 0 1,
        .const 1 0, .load 1 0, .copy 0 1, .branch (.eq 0 1) 8, .halt 1, .halt 0]
      15 default = .halt 42#8 8 ∧
    eval .exact 8
      [.const (0 : Fin 2) 1, .const 1 2, .branch (.eq 0 1) 4, .halt 0, .halt 1]
      10 default = .halt 1#8 4 := by
  decide

/-- An out-of-bounds program counter faults and therefore cannot halt. -/
example (w : ℕ) (p : Program standardSignature 1) (s : State w 1) (h : p.length ≤ s.pc)
    (d : Data w 1) (val : BitVec w) (n : ℕ) : ¬Terminates .exact w p s (.halt d val) n :=
  fun hh => by cases ((Terminates.of_step (step_of_length_le h)).unique hh).1

/-- An overflowing literal faults and therefore cannot halt. -/
example (d : Data 3 1) (val : BitVec 3) (n : ℕ) :
    ¬Terminates .exact 3 [.const (0 : Fin 1) 8, .halt 0] default (.halt d val) n :=
  fun hh => by cases ((Terminates.of_step (step_alu_fault rfl (by decide))).unique hh).1

/-- Decidable equality on `Instr`, including `.alu` instructions. -/
example :
    (Instr.bin .add (0 : Fin 2) 0 1 = Instr.bin .add 0 0 1) ∧
    (Instr.bin .add (0 : Fin 2) 0 1 ≠ Instr.bin .sub 0 0 1) ∧
    (Instr.bin .add (0 : Fin 2) 0 1 ≠ Instr.bin .add 0 1 0) ∧
    (Instr.width (0 : Fin 2) ≠ Instr.halt 0) := by
  decide

/-! ## Comparing `Semantics.exact`, `Semantics.totalNat`, and modular semantics -/

/-- Load the first two input words into registers `0` and `1` and apply binary operation `f`. -/
private def applyBin (f : BinOp) : Program standardSignature 3 :=
  [.const 2 1, .load 0 2, .const 2 2, .load 1 2, .bin f 0 0 1, .halt 0]

/-- Exact subtraction faults on underflow and exact division/remainder fault on zero divisors,
whereas `Semantics.totalNat` uses truncated subtraction and Lean's `x / 0#w = 0#w`, `x % 0#w = x`.
All other binary operations agree. -/
example :
    eval .exact 4 (applyBin .sub) 10 (.init [5#4, 3#4] (by decide)) = .halt 2#4 6 ∧
    eval .exact 4 (applyBin .sub) 10 (.init [3#4, 5#4] (by decide)) = .fault 5 ∧
    eval .totalNat 4 (applyBin .sub) 10 (.init [3#4, 5#4] (by decide)) = .halt 0#4 6 ∧
    eval .exact 4 (applyBin .div) 10 (.init [7#4, 2#4] (by decide)) = .halt 3#4 6 ∧
    eval .exact 4 (applyBin .div) 10 (.init [7#4, 0#4] (by decide)) = .fault 5 ∧
    eval .exact 4 (applyBin .mod) 10 (.init [7#4, 0#4] (by decide)) = .fault 5 ∧
    eval .totalNat 4 (applyBin .div) 10 (.init [7#4, 0#4] (by decide)) = .halt 0#4 6 ∧
    eval .totalNat 4 (applyBin .mod) 10 (.init [7#4, 0#4] (by decide)) = .halt 7#4 6 ∧
    eval .exact 4 (applyBin .mul) 10 (.init [3#4, 4#4] (by decide)) = .halt 12#4 6 ∧
    eval .exact 4 (applyBin .and) 10 (.init [6#4, 3#4] (by decide)) = .halt 2#4 6 ∧
    eval .exact 4 (applyBin .or) 10 (.init [6#4, 3#4] (by decide)) = .halt 7#4 6 ∧
    eval .exact 4 (applyBin .xor) 10 (.init [6#4, 3#4] (by decide)) = .halt 5#4 6 ∧
    eval .exact 4 (applyBin .shiftLeft) 10 (.init [3#4, 2#4] (by decide)) = .halt 12#4 6 ∧
    eval .exact 4 (applyBin .shiftRight) 10 (.init [13#4, 2#4] (by decide)) = .halt 3#4 6 := by
  decide

/-- Modular wrap-around (`mod 2 ^ w`) semantics on `standardSignature`: addition, subtraction,
multiplication, and left shift are native `BitVec w` operations, while all other binary operations
match `BinOp.evalExact`. -/
private def modularSemantics : Semantics standardSignature :=
  .ofBinOp fun f {_} x y =>
    match f with
    | .add => some (x + y)
    | .sub => some (x - y)
    | .mul => some (x * y)
    | .shiftLeft => some (x <<< y)
    | f => f.evalExact x y

/-- `modularSemantics` wraps around on overflowing `add`/`mul`/`shiftLeft` and underflowing `sub`,
while still faulting on division by zero. -/
example :
    eval modularSemantics 4 (applyBin .add) 10 (.init [12#4, 7#4] (by decide)) = .halt 3#4 6 ∧
    eval modularSemantics 4 (applyBin .sub) 10 (.init [3#4, 5#4] (by decide)) = .halt 14#4 6 ∧
    eval modularSemantics 4 (applyBin .mul) 10 (.init [5#4, 5#4] (by decide)) = .halt 9#4 6 ∧
    eval modularSemantics 4 (applyBin .shiftLeft) 10 (.init [5#4, 2#4] (by decide)) = .halt 4#4 6 ∧
    eval modularSemantics 4 (applyBin .div) 10 (.init [7#4, 0#4] (by decide)) = .fault 5 := by
  decide

/-- `Semantics.exact` refines `modularSemantics`. -/
private theorem exact_refines_modular : Semantics.exact.Refines modularSemantics := by
  intro w f args val h
  cases f with
  | const _ | width => exact h
  | bin b =>
    cases b with
    | add | sub | mul =>
      simp only [Semantics.ofBinOp_interp_bin, BinOp.evalExact] at h
      split at h
      · exact h
      · cases h
    | shiftLeft =>
      simp only [Semantics.ofBinOp_interp_bin, BinOp.evalExact] at h
      obtain ⟨_, rfl⟩ := shiftLeftChecked_eq_some_iff.1 h
      rfl
    | div | mod | and | or | xor | shiftRight =>
      exact h

/-- At the addressing limit for two-bit words, the length at address zero and the final
input word at address three occupy distinct cells. -/
example :
    let x : Data 2 0 := .init [0#2, 1#2, 2#2] (by decide)
    x.mem 0#2 = 3#2 ∧ x.mem 3#2 = 2#2 := by
  decide

/-! ## Verified loop program: summing an input list -/

section SumProgram

/-- Register `0`: input length `n`. -/
private abbrev rLen : Fin 5 := 0
/-- Register `1`: constant `1`. -/
private abbrev rOne : Fin 5 := 1
/-- Register `2`: number of elements summed so far. -/
private abbrev rIdx : Fin 5 := 2
/-- Register `3`: running sum. -/
private abbrev rAcc : Fin 5 := 3
/-- Register `4`: scratch register holding the loaded word. -/
private abbrev rVal : Fin 5 := 4

/-- Sum the input words `mem[1#w], …, mem[mem[0#w]]` in `5 * n + 4` instructions. -/
private def sumProgram : Program standardSignature 5 :=
  [ .load rLen rIdx,
    .const rOne 1,
    .branch (.lt rIdx rLen) 4,
    .halt rAcc,
    .bin .add rIdx rIdx rOne,
    .load rVal rIdx,
    .bin .add rAcc rAcc rVal,
    .jump 2 ]

/-- Concrete executions of `sumProgram`, including the tight addressing boundary at `w = 2`,
faulting at `w = 0`, and overflowing at `w = 3` while succeeding at `w = 4`. -/
example :
    eval .exact 4 sumProgram 50 default = .halt 0#4 4 ∧
    eval .exact 4 sumProgram 50 (.init [5#4] (by decide)) = .halt 5#4 9 ∧
    eval .exact 4 sumProgram 50 (.init [2#4, 3#4, 7#4] (by decide)) = .halt 12#4 19 ∧
    eval .exact 2 sumProgram 50 (.init [0#2, 0#2, 0#2] (by decide)) = .halt 0#2 19 ∧
    eval .exact 0 sumProgram 50 default = .fault 2 ∧
    (eval .exact 3 sumProgram 50 (.init [5#3, 5#3] (by decide)) = .fault 11 ∧
      eval .exact 4 sumProgram 50 (.init [5#4, 5#4] (by decide)) = .halt 10#4 14) := by
  decide

/-- Loop invariant for `sumProgram`: from `pc = 2` with `k ≤ input.length` elements already
accumulated, `sumProgram` halts with `BitVec.ofNat w (input.map BitVec.toNat).sum` in
`5 * (input.length - k) + 2` instructions without modifying memory. -/
private theorem sumProgram_loop {w : ℕ} {input : List (BitVec w)}
    (hlen : input.length < 2 ^ w) (hsum : (input.map BitVec.toNat).sum < 2 ^ w) :
    ∀ {k : ℕ} (hk : k ≤ input.length) (x : Data w 5),
      x.regs rLen = BitVec.ofNat w input.length →
      x.regs rOne = BitVec.ofNat w 1 →
      x.regs rIdx = BitVec.ofNat w k →
      x.regs rAcc = BitVec.ofNat w ((input.take k).map BitVec.toNat).sum →
      (∀ i (hi : i < input.length), x.mem (BitVec.ofNat w (i + 1)) = input[i]) →
      ∃ d, d.mem = x.mem ∧
        Terminates .exact w sumProgram ⟨2, x⟩
          (.halt d (BitVec.ofNat w (input.map BitVec.toNat).sum))
          (5 * (input.length - k) + 2) := by
  intro k
  induction hrem : input.length - k generalizing k with
  | zero =>
    intro hk x hRlen _ hRidx hRacc _
    have hkeq : k = input.length := by lia
    subst hkeq
    have hstep2 : Next .exact w sumProgram ⟨2, x⟩ ⟨3, x⟩ :=
      .of_branch_neg rfl (by simp [hRidx, hRlen])
    have hstep3 : step .exact w sumProgram ⟨3, x⟩ =
        .stop (.halt x (BitVec.ofNat w (input.map BitVec.toNat).sum)) := by
      rw [step_halt rfl, hRacc, List.take_length]
    exact ⟨x, rfl, (Terminates.of_step hstep3).head hstep2⟩
  | succ m ih =>
    intro hk x hRlen hRone hRidx hRacc hmem
    have hlt : k < input.length := by lia
    have h1lt : 1 < 2 ^ w := by lia
    have hklt : k < 2 ^ w := by lia
    have hk1lt : k + 1 < 2 ^ w := by lia
    have hcond : (Cond.lt rIdx rLen).Holds x := by
      simp only [Cond.Holds, hRidx, hRlen, BitVec.lt_def, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hklt, Nat.mod_eq_of_lt hlen]
      exact hlt
    have hstep2 : Next .exact w sumProgram ⟨2, x⟩ ⟨4, x⟩ := .of_branch_pos rfl hcond
    have hk1_ov : (BitVec.ofNat w k).toNat + (BitVec.ofNat w 1).toNat < 2 ^ w := by
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hklt, Nat.mod_eq_of_lt h1lt]
      exact hk1lt
    let x1 := x.setReg rIdx (BitVec.ofNat w (k + 1))
    have hstep4 : Next .exact w sumProgram ⟨4, x⟩ ⟨5, x1⟩ :=
      .of_alu rfl (by
        simp only [Semantics.ofBinOp_interp_bin, BinOp.evalExact, Function.comp_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, hRidx, hRone, hk1_ov, ↓reduceIte,
          BitVec.ofNat_add_ofNat])
    let x2 := x1.setReg rVal input[k]
    have hstep5 : Next .exact w sumProgram ⟨5, x1⟩ ⟨6, x2⟩ := by
      have hload : x1.mem (x1.regs rIdx) = input[k] := by
        simpa [x1] using hmem k hlt
      dsimp only [x2]
      rw [← hload]
      exact .of_load rfl
    have htake : ((input.take (k + 1)).map BitVec.toNat).sum =
        ((input.take k).map BitVec.toNat).sum + input[k].toNat := by
      rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some,
        List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
    have hacc_lt : ((input.take k).map BitVec.toNat).sum + input[k].toNat < 2 ^ w := by
      refine Nat.lt_of_le_of_lt ?_ hsum
      rw [← htake]
      conv_rhs => rw [← List.take_append_drop (k + 1) input, List.map_append, List.sum_append]
      exact Nat.le_add_right _ _
    have hpref_lt : ((input.take k).map BitVec.toNat).sum < 2 ^ w := by lia
    have hacc_ov :
        (BitVec.ofNat w ((input.take k).map BitVec.toNat).sum).toNat + input[k].toNat < 2 ^ w := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpref_lt]
      exact hacc_lt
    have hacc_eq :
        BitVec.ofNat w ((input.take k).map BitVec.toNat).sum + input[k] =
          BitVec.ofNat w (((input.take k).map BitVec.toNat).sum + input[k].toNat) := by
      rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    let x3 := x2.setReg rAcc
      (BitVec.ofNat w (((input.take k).map BitVec.toNat).sum + input[k].toNat))
    have hstep6 : Next .exact w sumProgram ⟨6, x2⟩ ⟨7, x3⟩ :=
      .of_alu rfl (by
        have hrAcc2 : x2.regs rAcc = BitVec.ofNat w ((input.take k).map BitVec.toNat).sum := by
          grind
        have hrVal2 : x2.regs rVal = input[k] := by grind
        simp only [Semantics.ofBinOp_interp_bin, BinOp.evalExact, Function.comp_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, hrAcc2, hrVal2, hacc_ov, ↓reduceIte, hacc_eq])
    have hstep7 : Next .exact w sumProgram ⟨7, x3⟩ ⟨2, x3⟩ := .of_jump rfl
    obtain ⟨d, hmemd, hrest⟩ :=
      ih (k := k + 1) (by lia) (by lia) x3
        (by grind) (by grind) (by grind)
        (by simp only [x3, Data.setReg_regs, Function.update_self, htake]) hmem
    refine ⟨d, hmemd, ?_⟩
    rw [show 5 * (m + 1) + 2 = (5 * m + 2) + 1 + 1 + 1 + 1 + 1 by lia]
    exact ((((hrest.head hstep7).head hstep6).head hstep5).head hstep4).head hstep2

/-- For every input word list whose length and sum fit in `w ≥ 1` bits, `sumProgram` halts with
`BitVec.ofNat w (input.map BitVec.toNat).sum` in `5 * input.length + 4` instructions under
`Semantics.exact`, leaving memory unchanged. -/
private theorem sumProgram_halts {w : ℕ} {input : List (BitVec w)} (hw : w ≠ 0)
    (hlen : input.length < 2 ^ w) (hsum : (input.map BitVec.toNat).sum < 2 ^ w) :
    ∃ d, d.mem = (Data.init input hlen : Data w 5).mem ∧
      Terminates .exact w sumProgram (.init input hlen)
        (.halt d (BitVec.ofNat w (input.map BitVec.toNat).sum)) (5 * input.length + 4) := by
  let x0 : Data w 5 := Data.init input hlen
  let x1 := x0.setReg rLen (BitVec.ofNat w input.length)
  have hstep0 : Next .exact w sumProgram ⟨0, x0⟩ ⟨1, x1⟩ := by
    have hload : x0.mem (x0.regs rIdx) = BitVec.ofNat w input.length := by simp [x0]
    dsimp only [x1]
    rw [← hload]
    exact .of_load rfl
  let x2 := x1.setReg rOne (BitVec.ofNat w 1)
  have h1lt : 1 < 2 ^ w := Nat.one_lt_two_pow hw
  have hstep1 : Next .exact w sumProgram ⟨1, x1⟩ ⟨2, x2⟩ := .of_alu rfl (by simp [h1lt])
  obtain ⟨d, hmemd, hloop⟩ :=
    sumProgram_loop hlen hsum (Nat.zero_le _) x2
      (by grind) (by grind) (by grind) (by grind)
      (fun _ => Data.init_mem_ofNat_succ_of_lt (r := 5) hlen)
  refine ⟨d, hmemd, ?_⟩
  let q : RunPath .exact w sumProgram :=
    ⟨2, ![⟨0, x0⟩, ⟨1, x1⟩, ⟨2, x2⟩], fun | ⟨0, _⟩ => hstep0 | ⟨1, _⟩ => hstep1⟩
  rw [show 5 * input.length + 4 = q.length + (5 * (input.length - 0) + 2) by dsimp [q]; lia]
  exact Terminates.of_path q hloop

/-- `sumProgram_halts` transfers to `Semantics.totalNat` and `modularSemantics` via
`Terminates.of_refines`. -/
example {w : ℕ} {input : List (BitVec w)} (hw : w ≠ 0)
    (hlen : input.length < 2 ^ w) (hsum : (input.map BitVec.toNat).sum < 2 ^ w) :
    ∃ d,
      Terminates .totalNat w sumProgram (.init input hlen)
        (.halt d (BitVec.ofNat w (input.map BitVec.toNat).sum)) (5 * input.length + 4) ∧
      Terminates modularSemantics w sumProgram (.init input hlen)
        (.halt d (BitVec.ofNat w (input.map BitVec.toNat).sum)) (5 * input.length + 4) :=
  let ⟨d, _, hd⟩ := sumProgram_halts hw hlen hsum
  ⟨d, hd.of_refines Semantics.exact_refines_totalNat, hd.of_refines exact_refines_modular⟩

/-- `Terminates.unique` fixes the output word and step count of `sumProgram`. -/
example {w : ℕ} {d : Data w 5} {val : BitVec w} {n : ℕ} {input : List (BitVec w)} (hw : w ≠ 0)
    (hlen : input.length < 2 ^ w) (hsum : (input.map BitVec.toNat).sum < 2 ^ w)
    (h : Terminates .exact w sumProgram (.init input hlen) (.halt d val) n) :
    val = BitVec.ofNat w (input.map BitVec.toNat).sum ∧ n = 5 * input.length + 4 := by
  obtain ⟨_, _, h'⟩ := sumProgram_halts hw hlen hsum
  obtain ⟨hout, rfl⟩ := h.unique h'
  exact ⟨(Terminal.halt.inj hout).2, rfl⟩

/-- `sumProgram` is width-monotonic under `Semantics.exact` and `Semantics.totalNat`, whereas a
program using `Instr.width` is not. -/
example :
    sumProgram.WidthMono .exact ∧
    sumProgram.WidthMono .totalNat ∧
    ¬Program.WidthMono ([.width (0 : Fin 1), .halt 0] : Program standardSignature 1) .exact := by
  simp [sumProgram]

/-- `sumProgram_halts` lifts to every larger word width `w' ≥ w` via
`Terminates.mono_width_init`, preserving final memory on widened addresses. -/
example {w w' : ℕ} {input : List (BitVec w)} (hw : w ≠ 0) (hle : w ≤ w')
    (hlen : input.length < 2 ^ w) (hsum : (input.map BitVec.toNat).sum < 2 ^ w) :
    ∃ d : Data w' 5,
      Terminates .exact w' sumProgram
        (.init (input.map (BitVec.setWidth w'))
          (by simpa only [List.length_map] using
            hlen.trans_le (Nat.pow_le_pow_right Nat.two_pos hle)))
        (.halt d (BitVec.ofNat w' (input.map BitVec.toNat).sum)) (5 * input.length + 4) ∧
      d.mem 0#w' = BitVec.ofNat w' input.length ∧
      ∀ a : BitVec w,
        d.mem (a.setWidth w') = ((Data.init input hlen : Data w 5).mem a).setWidth w' := by
  obtain ⟨d, hmem, hterm⟩ := sumProgram_halts hw hlen hsum
  have hlift := hterm.mono_width_init (by simp [sumProgram]) hle
  refine ⟨d.setWidth w', ?_, ?_, fun a => ?_⟩
  · simpa only [BitVec.setWidth_ofNat_of_le_of_lt hle hsum] using hlift
  · rw [Data.setWidth_mem_zero, hmem, Data.init_mem_zero hlen,
      BitVec.setWidth_ofNat_of_le_of_lt hle hlen]
  · rw [d.setWidth_mem_setWidth a hle, hmem]

end SumProgram

end CslibTests.WordRAM
