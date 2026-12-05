/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import Cslib.Computability.Machines.WordRAM.Execution

/-!
# Word-RAM tests

Exercises the syntactic `BitVec w` word-RAM operational semantics and metatheory: overflow faults,
out-of-bounds fetches, non-termination and fuel boundaries (`outOfFuel` vs. `fault`), zero-width
and zero-register edge cases, width-guarded left shifts, `WidthMono` vs. width-dependent programs,
running the same program under `Semantics.exact`, `Semantics.totalNat`, and modular wrap-around
semantics via `Semantics.Refines`, in-memory mutation with `HaltsState`, and a verified
array-summation loop program with an exact instruction count.
-/

namespace CslibTests.WordRAM

open Cslib.WordRAM

/-! ## Overflow, faults, fuel boundaries, zero registers, and word width -/

/-- Overflow faults (`8` and `5 + 5` at width `3`), running off the end of a program faults,
jumping out of bounds faults on step `2`, non-terminating loops and insufficient fuel return
`outOfFuel` (distinct from `fault`), `r = 0` machines behave consistently, width `0` accepts `0`
and rejects `1`, and `Instr.width` distinguishes word widths. -/
example :
    (run .exact 3 [.const (0 : Fin 1) 8, .halt 0] 5 .zero = .fault 1 ∧
      run .exact 3 [.const (0 : Fin 1) 7, .halt 0] 5 .zero = .halt 7#3 2) ∧
    run .exact 3 [.const (0 : Fin 1) 5, .bin .add 0 0 0, .halt 0] 5 .zero = .fault 2 ∧
    run .exact 8 [.const (0 : Fin 1) 5] 5 .zero = .fault 2 ∧
    run .exact 8 ([] : Program standardSignature 1) 5 .zero = .fault 1 ∧
    run .exact 8 ([.jump 5] : Program standardSignature 1) 5 .zero = .fault 2 ∧
    run .exact 8 ([.jump 0] : Program standardSignature 1) 5 .zero = .outOfFuel ∧
    (run .exact 8 [.halt (0 : Fin 1)] 0 .zero = .outOfFuel ∧
      run .exact 8 ([] : Program standardSignature 1) 0 .zero = .outOfFuel ∧
      run .exact 3 [.const (0 : Fin 1) 7, .halt 0] 1 .zero = .outOfFuel ∧
      run .exact 3 [.const (0 : Fin 1) 7, .halt 0] 2 .zero = .halt 7#3 2) ∧
    (run .exact 8 ([] : Program standardSignature 0) 5 .zero = .fault 1 ∧
      run .exact 8 ([.jump 5] : Program standardSignature 0) 5 .zero = .fault 2 ∧
      run .exact 8 ([.jump 0] : Program standardSignature 0) 5 .zero = .outOfFuel) ∧
    (run .exact 0 [.const (0 : Fin 1) 0, .halt 0] 5 .zero = .halt 0#0 2 ∧
      run .exact 0 [.const (0 : Fin 1) 1, .halt 0] 5 .zero = .fault 1 ∧
      run .exact 0 [.width (0 : Fin 1), .halt 0] 5 .zero = .halt 0#0 2) ∧
    (run .exact 4 [.width (0 : Fin 1), .halt 0] 5 .zero = .halt 4#4 2 ∧
      run .exact 5 [.width (0 : Fin 1), .halt 0] 5 .zero = .halt 5#5 2) := by
  decide

/-- Left shift faults on overflow without allocating huge integers (`1 <<< 2^30` at width `64`
faults immediately), `0 <<< y = 0` succeeds even at width `0`, and right shift handles huge
shift counts cleanly. -/
example :
    run .exact 4 [.const (0 : Fin 2) 4, .const 1 2, .bin .shiftLeft 0 0 1, .halt 0] 10 .zero =
      .fault 3 ∧
    run .exact 64
      [.const (0 : Fin 2) 1, .const 1 (2 ^ 30), .bin .shiftLeft 0 0 1, .halt 0] 10 .zero =
      .fault 3 ∧
    run .exact 64
      [.const (0 : Fin 2) 0, .const 1 (2 ^ 30), .bin .shiftLeft 0 0 1, .halt 0] 10 .zero =
      .halt 0#64 4 ∧
    run .exact 0
      [.const (0 : Fin 2) 0, .const 1 0, .bin .shiftLeft 0 0 1, .halt 0] 10 .zero =
      .halt 0#0 4 ∧
    run .exact 64
      [.const (0 : Fin 2) 1, .const 1 (2 ^ 30), .bin .shiftRight 0 0 1, .halt 0] 10 .zero =
      .halt 0#64 4 := by
  decide

/-- Out-of-bounds program counters fault via `step_of_length_le`, any reported `.fault` refutes
halting, and `.outOfFuel` witnesses `fuel` continuing steps via `run_eq_outOfFuel_iff`. -/
example (w : ℕ) (p : Program standardSignature 1) (s : State w 1) (h : p.length ≤ s.pc)
    (val : BitVec w) (n : ℕ) : ¬Halts .exact w p s val n :=
  (Faults.fault (step_of_length_le h)).not_halts

example (val : BitVec 3) (n : ℕ) :
    ¬Halts .exact 3 [.const (0 : Fin 1) 8, .halt 0] .zero val n :=
  (Faults.of_run (fuel := 5) (n := 1) (by decide)).not_halts

example : ∃ t, Runs .exact 8 ([.jump 0] : Program standardSignature 1) .zero t 5 :=
  run_eq_outOfFuel_iff.1 (by decide)

/-- Decidable equality on `Instr`, including `.alu` instructions. -/
example :
    (Instr.bin .add (0 : Fin 2) 0 1 = Instr.bin .add 0 0 1) ∧
    (Instr.bin .add (0 : Fin 2) 0 1 ≠ Instr.bin .sub 0 0 1) ∧
    (Instr.bin .add (0 : Fin 2) 0 1 ≠ Instr.bin .add 0 1 0) ∧
    (Instr.width (0 : Fin 2) ≠ Instr.halt 0) := by
  decide

/-! ## Instructions, memory round-trip, and `HaltsState` -/

/-- Exercises `load`, `store`, `copy`, `branch .eq` (both taken and fall-through), and memory
beyond `input.length` starting at `0#w`. -/
example :
    run .exact 8 [.load (1 : Fin 2) 0, .halt 1] 5 (.init [5#8, 6#8, 7#8] (by decide)) =
      .halt 3#8 2 ∧
    run .exact 8 [.const (0 : Fin 2) 4, .load 1 0, .halt 1] 5 (.init [5#8, 6#8, 7#8] (by decide)) =
      .halt 0#8 3 ∧
    run .exact 8
      [.const (0 : Fin 2) 10, .const 1 42, .store 0 1,
        .const 1 0, .load 1 0, .copy 0 1, .branch (.eq 0 1) 8, .halt 1, .halt 0]
      15 .zero = .halt 42#8 8 ∧
    run .exact 8
      [.const (0 : Fin 2) 1, .const 1 2, .branch (.eq 0 1) 4, .halt 0, .halt 1]
      10 .zero = .halt 1#8 4 := by
  decide

/-- Overwrite `mem[1#w]` in place with `mem[1#w] * mem[1#w]` and halt returning address `1#w`. -/
def squareFirstInPlace : Program standardSignature 2 :=
  [.const 0 1, .load 1 0, .bin .mul 1 1 1, .store 0 1, .halt 0]

/-- `squareFirstInPlace` is width-monotonic, whereas a program using `Instr.width` is not. -/
example : squareFirstInPlace.WidthMono .exact := by
  simp [squareFirstInPlace]

example : ¬Program.WidthMono ([.width (0 : Fin 1), .halt 0] : Program standardSignature 1) .exact :=
  by simp

/-- `runState` and `HaltsState` preserve final memory and lift unconditionally across word widths
and semantics without any `Data.Bounded` or `InputFits` premises. -/
example (w : ℕ) (hw : 8 ≤ w) :
    ∃ d : Data w 2,
      HaltsState .totalNat w squareFirstInPlace
        (.init [BitVec.ofNat w 7] (by
          simpa using (show 1 < 2 ^ 8 by decide).trans_le (Nat.pow_le_pow_right Nat.two_pos hw)))
        d (BitVec.ofNat w 1) 5 ∧
      d.mem (BitVec.ofNat w 1) = BitVec.ofNat w 49 ∧
      d.mem 0#w = BitVec.ofNat w 1 := by
  have hcheck :
      (match runState .exact 8 squareFirstInPlace 10 (.init [7#8] (by decide)) with
        | .halt d val steps => some (val, steps, d.mem 1#8, d.mem 0#8)
        | _ => none) = some (1#8, 5, 49#8, 1#8) := by
    decide
  cases h : runState .exact 8 squareFirstInPlace 10 (.init [7#8] (by decide)) with
  | halt d val steps =>
    rw [h] at hcheck
    obtain ⟨rfl, rfl, hmem1, hmem0⟩ :
        val = 1#8 ∧ steps = 5 ∧ d.mem 1#8 = 49#8 ∧ d.mem 0#8 = 1#8 := by
      simpa using hcheck
    have h8 : HaltsState .exact 8 squareFirstInPlace (.init [7#8] (by decide)) d 1#8 5 :=
      .of_runState h
    have hw_ex := h8.mono_width_init (by decide) (by simp [squareFirstInPlace]) hw
    have h7 : (7#8).setWidth w = BitVec.ofNat w 7 := setWidth_ofNat_of_lt (by decide) hw
    have h1 : (1#8).setWidth w = BitVec.ofNat w 1 := setWidth_ofNat_of_lt (by decide) hw
    have h49 : (49#8).setWidth w = BitVec.ofNat w 49 := setWidth_ofNat_of_lt (by decide) hw
    have h0 : (0#8).setWidth w = 0#w := setWidth_ofNat_of_lt (by decide) hw
    refine ⟨d.setWidth w, ?_, ?_, ?_⟩
    · simpa only [List.map_cons, List.map_nil, h7, h1] using
        hw_ex.of_refines Semantics.exact_refines_totalNat
    · rw [← h1, d.setWidth_mem_setWidth 1#8 hw, hmem1, h49]
    · rw [← h0, d.setWidth_mem_setWidth 0#8 hw, hmem0, h1]
  | fault _ | outOfFuel => simp [h] at hcheck

/-! ## Comparing `Semantics.exact`, `Semantics.totalNat`, and modular semantics -/

/-- Load the first two input words into registers `0` and `1` and apply binary operation `f`. -/
def applyBin (f : BinOp) : Program standardSignature 3 :=
  [.const 2 1, .load 0 2, .const 2 2, .load 1 2, .bin f 0 0 1, .halt 0]

/-- Exact subtraction faults on underflow and exact division/remainder fault on zero divisors,
whereas `Semantics.totalNat` uses truncated subtraction and Lean's `x / 0#w = 0#w`, `x % 0#w = x`.
All other binary operations agree. -/
example :
    run .exact 4 (applyBin .sub) 10 (.init [5#4, 3#4] (by decide)) = .halt 2#4 6 ∧
    run .exact 4 (applyBin .sub) 10 (.init [3#4, 5#4] (by decide)) = .fault 5 ∧
    run .totalNat 4 (applyBin .sub) 10 (.init [3#4, 5#4] (by decide)) = .halt 0#4 6 ∧
    run .exact 4 (applyBin .div) 10 (.init [7#4, 2#4] (by decide)) = .halt 3#4 6 ∧
    run .exact 4 (applyBin .div) 10 (.init [7#4, 0#4] (by decide)) = .fault 5 ∧
    run .exact 4 (applyBin .mod) 10 (.init [7#4, 0#4] (by decide)) = .fault 5 ∧
    run .totalNat 4 (applyBin .div) 10 (.init [7#4, 0#4] (by decide)) = .halt 0#4 6 ∧
    run .totalNat 4 (applyBin .mod) 10 (.init [7#4, 0#4] (by decide)) = .halt 7#4 6 ∧
    run .exact 4 (applyBin .mul) 10 (.init [3#4, 4#4] (by decide)) = .halt 12#4 6 ∧
    run .exact 4 (applyBin .and) 10 (.init [6#4, 3#4] (by decide)) = .halt 2#4 6 ∧
    run .exact 4 (applyBin .or) 10 (.init [6#4, 3#4] (by decide)) = .halt 7#4 6 ∧
    run .exact 4 (applyBin .xor) 10 (.init [6#4, 3#4] (by decide)) = .halt 5#4 6 ∧
    run .exact 4 (applyBin .shiftLeft) 10 (.init [3#4, 2#4] (by decide)) = .halt 12#4 6 ∧
    run .exact 4 (applyBin .shiftRight) 10 (.init [13#4, 2#4] (by decide)) = .halt 3#4 6 := by
  decide

/-- Any execution of `applyBin .sub` under `Semantics.exact` lifts to `Semantics.totalNat` via
`Halts.of_refines`, and to every larger word width `w ≥ 4` via `Halts.mono_width_init`. -/
example (w : ℕ) (hw : 4 ≤ w) :
    Halts .totalNat w (applyBin .sub)
      (.init [BitVec.ofNat w 5, BitVec.ofNat w 3] (by
        simpa using (show 2 < 2 ^ 4 by decide).trans_le (Nat.pow_le_pow_right Nat.two_pos hw)))
      (BitVec.ofNat w 2) 6 := by
  have hex : Halts .exact 4 (applyBin .sub) (.init [5#4, 3#4] (by decide)) 2#4 6 :=
    .of_run (fuel := 10) (by decide)
  have hlift := (hex.mono_width_init (by decide) (by simp [applyBin]) hw).of_refines
    Semantics.exact_refines_totalNat
  have h5 : (5#4).setWidth w = BitVec.ofNat w 5 := setWidth_ofNat_of_lt (by decide) hw
  have h3 : (3#4).setWidth w = BitVec.ofNat w 3 := setWidth_ofNat_of_lt (by decide) hw
  have h2 : (2#4).setWidth w = BitVec.ofNat w 2 := setWidth_ofNat_of_lt (by decide) hw
  simpa only [List.map_cons, List.map_nil, h5, h3, h2] using hlift

/-- Modular wrap-around (`mod 2 ^ w`) semantics on `standardSignature`: addition, subtraction,
multiplication, and left shift are native `BitVec w` operations, while division and remainder by
`0#w` fault. -/
def modularSemantics : Semantics standardSignature where
  interp w
    | .bin .add, args => some (args 0 + args 1)
    | .bin .sub, args => some (args 0 - args 1)
    | .bin .mul, args => some (args 0 * args 1)
    | .bin .div, args => if args 1 = 0#w then none else some (args 0 / args 1)
    | .bin .mod, args => if args 1 = 0#w then none else some (args 0 % args 1)
    | .bin .and, args => some (args 0 &&& args 1)
    | .bin .or, args => some (args 0 ||| args 1)
    | .bin .xor, args => some (args 0 ^^^ args 1)
    | .bin .shiftLeft, args => some (args 0 <<< args 1)
    | .bin .shiftRight, args => some (args 0 >>> args 1)
    | .width, _ => some (BitVec.ofNat w w)

/-- Overflow-free executions under `Semantics.exact` refine `modularSemantics` unconditionally. -/
theorem exact_refines_modular : Semantics.exact.Refines modularSemantics := by
  intro w f args val h
  cases f with
  | width => exact h
  | bin b =>
    cases b with
    | add | sub | mul =>
      simp only [Semantics.exact_interp_bin, BinOp.evalExact] at h
      split at h
      · exact h
      · cases h
    | shiftLeft =>
      simp only [Semantics.exact_interp_bin, BinOp.evalExact_shiftLeft] at h
      obtain ⟨_, rfl⟩ := shiftLeftChecked_eq_some_iff.1 h
      rfl
    | div | mod | and | or | xor | shiftRight =>
      exact h

/-- Lifting an execution of `applyBin .sub` from `Semantics.exact` to `modularSemantics`. -/
example : Halts modularSemantics 4 (applyBin .sub) (.init [5#4, 3#4] (by decide)) 2#4 6 :=
  (Halts.of_run (fuel := 10) (by decide) : Halts .exact 4 _ _ _ _).of_refines exact_refines_modular

/-! ## Syntactic addressing boundary witness -/

/-- Every halting output is syntactically a `w`-bit word (`val.toNat < 2 ^ w`), and `Data.init`
enforces the exact addressing upper bound `input.length < 2 ^ w`: at width `2`, length `3` is
admitted while length `4` is rejected statically. -/
example :
    ([0#2, 0#2, 0#2].length < 2 ^ 2) ∧ ¬([0#2, 0#2, 0#2, 0#2].length < 2 ^ 2) := by
  decide

/-! ## Verified loop program: summing an input list -/

section SumProgram

/-- Register `0`: input length `n`. -/
abbrev rLen : Fin 5 := 0
/-- Register `1`: constant `1`. -/
abbrev rOne : Fin 5 := 1
/-- Register `2`: number of elements summed so far. -/
abbrev rIdx : Fin 5 := 2
/-- Register `3`: running sum. -/
abbrev rAcc : Fin 5 := 3
/-- Register `4`: scratch register holding the loaded word. -/
abbrev rVal : Fin 5 := 4

/-- Sum the input words `mem[1#w], …, mem[mem[0#w]]` in `5 * n + 4` instructions. -/
def sumProgram : Program standardSignature 5 :=
  [ .load rLen rIdx,
    .const rOne 1,
    .branch (.lt rIdx rLen) 4,
    .halt rAcc,
    .bin .add rIdx rIdx rOne,
    .load rVal rIdx,
    .bin .add rAcc rAcc rVal,
    .jump 2 ]

/-- Concrete executions of `sumProgram`: empty, singleton, multi-element, the tight addressing
boundary `n = 2 ^ 2 - 1 = 3` at `w = 2`, faulting at step `2` when `w = 0`, and overflowing on
`[5#3, 5#3]` at width `3` (while succeeding at width `4`). -/
example :
    run .exact 4 sumProgram 50 .zero = .halt 0#4 4 ∧
    run .exact 4 sumProgram 50 (.init [5#4] (by decide)) = .halt 5#4 9 ∧
    run .exact 4 sumProgram 50 (.init [2#4, 3#4, 7#4] (by decide)) = .halt 12#4 19 ∧
    run .exact 2 sumProgram 50 (.init [0#2, 0#2, 0#2] (by decide)) = .halt 0#2 19 ∧
    run .exact 0 sumProgram 50 .zero = .fault 2 ∧
    (run .exact 3 sumProgram 50 (.init [5#3, 5#3] (by decide)) = .fault 11 ∧
      run .exact 4 sumProgram 50 (.init [5#4, 5#4] (by decide)) = .halt 10#4 14) := by
  decide

/-- Loop invariant for `sumProgram`: from `pc = 2` with `k ≤ input.length` elements already
accumulated, `sumProgram` halts with `BitVec.ofNat w (input.map BitVec.toNat).sum` in
`5 * (input.length - k) + 2` instructions. -/
private theorem sumProgram_loop {w : ℕ} {input : List (BitVec w)}
    (hlen : input.length < 2 ^ w) (hsum : (input.map BitVec.toNat).sum < 2 ^ w) :
    ∀ {k : ℕ} (hk : k ≤ input.length) (x : Data w 5),
      x.regs rLen = BitVec.ofNat w input.length →
      x.regs rOne = BitVec.ofNat w 1 →
      x.regs rIdx = BitVec.ofNat w k →
      x.regs rAcc = BitVec.ofNat w ((input.take k).map BitVec.toNat).sum →
      (∀ i (hi : i < input.length), x.mem (BitVec.ofNat w (i + 1)) = input[i]) →
      Halts .exact w sumProgram ⟨2, x⟩ (BitVec.ofNat w (input.map BitVec.toNat).sum)
        (5 * (input.length - k) + 2) := by
  intro k
  induction hrem : input.length - k generalizing k with
  | zero =>
    intro hk x hRlen _ hRidx hRacc _
    have hkeq : k = input.length := by omega
    subst hkeq
    have hstep2 : Next .exact w sumProgram ⟨2, x⟩ ⟨3, x⟩ :=
      .of_branch_neg rfl (by simp [hRidx, hRlen])
    have hstep3 : step .exact w sumProgram ⟨3, x⟩ =
        .halt x (BitVec.ofNat w (input.map BitVec.toNat).sum) := by
      rw [step_halt rfl, hRacc, List.take_length]
    exact (Halts.halt hstep3).head hstep2
  | succ m ih =>
    intro hk x hRlen hRone hRidx hRacc hmem
    have hlt : k < input.length := by omega
    have h1lt : 1 < 2 ^ w := by omega
    have hklt : k < 2 ^ w := by omega
    have hk1lt : k + 1 < 2 ^ w := by omega
    have hcond : (Cond.lt rIdx rLen).Holds x := by
      simp only [Cond.holds_lt, hRidx, hRlen, BitVec.lt_def, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hklt, Nat.mod_eq_of_lt hlen]
      exact hlt
    have hstep2 : Next .exact w sumProgram ⟨2, x⟩ ⟨4, x⟩ := .of_branch_pos rfl hcond
    have hk1_ov : (BitVec.ofNat w k).toNat + (BitVec.ofNat w 1).toNat < 2 ^ w := by
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hklt, Nat.mod_eq_of_lt h1lt]
      exact hk1lt
    have hk1_eq : BitVec.ofNat w k + BitVec.ofNat w 1 = BitVec.ofNat w (k + 1) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, Nat.add_mod]
    let x1 := x.setReg rIdx (BitVec.ofNat w (k + 1))
    have hstep4 : Next .exact w sumProgram ⟨4, x⟩ ⟨5, x1⟩ :=
      .of_alu rfl (by
        simp only [Semantics.exact_interp_bin, BinOp.evalExact_add, Function.comp_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, hRidx, hRone, hk1_ov, ↓reduceIte, hk1_eq])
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
    have hpref_lt : ((input.take k).map BitVec.toNat).sum < 2 ^ w := by omega
    have hacc_ov :
        (BitVec.ofNat w ((input.take k).map BitVec.toNat).sum).toNat + input[k].toNat < 2 ^ w := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpref_lt]
      exact hacc_lt
    have hacc_eq :
        BitVec.ofNat w ((input.take k).map BitVec.toNat).sum + input[k] =
          BitVec.ofNat w (((input.take k).map BitVec.toNat).sum + input[k].toNat) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, Nat.add_mod]
    let x3 := x2.setReg rAcc
      (BitVec.ofNat w (((input.take k).map BitVec.toNat).sum + input[k].toNat))
    have hstep6 : Next .exact w sumProgram ⟨6, x2⟩ ⟨7, x3⟩ :=
      .of_alu rfl (by
        have hrAcc2 : x2.regs rAcc = BitVec.ofNat w ((input.take k).map BitVec.toNat).sum := by
          grind
        have hrVal2 : x2.regs rVal = input[k] := by grind
        simp only [Semantics.exact_interp_bin, BinOp.evalExact_add, Function.comp_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, hrAcc2, hrVal2, hacc_ov, ↓reduceIte, hacc_eq])
    have hstep7 : Next .exact w sumProgram ⟨7, x3⟩ ⟨2, x3⟩ := .of_jump rfl
    have hrest : Halts .exact w sumProgram ⟨2, x3⟩
        (BitVec.ofNat w (input.map BitVec.toNat).sum) (5 * m + 2) :=
      ih (k := k + 1) (by omega) (by omega) x3
        (by grind) (by grind) (by grind)
        (by simp only [x3, Data.setReg_regs_self, htake]) hmem
    have hcount : 5 * m + 2 + 1 + 1 + 1 + 1 + 1 = 5 * (m + 1) + 2 := by omega
    rw [← hcount]
    exact hrest.head hstep7 |>.head hstep6 |>.head hstep5 |>.head hstep4 |>.head hstep2

/-- For every input word list whose length and sum fit in `w ≥ 1` bits, `sumProgram` halts with
`BitVec.ofNat w (input.map BitVec.toNat).sum` in exactly `5 * input.length + 4` instructions under
`Semantics.exact`. -/
theorem sumProgram_halts {w : ℕ} {input : List (BitVec w)} (hw : w ≠ 0)
    (hlen : input.length < 2 ^ w) (hsum : (input.map BitVec.toNat).sum < 2 ^ w) :
    Halts .exact w sumProgram (.init input hlen)
      (BitVec.ofNat w (input.map BitVec.toNat).sum) (5 * input.length + 4) := by
  let x0 : Data w 5 := Data.init input hlen
  let x1 := x0.setReg rLen (BitVec.ofNat w input.length)
  have hstep0 : Next .exact w sumProgram ⟨0, x0⟩ ⟨1, x1⟩ := .of_load rfl
  let x2 := x1.setReg rOne (BitVec.ofNat w 1)
  have h1lt : 1 < 2 ^ w := Nat.one_lt_two_pow hw
  have hstep1 : Next .exact w sumProgram ⟨1, x1⟩ ⟨2, x2⟩ := .of_const rfl h1lt
  have hloop : Halts .exact w sumProgram ⟨2, x2⟩
      (BitVec.ofNat w (input.map BitVec.toNat).sum) (5 * (input.length - 0) + 2) :=
    sumProgram_loop hlen hsum (Nat.zero_le _) x2
      (by grind) (by grind) (by grind) (by grind)
      (fun i hi => by
        simp only [x2, x1, x0, Data.setReg_mem]
        exact Data.init_mem_ofNat_succ_of_lt hlen hi)
  have hcount : 5 * (input.length - 0) + 2 + 1 + 1 = 5 * input.length + 4 := by omega
  rw [← hcount]
  exact hloop.head hstep1 |>.head hstep0

/-- `sumProgram_halts` transfers unconditionally to `Semantics.totalNat` via `Halts.of_refines`,
and `Halts.unique` confirms no other output or step count is possible. -/
example {w : ℕ} {input : List (BitVec w)} (hw : w ≠ 0)
    (hlen : input.length < 2 ^ w) (hsum : (input.map BitVec.toNat).sum < 2 ^ w) :
    Halts .totalNat w sumProgram (.init input hlen)
      (BitVec.ofNat w (input.map BitVec.toNat).sum) (5 * input.length + 4) :=
  (sumProgram_halts hw hlen hsum).of_refines Semantics.exact_refines_totalNat

example {w : ℕ} {val : BitVec w} {n : ℕ} {input : List (BitVec w)} (hw : w ≠ 0)
    (hlen : input.length < 2 ^ w) (hsum : (input.map BitVec.toNat).sum < 2 ^ w)
    (h : Halts .exact w sumProgram (.init input hlen) val n) :
    val = BitVec.ofNat w (input.map BitVec.toNat).sum ∧ n = 5 * input.length + 4 :=
  h.unique (sumProgram_halts hw hlen hsum)

end SumProgram

end CslibTests.WordRAM
