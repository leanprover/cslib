/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import Cslib.Computability.Machines.WordRAM.Execution

/-!
# Word-RAM tests

Exercises the word-RAM operational semantics and metatheory: overflow faults, out-of-bounds fetches,
non-termination and fuel boundaries (`outOfFuel` vs. `fault`), zero-width and zero-register edge
cases, width-guarded left shifts, `WidthMono` vs. width-dependent programs, running the same
program under `Semantics.exact`, `Semantics.totalNat`, and modular wrap-around semantics via
`Semantics.Refines`, the `InputFits` trust boundary, in-memory mutation with `HaltsState`, and a
verified array-summation loop program with an exact instruction count.
-/

namespace CslibTests.WordRAM

open Cslib.WordRAM

/-! ## Overflow, faults, fuel boundaries, zero registers, and word width -/

/-- Overflow faults (`8` and `5 + 5` at width `3`), running off the end of a program faults,
jumping out of bounds faults on step `2`, non-terminating loops and insufficient fuel return
`outOfFuel` (distinct from `fault`), `r = 0` machines behave consistently, width `0` accepts `0`
and rejects `1`, and `Instr.width` distinguishes word widths. -/
example :
    (run .exact 3 [.const (0 : Fin 1) 8, .halt 0] 5 (.init []) = .fault 1 ∧
      run .exact 3 [.const (0 : Fin 1) 7, .halt 0] 5 (.init []) = .halt 7 2) ∧
    run .exact 3 [.const (0 : Fin 1) 5, .bin .add 0 0 0, .halt 0] 5 (.init []) = .fault 2 ∧
    run .exact 8 [.const (0 : Fin 1) 5] 5 (.init []) = .fault 2 ∧
    run .exact 8 ([] : Program standardSignature 1) 5 (.init []) = .fault 1 ∧
    run .exact 8 ([.jump 5] : Program standardSignature 1) 5 (.init []) = .fault 2 ∧
    run .exact 8 ([.jump 0] : Program standardSignature 1) 5 (.init []) = .outOfFuel ∧
    (run .exact 8 [.halt (0 : Fin 1)] 0 (.init []) = .outOfFuel ∧
      run .exact 8 ([] : Program standardSignature 1) 0 (.init []) = .outOfFuel ∧
      run .exact 3 [.const (0 : Fin 1) 7, .halt 0] 1 (.init []) = .outOfFuel ∧
      run .exact 3 [.const (0 : Fin 1) 7, .halt 0] 2 (.init []) = .halt 7 2) ∧
    (run .exact 8 ([] : Program standardSignature 0) 5 (.init []) = .fault 1 ∧
      run .exact 8 ([.jump 5] : Program standardSignature 0) 5 (.init []) = .fault 2 ∧
      run .exact 8 ([.jump 0] : Program standardSignature 0) 5 (.init []) = .outOfFuel) ∧
    (run .exact 0 [.const (0 : Fin 1) 0, .halt 0] 5 (.init []) = .halt 0 2 ∧
      run .exact 0 [.const (0 : Fin 1) 1, .halt 0] 5 (.init []) = .fault 1 ∧
      run .exact 0 [.width (0 : Fin 1), .halt 0] 5 (.init []) = .halt 0 2) ∧
    (run .exact 4 [.width (0 : Fin 1), .halt 0] 5 (.init []) = .halt 4 2 ∧
      run .exact 5 [.width (0 : Fin 1), .halt 0] 5 (.init []) = .halt 5 2) := by
  decide

/-- Left shift faults on overflow without allocating huge integers (`1 <<< 2^30` at width `64`
faults immediately), `0 <<< y = 0` succeeds even at width `0`, and right shift handles huge
shift counts cleanly. -/
example :
    run .exact 4 [.const (0 : Fin 2) 4, .const 1 2, .bin .shiftLeft 0 0 1, .halt 0] 10 (.init []) =
      .fault 3 ∧
    run .exact 64
      [.const (0 : Fin 2) 1, .const 1 (2 ^ 30), .bin .shiftLeft 0 0 1, .halt 0] 10 (.init []) =
      .fault 3 ∧
    run .exact 64
      [.const (0 : Fin 2) 0, .const 1 (2 ^ 30), .bin .shiftLeft 0 0 1, .halt 0] 10 (.init []) =
      .halt 0 4 ∧
    run .exact 0
      [.const (0 : Fin 2) 0, .const 1 0, .bin .shiftLeft 0 0 1, .halt 0] 10 (.init []) =
      .halt 0 4 ∧
    run .exact 64
      [.const (0 : Fin 2) 1, .const 1 (2 ^ 30), .bin .shiftRight 0 0 1, .halt 0] 10 (.init []) =
      .halt 0 4 := by
  decide

/-- Out-of-bounds program counters fault via `step_of_length_le`, any reported `.fault` refutes
halting, and `.outOfFuel` witnesses `fuel` continuing steps via `run_eq_outOfFuel_iff`. -/
example (w : ℕ) (p : Program standardSignature 1) (s : State 1) (h : p.length ≤ s.pc) (val n : ℕ) :
    ¬Halts .exact w p s val n :=
  (Faults.fault (step_of_length_le h)).not_halts

example (val n : ℕ) :
    ¬Halts .exact 3 [.const (0 : Fin 1) 8, .halt 0] (.init []) val n :=
  (Faults.of_run (fuel := 5) (n := 1) (by decide)).not_halts

example : ∃ t, Runs .exact 8 ([.jump 0] : Program standardSignature 1) (.init []) t 5 :=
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
beyond `input.length` starting at `0`. -/
example :
    run .exact 8 [.load (1 : Fin 2) 0, .halt 1] 5 (.init [5, 6, 7]) = .halt 3 2 ∧
    run .exact 8 [.const (0 : Fin 2) 4, .load 1 0, .halt 1] 5 (.init [5, 6, 7]) = .halt 0 3 ∧
    run .exact 8
      [.const (0 : Fin 2) 10, .const 1 42, .store 0 1,
        .const 1 0, .load 1 0, .copy 0 1, .branch (.eq 0 1) 8, .halt 1, .halt 0]
      15 (.init []) = .halt 42 8 ∧
    run .exact 8
      [.const (0 : Fin 2) 1, .const 1 2, .branch (.eq 0 1) 4, .halt 0, .halt 1]
      10 (.init []) = .halt 1 4 := by
  decide

/-- Overwrite `mem[1]` in place with `mem[1] * mem[1]` and halt returning address `1`. -/
def squareFirstInPlace : Program standardSignature 2 :=
  [.const 0 1, .load 1 0, .bin .mul 1 1 1, .store 0 1, .halt 0]

/-- `squareFirstInPlace` is width-monotonic, whereas a program using `Instr.width` is not. -/
example : squareFirstInPlace.WidthMono .exact := by
  simp [squareFirstInPlace]

example : ¬Program.WidthMono ([.width (0 : Fin 1), .halt 0] : Program standardSignature 1) .exact :=
  by simp

/-- `runState` and `HaltsState` preserve final memory and lift across word widths and semantics. -/
example (w : ℕ) (hw : 8 ≤ w) :
    ∃ d, HaltsState .totalNat w squareFirstInPlace (.init [7]) d 1 5 ∧
      d.mem 1 = 49 ∧ d.mem 0 = 1 ∧ d.Bounded w := by
  have hcheck :
      (match runState .exact 8 squareFirstInPlace 10 (.init [7]) with
        | .halt d val steps => some (val, steps, d.mem 1, d.mem 0)
        | _ => none) = some (1, 5, 49, 1) := by
    decide
  cases h : runState .exact 8 squareFirstInPlace 10 (.init [7]) with
  | halt d val steps =>
    rw [h] at hcheck
    obtain ⟨rfl, rfl, hmem1, hmem0⟩ : val = 1 ∧ steps = 5 ∧ d.mem 1 = 49 ∧ d.mem 0 = 1 := by
      simpa using hcheck
    have h8 : HaltsState .exact 8 squareFirstInPlace (.init [7]) d 1 5 := .of_runState h
    have hi : InputFits 8 [7] := by decide
    have hw_ex : HaltsState .exact w squareFirstInPlace (.init [7]) d 1 5 :=
      h8.mono_width_init (by simp [squareFirstInPlace]) hi hw
    exact ⟨d, hw_ex.of_refines_init Semantics.exact_refines_totalNat (hi.mono hw), hmem1, hmem0,
      (hw_ex.bounded_init (hi.mono hw)).1⟩
  | fault _ | outOfFuel => simp [h] at hcheck

/-! ## Comparing `Semantics.exact`, `Semantics.totalNat`, and modular semantics -/

/-- Load the first two input words into registers `0` and `1` and apply binary operation `f`. -/
def applyBin (f : BinOp) : Program standardSignature 3 :=
  [.const 2 1, .load 0 2, .const 2 2, .load 1 2, .bin f 0 0 1, .halt 0]

/-- Exact subtraction faults on underflow and exact division/remainder fault on zero divisors,
whereas `Semantics.totalNat` uses truncated subtraction and Lean's `x / 0 = 0`, `x % 0 = x`. All
other binary operations agree. -/
example :
    run .exact 4 (applyBin .sub) 10 (.init [5, 3]) = .halt 2 6 ∧
    run .exact 4 (applyBin .sub) 10 (.init [3, 5]) = .fault 5 ∧
    run .totalNat 4 (applyBin .sub) 10 (.init [3, 5]) = .halt 0 6 ∧
    run .exact 4 (applyBin .div) 10 (.init [7, 2]) = .halt 3 6 ∧
    run .exact 4 (applyBin .div) 10 (.init [7, 0]) = .fault 5 ∧
    run .exact 4 (applyBin .mod) 10 (.init [7, 0]) = .fault 5 ∧
    run .totalNat 4 (applyBin .div) 10 (.init [7, 0]) = .halt 0 6 ∧
    run .totalNat 4 (applyBin .mod) 10 (.init [7, 0]) = .halt 7 6 ∧
    run .exact 4 (applyBin .mul) 10 (.init [3, 4]) = .halt 12 6 ∧
    run .exact 4 (applyBin .and) 10 (.init [6, 3]) = .halt 2 6 ∧
    run .exact 4 (applyBin .or) 10 (.init [6, 3]) = .halt 7 6 ∧
    run .exact 4 (applyBin .xor) 10 (.init [6, 3]) = .halt 5 6 ∧
    run .exact 4 (applyBin .shiftLeft) 10 (.init [3, 2]) = .halt 12 6 ∧
    run .exact 4 (applyBin .shiftRight) 10 (.init [13, 2]) = .halt 3 6 := by
  decide

/-- Any execution of `applyBin .sub` under `Semantics.exact` lifts to `Semantics.totalNat` via
`Halts.of_refines_init`, and to every larger word width `w ≥ 4` via `Halts.mono_width_init`. -/
example (w : ℕ) (hw : 4 ≤ w) :
    Halts .totalNat w (applyBin .sub) (.init [5, 3]) 2 6 :=
  have hi : InputFits 4 [5, 3] := by decide
  have hex : Halts .exact 4 (applyBin .sub) (.init [5, 3]) 2 6 :=
    .of_run (fuel := 10) (by decide)
  (hex.mono_width_init (by simp [applyBin]) hi hw).of_refines_init Semantics.exact_refines_totalNat
    (hi.mono hw)

/-- Modular wrap-around (`mod 2 ^ w`) semantics on `standardSignature`: addition, subtraction,
multiplication, and left shift wrap modulo `2 ^ w`, while division and remainder by zero fault. -/
def modularSemantics : Semantics standardSignature where
  interp w
    | .bin .add, args => some ((args 0 + args 1) % 2 ^ w)
    | .bin .sub, args => some ((args 0 + 2 ^ w - args 1) % 2 ^ w)
    | .bin .mul, args => some ((args 0 * args 1) % 2 ^ w)
    | .bin .div, args => if args 1 = 0 then none else some (args 0 / args 1)
    | .bin .mod, args => if args 1 = 0 then none else some (args 0 % args 1)
    | .bin .and, args => some (args 0 &&& args 1)
    | .bin .or, args => some (args 0 ||| args 1)
    | .bin .xor, args => some (args 0 ^^^ args 1)
    | .bin .shiftLeft, args => some ((args 0 <<< args 1) % 2 ^ w)
    | .bin .shiftRight, args => some (args 0 >>> args 1)
    | .width, _ => some w

/-- Overflow-free executions under `Semantics.exact` refine `modularSemantics`, because
`Semantics.Refines` guards on fitting inputs and fitting outputs. -/
theorem exact_refines_modular : Semantics.exact.Refines modularSemantics := by
  intro w f args val _ h hv
  cases f with
  | width => exact h
  | bin b =>
    cases b with
    | add =>
      simp only [Semantics.exact_interp_bin, BinOp.evalExact_add, Option.some.injEq] at h
      subst h
      simp [modularSemantics, Nat.mod_eq_of_lt hv]
    | sub =>
      simp only [Semantics.exact_interp_bin, BinOp.evalExact_sub] at h
      split at h
      · next hle =>
        cases h
        have heq : (args 0 + 2 ^ w - args 1) % 2 ^ w = args 0 - args 1 := by
          rw [Nat.sub_add_comm hle, Nat.add_mod_right, Nat.mod_eq_of_lt hv]
        simp [modularSemantics, heq]
      · cases h
    | mul =>
      simp only [Semantics.exact_interp_bin, BinOp.evalExact_mul, Option.some.injEq] at h
      subst h
      simp [modularSemantics, Nat.mod_eq_of_lt hv]
    | shiftLeft =>
      simp only [Semantics.exact_interp_bin, BinOp.evalExact_shiftLeft] at h
      obtain ⟨rfl, _⟩ := shiftLeftChecked_eq_some_and_fits_iff.1 ⟨h, hv⟩
      simp [modularSemantics, Nat.mod_eq_of_lt hv]
    | div | mod | and | or | xor | shiftRight =>
      exact h

/-- Lifting an execution of `applyBin .sub` from `Semantics.exact` to `modularSemantics`. -/
example : Halts modularSemantics 4 (applyBin .sub) (.init [5, 3]) 2 6 :=
  (Halts.of_run (fuel := 10) (by decide) : Halts .exact 4 _ _ _ _).of_refines_init
    exact_refines_modular (by decide)

/-! ## Trust-boundary witness: why callers must require `InputFits` -/

/-- Without `InputFits w input`, `load` and `halt` do not re-check `Fits w`, so an unfitting input
word (`100` at width `2`) passes through unchecked. At the exact upper boundary `n = 2 ^ w - 1`,
`InputFits 2 [0, 0, 0]` holds while `InputFits 2 [0, 0, 0, 0]` fails. -/
example :
    ¬InputFits 2 [100] ∧
    run .exact 2 [.const (0 : Fin 2) 1, .load 1 0, .halt 1] 5 (.init [100]) = .halt 100 3 ∧
    InputFits 2 [0, 0, 0] ∧
    ¬InputFits 2 [0, 0, 0, 0] := by
  decide

example {w : ℕ} {p : Program standardSignature 2} {input : List ℕ} {val n : ℕ}
    (h : Halts .exact w p (.init input) val n) (hi : InputFits w input) : Fits w val :=
  h.fits_init hi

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

/-- Sum the input words `mem[1], …, mem[mem[0]]` in `5 * n + 4` instructions. -/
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
`[5, 5]` at width `3` even though `InputFits 3 [5, 5]` holds. -/
example :
    run .exact 4 sumProgram 50 (.init []) = .halt 0 4 ∧
    run .exact 4 sumProgram 50 (.init [5]) = .halt 5 9 ∧
    run .exact 4 sumProgram 50 (.init [2, 3, 7]) = .halt 12 19 ∧
    run .exact 2 sumProgram 50 (.init [0, 0, 0]) = .halt 0 19 ∧
    run .exact 0 sumProgram 50 (.init []) = .fault 2 ∧
    (InputFits 3 [5, 5] ∧
      run .exact 3 sumProgram 50 (.init [5, 5]) = .fault 11 ∧
      run .exact 4 sumProgram 50 (.init [5, 5]) = .halt 10 14) := by
  decide

/-- Loop invariant for `sumProgram`: from `pc = 2` with `k ≤ input.length` elements already
accumulated, `sumProgram` halts with `input.sum` in `5 * (input.length - k) + 2` instructions. -/
private theorem sumProgram_loop {w : ℕ} {input : List ℕ}
    (hlen : Fits w input.length) (hsum : Fits w input.sum) :
    ∀ {k : ℕ} (hk : k ≤ input.length) (x : Data 5),
      x.regs rLen = input.length →
      x.regs rOne = 1 →
      x.regs rIdx = k →
      x.regs rAcc = (input.take k).sum →
      (∀ i (hi : i < input.length), x.mem (i + 1) = input[i]) →
      Halts .exact w sumProgram ⟨2, x⟩ input.sum (5 * (input.length - k) + 2) := by
  intro k
  induction hrem : input.length - k generalizing k with
  | zero =>
    intro hk x hRlen _ hRidx hRacc _
    have hkeq : k = input.length := by omega
    subst hkeq
    have hstep2 : Next .exact w sumProgram ⟨2, x⟩ ⟨3, x⟩ :=
      .of_branch_neg rfl (by simp [hRidx, hRlen])
    have hstep3 : step .exact w sumProgram ⟨3, x⟩ = .halt x input.sum := by
      rw [step_halt rfl, hRacc, List.take_length]
    exact (Halts.halt hstep3).head hstep2
  | succ m ih =>
    intro hk x hRlen hRone hRidx hRacc hmem
    have hlt : k < input.length := by omega
    have hstep2 : Next .exact w sumProgram ⟨2, x⟩ ⟨4, x⟩ :=
      .of_branch_pos rfl (by simp [hRidx, hRlen, hlt])
    have hk1_fits : Fits w (k + 1) := hlen.of_le (by omega)
    let x1 := x.setReg rIdx (k + 1)
    have hstep4 : Next .exact w sumProgram ⟨4, x⟩ ⟨5, x1⟩ :=
      .of_alu rfl (by simp [hRidx, hRone]) hk1_fits
    let x2 := x1.setReg rVal input[k]
    have hstep5 : Next .exact w sumProgram ⟨5, x1⟩ ⟨6, x2⟩ := by
      have hload : x1.mem (x1.regs rIdx) = input[k] := by
        simpa [x1] using hmem k hlt
      dsimp only [x2]
      rw [← hload]
      exact .of_load rfl
    have htake : (input.take (k + 1)).sum = (input.take k).sum + input[k] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some,
        List.sum_append, List.sum_singleton]
    have hacc_fits : Fits w ((input.take k).sum + input[k]) := by
      refine hsum.of_le ?_
      rw [← htake]
      conv_rhs => rw [← List.take_append_drop (k + 1) input, List.sum_append]
      exact Nat.le_add_right _ _
    let x3 := x2.setReg rAcc ((input.take k).sum + input[k])
    have hstep6 : Next .exact w sumProgram ⟨6, x2⟩ ⟨7, x3⟩ :=
      .of_alu rfl (by simp [x2, x1, rAcc, rVal, rIdx, hRacc]) hacc_fits
    have hstep7 : Next .exact w sumProgram ⟨7, x3⟩ ⟨2, x3⟩ := .of_jump rfl
    have hrest : Halts .exact w sumProgram ⟨2, x3⟩ input.sum (5 * m + 2) :=
      ih (k := k + 1) (by omega) (by omega) x3
        (by grind) (by grind) (by grind) (by simp [x3, htake]) hmem
    have hcount : 5 * m + 2 + 1 + 1 + 1 + 1 + 1 = 5 * (m + 1) + 2 := by omega
    rw [← hcount]
    exact hrest.head hstep7 |>.head hstep6 |>.head hstep5 |>.head hstep4 |>.head hstep2

/-- For every input list whose length and sum fit in `w ≥ 1` bits, `sumProgram` halts with
`input.sum` in exactly `5 * input.length + 4` instructions under `Semantics.exact`. -/
theorem sumProgram_halts {w : ℕ} {input : List ℕ} (hw : w ≠ 0)
    (hlen : Fits w input.length) (hsum : Fits w input.sum) :
    Halts .exact w sumProgram (.init input) input.sum (5 * input.length + 4) := by
  let x0 : Data 5 := Data.init input
  let x1 := x0.setReg rLen input.length
  have hstep0 : Next .exact w sumProgram ⟨0, x0⟩ ⟨1, x1⟩ := .of_load rfl
  let x2 := x1.setReg rOne 1
  have hstep1 : Next .exact w sumProgram ⟨1, x1⟩ ⟨2, x2⟩ :=
    .of_const rfl (fits_one_iff.2 hw)
  have hloop : Halts .exact w sumProgram ⟨2, x2⟩ input.sum (5 * (input.length - 0) + 2) :=
    sumProgram_loop hlen hsum (Nat.zero_le _) x2
      (by grind) (by grind) (by grind) (by grind)
      (fun i hi => by simp [x2, x1, x0, hi])
  have hcount : 5 * (input.length - 0) + 2 + 1 + 1 = 5 * input.length + 4 := by omega
  rw [← hcount]
  exact hloop.head hstep1 |>.head hstep0

/-- `sumProgram_halts` transfers immediately to `Semantics.totalNat` via `Halts.of_refines_init`,
and `Halts.unique` confirms no other output or step count is possible. -/
example {w : ℕ} {input : List ℕ} (hw : w ≠ 0)
    (hlen : Fits w input.length) (hsum : Fits w input.sum) :
    Halts .totalNat w sumProgram (.init input) input.sum (5 * input.length + 4) :=
  (sumProgram_halts hw hlen hsum).of_refines_init Semantics.exact_refines_totalNat
    ⟨hlen, fun x hx => by
      obtain ⟨l₁, l₂, rfl⟩ := List.mem_iff_append.1 hx
      exact hsum.of_le (by simp; omega)⟩

example {w val n : ℕ} {input : List ℕ} (hw : w ≠ 0) (hlen : Fits w input.length)
    (hsum : Fits w input.sum) (h : Halts .exact w sumProgram (.init input) val n) :
    val = input.sum ∧ n = 5 * input.length + 4 :=
  h.unique (sumProgram_halts hw hlen hsum)

end SumProgram

end CslibTests.WordRAM
