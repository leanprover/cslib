/-
Copyright (c) 2026 Erik Demaine, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Samuel Schlesinger
-/

module

public import Cslib.Computability.Machines.WordRAM.Defs
public import Cslib.Foundations.Relation.RelatesInSteps

/-!
# Operational semantics and execution of word RAMs

Defines single-step and multi-step unit-cost execution for flat word-RAM programs
(`Cslib.Computability.Machines.WordRAM.Defs`), following the standard unit-cost RAM convention
[Cormen, Leiserson, Rivest and Stein][CLRS2009], Section 2.2 and the overflow-faulting formalization
of [MIT–ULB CompGeom Group][Tromino2025]. Provides fuel-bounded computable interpreters
distinguishing halting, faulting, and fuel exhaustion, together with the core operational
metatheory: determinism, interpreter soundness and completeness, word-size monotonicity, and
semantic refinement.

## Main definitions

* `Cslib.WordRAM.Outcome`, `Cslib.WordRAM.step`: single-step semantics returning `.next s'`,
  `.halt data val` (retaining final registers and memory), or `.fault`.
* `Cslib.WordRAM.Next`, `Cslib.WordRAM.Runs`, `Cslib.WordRAM.HaltsState`, `Cslib.WordRAM.Halts`,
  `Cslib.WordRAM.Faults`: continuing step relation, multi-step run via `Relation.RelatesInSteps`,
  halting with final data, scalar-output halting, and faulting runs.
* `Cslib.WordRAM.RunState`, `Cslib.WordRAM.RunResult`, `Cslib.WordRAM.runState`,
  `Cslib.WordRAM.run`: fuel-bounded computable interpreters distinguishing `.halt`, `.fault`, and
  `.outOfFuel`.
* `Cslib.WordRAM.Instr.WidthMono`, `Cslib.WordRAM.Program.WidthMono`: every instruction in a
  program uses only width-monotonic ALU operations.

## Main results

* `Cslib.WordRAM.runState_eq_halt_iff`, `Cslib.WordRAM.runState_eq_fault_iff`,
  `Cslib.WordRAM.runState_eq_outOfFuel_iff` (and their `run` counterparts): the computable
  interpreters exactly characterize halting, faulting, and `fuel`-step continuation.
* `Cslib.WordRAM.Next.deterministic`, `Cslib.WordRAM.Runs.deterministic`,
  `Cslib.WordRAM.HaltsState.unique`, `Cslib.WordRAM.Halts.unique`, `Cslib.WordRAM.Faults.unique`:
  determinism of steps, runs, final data, outputs, and exact instruction counts.
* `Cslib.WordRAM.HaltsState.mono_width`, `Cslib.WordRAM.Halts.mono_width` (and their `_init`
  corollaries): unconditional word-size monotonicity via `State.setWidth` for width-monotonic
  programs.
* `Cslib.WordRAM.HaltsState.of_refines`, `Cslib.WordRAM.Halts.of_refines`: unconditional semantic
  refinement lifting executions of the same program across compatible semantics (such as from
  `Semantics.exact` to `Semantics.totalNat` via `Semantics.exact_refines_totalNat`, or to modular
  wrap-around semantics).

## Cost model and trust boundaries

* **Charged work.** Every executed instruction costs `1`, including the final `halt`.
* **Syntactic word bounds.** Every register, memory cell, memory address, and halting output has
  type `BitVec w`, and `Data.init` requires `input.length < 2 ^ w` so `mem[0#w]` faithfully stores
  the input length without address wrap-around. No out-of-range value can exist in a state or pass
  through `copy`, `load`, `store`, `branch`, or `halt`.
* **Uncharged calling conventions.** Placing the input at `mem[0..n]` (`Data.init`),
  zero-initializing the rest of the `2 ^ w` addressable cells beyond `mem[0..n]`, and inspecting
  the halting output or final memory are uncharged. Free zero-initialization is benign up to `O(1)`
  time overhead via lazy initialization, but is a trust boundary for exact instruction counts and
  for future space metering (which should track touched or maximum addresses).
* **Scope.** Programs are fixed finite lists separate from data memory (Harvard architecture).
  Space metering, width schedules (such as `w = Ω(log n)`), structured control flow, and
  Turing-machine or bit-cost simulations are separate developments.

## References

* [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to
  Algorithms*][CLRS2009], Section 2.2
* [MIT–ULB CompGeom Group, *Undecidability of tiling with a tromino*][Tromino2025]
-/

@[expose] public section

namespace Cslib.WordRAM

universe u

variable {σ : Signature.{u}} {w r : ℕ}

/-! ## Single-step operational semantics -/

/-- Outcome of executing a single instruction at word width `w`: a successor state, a halting
configuration (retaining final registers and memory alongside the scalar output word), or a
fault. -/
inductive Outcome (w r : ℕ) where
  /-- Execution continues in state `s`. -/
  | next (s : State w r)
  /-- Execution halts with final data `data` and scalar output `val`. -/
  | halt (data : Data w r) (val : BitVec w)
  /-- Execution faults (out-of-bounds fetch, undefined operation, or overflow). -/
  | fault

/-- Execute one instruction of program `p` under semantics `S` at word width `w`. Fetching past
the end of `p`, loading an out-of-range constant `val ≥ 2 ^ w`, or applying an ALU operation that
returns `none` faults. -/
def step (S : Semantics σ) (w : ℕ) (p : Program σ r) (s : State w r) : Outcome w r :=
  match p[s.pc]? with
  | none => .fault
  | some (.const dst val) =>
    if val < 2 ^ w then .next ⟨s.pc + 1, s.data.setReg dst (BitVec.ofNat w val)⟩ else .fault
  | some (.copy dst src) =>
    .next ⟨s.pc + 1, s.data.setReg dst (s.data.regs src)⟩
  | some (.alu f dst args) =>
    match S.interp w f (s.data.regs ∘ args) with
    | some val => .next ⟨s.pc + 1, s.data.setReg dst val⟩
    | none => .fault
  | some (.load dst addr) =>
    .next ⟨s.pc + 1, s.data.setReg dst (s.data.mem (s.data.regs addr))⟩
  | some (.store addr src) =>
    .next ⟨s.pc + 1, s.data.setMem (s.data.regs addr) (s.data.regs src)⟩
  | some (.jump target) =>
    .next ⟨target, s.data⟩
  | some (.branch c target) =>
    .next ⟨if c.Holds s.data then target else s.pc + 1, s.data⟩
  | some (.halt i) =>
    .halt s.data (s.data.regs i)

section Step

variable {S : Semantics σ} {p : Program σ r} {s : State w r}

/-- Stepping past the end of `p` faults. -/
theorem step_of_length_le (h : p.length ≤ s.pc) : step S w p s = .fault := by
  simp [step, List.getElem?_eq_none h]

/-- Stepping on `const dst val` when `val < 2 ^ w` updates `dst` and advances `pc`. -/
theorem step_const {dst : Fin r} {val : ℕ} (hp : p[s.pc]? = some (.const dst val))
    (h : val < 2 ^ w) :
    step S w p s = .next ⟨s.pc + 1, s.data.setReg dst (BitVec.ofNat w val)⟩ := by
  simp only [step, hp, h, ↓reduceIte]

/-- Stepping on `const dst val` when `2 ^ w ≤ val` faults. -/
theorem step_const_fault {dst : Fin r} {val : ℕ} (hp : p[s.pc]? = some (.const dst val))
    (h : ¬val < 2 ^ w) : step S w p s = .fault := by
  simp only [step, hp, h, ↓reduceIte]

/-- Stepping on `copy dst src` copies register `src` into `dst` and advances `pc`. -/
theorem step_copy {dst src : Fin r} (hp : p[s.pc]? = some (.copy dst src)) :
    step S w p s = .next ⟨s.pc + 1, s.data.setReg dst (s.data.regs src)⟩ := by
  simp only [step, hp]

/-- Stepping on `alu f dst args` when `f` returns `some val` updates `dst` and advances `pc`. -/
theorem step_alu {f : σ.Op} {dst : Fin r} {args : Fin (σ.arity f) → Fin r} {val : BitVec w}
    (hp : p[s.pc]? = some (.alu f dst args))
    (hf : S.interp w f (s.data.regs ∘ args) = some val) :
    step S w p s = .next ⟨s.pc + 1, s.data.setReg dst val⟩ := by
  simp only [step, hp, hf]

/-- Stepping on `alu f dst args` faults if `f` returns `none`. -/
theorem step_alu_fault {f : σ.Op} {dst : Fin r} {args : Fin (σ.arity f) → Fin r}
    (hp : p[s.pc]? = some (.alu f dst args))
    (hf : S.interp w f (s.data.regs ∘ args) = none) :
    step S w p s = .fault := by
  simp only [step, hp, hf]

/-- Stepping on `load dst addr` loads `mem[regs addr]` into `dst` and advances `pc`. -/
theorem step_load {dst addr : Fin r} (hp : p[s.pc]? = some (.load dst addr)) :
    step S w p s = .next ⟨s.pc + 1, s.data.setReg dst (s.data.mem (s.data.regs addr))⟩ := by
  simp only [step, hp]

/-- Stepping on `store addr src` writes `regs src` to `mem[regs addr]` and advances `pc`. -/
theorem step_store {addr src : Fin r} (hp : p[s.pc]? = some (.store addr src)) :
    step S w p s = .next ⟨s.pc + 1, s.data.setMem (s.data.regs addr) (s.data.regs src)⟩ := by
  simp only [step, hp]

/-- Stepping on `jump target` sets `pc` to `target`. -/
theorem step_jump {target : ℕ} (hp : p[s.pc]? = some (.jump target)) :
    step S w p s = .next ⟨target, s.data⟩ := by
  simp only [step, hp]

/-- Stepping on `branch c target` jumps to `target` when `c` holds and advances `pc` otherwise. -/
theorem step_branch {c : Cond r} {target : ℕ} (hp : p[s.pc]? = some (.branch c target)) :
    step S w p s = .next ⟨if c.Holds s.data then target else s.pc + 1, s.data⟩ := by
  simp only [step, hp]

/-- Stepping on `halt i` halts with `s.data` and output `s.data.regs i`. -/
theorem step_halt {i : Fin r} (hp : p[s.pc]? = some (.halt i)) :
    step S w p s = .halt s.data (s.data.regs i) := by
  simp only [step, hp]

/-- Characterization of halting steps. -/
theorem step_eq_halt_iff {d : Data w r} {val : BitVec w} :
    step S w p s = .halt d val ↔
      d = s.data ∧ ∃ i, p[s.pc]? = some (.halt i) ∧ s.data.regs i = val := by
  constructor
  · intro h
    cases hpc : p[s.pc]? with
    | none => simp [step, hpc] at h
    | some instr =>
      cases instr with
      | const _ _ | alu _ _ _ =>
        simp only [step, hpc] at h
        split at h <;> cases h
      | copy _ _ | load _ _ | store _ _ | jump _ | branch _ _ =>
        simp [step, hpc] at h
      | halt i =>
        rw [step_halt hpc] at h
        cases h
        exact ⟨rfl, i, rfl, rfl⟩
  · rintro ⟨rfl, i, hpc, rfl⟩
    exact step_halt hpc

end Step

/-! ## Multi-step runs, halting, and faulting -/

/-- Single-step non-halting transition relation: one step of `p` under `S` at word width `w` leads
from `s` to `t`. -/
def Next (S : Semantics σ) (w : ℕ) (p : Program σ r) (s t : State w r) : Prop :=
  step S w p s = .next t

namespace Next

variable {S : Semantics σ} {p : Program σ r} {s t : State w r}

/-- `Next S w p` is deterministic: each state has at most one successor. -/
theorem deterministic : Relator.RightUnique (Next S w p) :=
  fun _ _ _ h₁ h₂ => Outcome.next.inj (h₁.symm.trans h₂)

/-- `Next` introduction for `const`. -/
theorem of_const {dst : Fin r} {val : ℕ} (hp : p[s.pc]? = some (.const dst val))
    (hv : val < 2 ^ w) : Next S w p s ⟨s.pc + 1, s.data.setReg dst (BitVec.ofNat w val)⟩ :=
  step_const hp hv

/-- `Next` introduction for `copy`. -/
theorem of_copy {dst src : Fin r} (hp : p[s.pc]? = some (.copy dst src)) :
    Next S w p s ⟨s.pc + 1, s.data.setReg dst (s.data.regs src)⟩ :=
  step_copy hp

/-- `Next` introduction for `alu`. -/
theorem of_alu {f : σ.Op} {dst : Fin r} {args : Fin (σ.arity f) → Fin r} {val : BitVec w}
    (hp : p[s.pc]? = some (.alu f dst args))
    (hf : S.interp w f (s.data.regs ∘ args) = some val) :
    Next S w p s ⟨s.pc + 1, s.data.setReg dst val⟩ :=
  step_alu hp hf

/-- `Next` introduction for `load`. -/
theorem of_load {dst addr : Fin r} (hp : p[s.pc]? = some (.load dst addr)) :
    Next S w p s ⟨s.pc + 1, s.data.setReg dst (s.data.mem (s.data.regs addr))⟩ :=
  step_load hp

/-- `Next` introduction for `store`. -/
theorem of_store {addr src : Fin r} (hp : p[s.pc]? = some (.store addr src)) :
    Next S w p s ⟨s.pc + 1, s.data.setMem (s.data.regs addr) (s.data.regs src)⟩ :=
  step_store hp

/-- `Next` introduction for `jump`. -/
theorem of_jump {target : ℕ} (hp : p[s.pc]? = some (.jump target)) :
    Next S w p s ⟨target, s.data⟩ :=
  step_jump hp

/-- `Next` introduction for `branch`. -/
theorem of_branch {c : Cond r} {target : ℕ} (hp : p[s.pc]? = some (.branch c target)) :
    Next S w p s ⟨if c.Holds s.data then target else s.pc + 1, s.data⟩ :=
  step_branch hp

/-- `Next` introduction for a taken `branch`. -/
theorem of_branch_pos {c : Cond r} {target : ℕ} (hp : p[s.pc]? = some (.branch c target))
    (hc : c.Holds s.data) : Next S w p s ⟨target, s.data⟩ := by
  simp only [Next, step_branch hp, hc, ↓reduceIte]

/-- `Next` introduction for a fall-through `branch`. -/
theorem of_branch_neg {c : Cond r} {target : ℕ} (hp : p[s.pc]? = some (.branch c target))
    (hc : ¬c.Holds s.data) : Next S w p s ⟨s.pc + 1, s.data⟩ := by
  simp only [Next, step_branch hp, hc, ↓reduceIte]

/-- Case analysis on a continuing transition `Next S w p s t`. -/
@[elab_as_elim]
theorem casesOn {motive : (t : State w r) → Next S w p s t → Prop}
    (h : Next S w p s t)
    (const : ∀ dst val (hp : p[s.pc]? = some (.const dst val)) (hv : val < 2 ^ w),
      motive ⟨s.pc + 1, s.data.setReg dst (BitVec.ofNat w val)⟩ (of_const hp hv))
    (copy : ∀ dst src (hp : p[s.pc]? = some (.copy dst src)),
      motive ⟨s.pc + 1, s.data.setReg dst (s.data.regs src)⟩ (of_copy hp))
    (alu : ∀ f dst args val (hp : p[s.pc]? = some (.alu f dst args))
      (hf : S.interp w f (s.data.regs ∘ args) = some val),
      motive ⟨s.pc + 1, s.data.setReg dst val⟩ (of_alu hp hf))
    (load : ∀ dst addr (hp : p[s.pc]? = some (.load dst addr)),
      motive ⟨s.pc + 1, s.data.setReg dst (s.data.mem (s.data.regs addr))⟩ (of_load hp))
    (store : ∀ addr src (hp : p[s.pc]? = some (.store addr src)),
      motive ⟨s.pc + 1, s.data.setMem (s.data.regs addr) (s.data.regs src)⟩ (of_store hp))
    (jump : ∀ target (hp : p[s.pc]? = some (.jump target)),
      motive ⟨target, s.data⟩ (of_jump hp))
    (branch : ∀ c target (hp : p[s.pc]? = some (.branch c target)),
      motive ⟨if c.Holds s.data then target else s.pc + 1, s.data⟩ (of_branch hp)) :
    motive t h := by
  have h' : step S w p s = .next t := h
  unfold step at h'
  split at h'
  · cases h'
  · next dst val hpc =>
    split at h'
    · next hv =>
      cases h'
      exact const dst val hpc hv
    · cases h'
  · next dst src hpc =>
    cases h'
    exact copy dst src hpc
  · next f dst args hpc =>
    split at h'
    · next val hf =>
      cases h'
      exact alu f dst args val hpc hf
    · cases h'
  · next dst addr hpc =>
    cases h'
    exact load dst addr hpc
  · next addr src hpc =>
    cases h'
    exact store addr src hpc
  · next target hpc =>
    cases h'
    exact jump target hpc
  · next c target hpc =>
    cases h'
    exact branch c target hpc
  · cases h'

end Next

/-- `Runs S w p s t n`: running `p` under `S` at word width `w` leads from `s` to `t` in exactly
`n` continuing steps. -/
abbrev Runs (S : Semantics σ) (w : ℕ) (p : Program σ r) : State w r → State w r → ℕ → Prop :=
  Relation.RelatesInSteps (Next S w p)

/-- Fixed-length runs are deterministic. -/
theorem Runs.deterministic {S : Semantics σ} {p : Program σ r} {n : ℕ} :
    Relator.RightUnique fun s t => Runs S w p s t n :=
  Relation.RelatesInSteps.rightUnique Next.deterministic

/-- `HaltsState S w p s d val n`: running `p` under `S` at word width `w` from `s` halts with
final data `d` (registers and memory) and scalar output `val` after executing exactly `n`
instructions, the final `halt` included. -/
def HaltsState (S : Semantics σ) (w : ℕ) (p : Program σ r) (s : State w r) (d : Data w r)
    (val : BitVec w) (n : ℕ) : Prop :=
  ∃ t m, Runs S w p s t m ∧ step S w p t = .halt d val ∧ n = m + 1

/-- `Halts S w p s val n`: running `p` under `S` at word width `w` from `s` halts with scalar
output `val` after executing exactly `n` instructions, discarding final registers and memory. -/
def Halts (S : Semantics σ) (w : ℕ) (p : Program σ r) (s : State w r) (val : BitVec w)
    (n : ℕ) : Prop :=
  ∃ d, HaltsState S w p s d val n

/-- `Faults S w p s n`: running `p` under `S` at word width `w` from `s` faults on its `n`-th
instruction (after `n - 1` continuing steps). -/
def Faults (S : Semantics σ) (w : ℕ) (p : Program σ r) (s : State w r) (n : ℕ) : Prop :=
  ∃ t m, Runs S w p s t m ∧ step S w p t = .fault ∧ n = m + 1

/-! ## Computable fuel-bounded interpreters -/

/-- Outcome of `runState`: halts with full final data, faults with exact step count, or exhausts
fuel. -/
inductive RunState (w r : ℕ) where
  /-- Halted with final data `data` and output `val` after `steps` instructions. -/
  | halt (data : Data w r) (val : BitVec w) (steps : ℕ)
  /-- Faulted on instruction `steps`. -/
  | fault (steps : ℕ)
  /-- Exhausted the fuel budget without halting or faulting. -/
  | outOfFuel

/-- Decidable scalar summary of `RunState`, suitable for concrete evaluation via `decide`. -/
inductive RunResult (w : ℕ) where
  /-- Halted with output `val` after `steps` instructions. -/
  | halt (val : BitVec w) (steps : ℕ)
  /-- Faulted on instruction `steps`. -/
  | fault (steps : ℕ)
  /-- Exhausted the fuel budget without halting or faulting. -/
  | outOfFuel
  deriving DecidableEq, Repr

/-- Discard the final `Data w r` from a `RunState`, retaining the scalar outcome and step count. -/
def RunState.toResult : RunState w r → RunResult w
  | .halt _ val steps => .halt val steps
  | .fault steps => .fault steps
  | .outOfFuel => .outOfFuel

/-- `RunState.toResult` on `.halt`. -/
@[simp]
theorem RunState.toResult_halt (d : Data w r) (val : BitVec w) (steps : ℕ) :
    (RunState.halt d val steps).toResult = .halt val steps := rfl

/-- `RunState.toResult` on `.fault`. -/
@[simp]
theorem RunState.toResult_fault (steps : ℕ) :
    (RunState.fault (w := w) (r := r) steps).toResult = .fault steps := rfl

/-- `RunState.toResult` on `.outOfFuel`. -/
@[simp]
theorem RunState.toResult_outOfFuel :
    (RunState.outOfFuel (w := w) (r := r)).toResult = .outOfFuel := rfl

/-- Computable fuel-bounded interpreter preserving full halting data (`Data w r`). -/
def runState (S : Semantics σ) (w : ℕ) (p : Program σ r) : ℕ → State w r → RunState w r
  | 0, _ => .outOfFuel
  | fuel + 1, s =>
    match step S w p s with
    | .next t =>
      match runState S w p fuel t with
      | .halt d val n => .halt d val (n + 1)
      | .fault n => .fault (n + 1)
      | .outOfFuel => .outOfFuel
    | .halt d val => .halt d val 1
    | .fault => .fault 1

/-- Computable fuel-bounded interpreter returning a decidable `RunResult w` (halting output and
step count, faulting step count, or `outOfFuel`). -/
def run (S : Semantics σ) (w : ℕ) (p : Program σ r) (fuel : ℕ) (s : State w r) : RunResult w :=
  (runState S w p fuel s).toResult

section HaltsAndRun

variable {S : Semantics σ} {p : Program σ r} {s t : State w r}
  {d d' : Data w r} {val val' : BitVec w} {fuel m n n' : ℕ}

/-- A state that immediately halts does so in `1` instruction. -/
theorem HaltsState.halt (h : step S w p s = .halt d val) : HaltsState S w p s d val 1 :=
  ⟨s, 0, .refl s, h, rfl⟩

/-- Prepending a continuing transition increments the halting instruction count by `1`. -/
theorem HaltsState.head (h : Next S w p s t) (ht : HaltsState S w p t d val n) :
    HaltsState S w p s d val (n + 1) := by
  obtain ⟨u, m, hr, hu, rfl⟩ := ht
  exact ⟨u, m + 1, hr.head s t u m h, hu, rfl⟩

/-- A continuing run followed by a halting execution adds their instruction counts. -/
theorem HaltsState.of_runs (h : Runs S w p s t m) (ht : HaltsState S w p t d val n) :
    HaltsState S w p s d val (m + n) := by
  obtain ⟨u, k, hr, hu, rfl⟩ := ht
  exact ⟨u, m + k, h.trans hr, hu, by omega⟩

/-- Every halting execution executes at least one instruction (the final `halt`). -/
theorem HaltsState.pos (h : HaltsState S w p s d val n) : 0 < n := by
  obtain ⟨_, _, _, _, rfl⟩ := h
  omega

/-- Project a full halting execution to a scalar `Halts` judgment. -/
theorem HaltsState.halts (h : HaltsState S w p s d val n) : Halts S w p s val n :=
  ⟨d, h⟩

/-- A state that immediately halts does so in `1` instruction (scalar form). -/
theorem Halts.halt (h : step S w p s = .halt d val) : Halts S w p s val 1 :=
  ⟨d, .halt h⟩

/-- Prepending a continuing transition increments `Halts`'s instruction count by `1`. -/
theorem Halts.head (h : Next S w p s t) (ht : Halts S w p t val n) :
    Halts S w p s val (n + 1) :=
  let ⟨d, hd⟩ := ht
  ⟨d, hd.head h⟩

/-- A continuing run followed by a scalar halting execution adds their instruction counts. -/
theorem Halts.of_runs (h : Runs S w p s t m) (ht : Halts S w p t val n) :
    Halts S w p s val (m + n) :=
  let ⟨d, hd⟩ := ht
  ⟨d, hd.of_runs h⟩

/-- Every scalar halting execution executes at least one instruction. -/
theorem Halts.pos (h : Halts S w p s val n) : 0 < n :=
  let ⟨_, hd⟩ := h
  hd.pos

/-- A state that immediately faults does so on instruction `1`. -/
theorem Faults.fault (h : step S w p s = .fault) : Faults S w p s 1 :=
  ⟨s, 0, .refl s, h, rfl⟩

/-- Prepending a continuing transition increments the faulting step count by `1`. -/
theorem Faults.head (h : Next S w p s t) (ht : Faults S w p t n) : Faults S w p s (n + 1) := by
  obtain ⟨u, m, hr, hu, rfl⟩ := ht
  exact ⟨u, m + 1, hr.head s t u m h, hu, rfl⟩

/-- A continuing run followed by a faulting execution adds their instruction counts. -/
theorem Faults.of_runs (h : Runs S w p s t m) (ht : Faults S w p t n) : Faults S w p s (m + n) := by
  obtain ⟨u, k, hr, hu, rfl⟩ := ht
  exact ⟨u, m + k, h.trans hr, hu, by omega⟩

/-- Every faulting run faults on a positive instruction index. -/
theorem Faults.pos (h : Faults S w p s n) : 0 < n := by
  obtain ⟨_, _, _, _, rfl⟩ := h
  omega

/-- Zero fuel always returns `.outOfFuel` from `runState`. -/
@[simp]
theorem runState_zero : runState S w p 0 s = .outOfFuel := rfl

/-- Unfolding `runState` with positive fuel. -/
theorem runState_succ :
    runState S w p (fuel + 1) s = match step S w p s with
      | .next t =>
        match runState S w p fuel t with
        | .halt d val n => .halt d val (n + 1)
        | .fault n => .fault (n + 1)
        | .outOfFuel => .outOfFuel
      | .halt d val => .halt d val 1
      | .fault => .fault 1 := by
  rw [runState]
  cases step S w p s with
  | next t => dsimp only; cases runState S w p fuel t <;> rfl
  | halt _ _ | fault => rfl

/-- Zero fuel always returns `.outOfFuel` from `run`. -/
@[simp]
theorem run_zero : run S w p 0 s = .outOfFuel := rfl

/-- Completeness of `runState` for halting executions with at least `n` units of fuel. -/
theorem HaltsState.runState_eq_of_le (h : HaltsState S w p s d val n) (hf : n ≤ fuel) :
    runState S w p fuel s = .halt d val n := by
  obtain ⟨t, m, hr, ht, rfl⟩ := h
  induction hr using Relation.RelatesInSteps.head_induction_on generalizing fuel with
  | hrefl =>
    cases fuel with
    | zero => omega
    | succ fuel => simp [runState_succ, ht]
  | hhead hsc _ ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [Next] at hsc
      rw [runState_succ, hsc]
      dsimp only
      rw [ih (by omega)]

/-- Completeness of `runState` for faulting runs with at least `n` units of fuel. -/
theorem Faults.runState_eq_of_le (h : Faults S w p s n) (hf : n ≤ fuel) :
    runState S w p fuel s = .fault n := by
  obtain ⟨t, m, hr, ht, rfl⟩ := h
  induction hr using Relation.RelatesInSteps.head_induction_on generalizing fuel with
  | hrefl =>
    cases fuel with
    | zero => omega
    | succ fuel => simp [runState_succ, ht]
  | hhead hsc _ ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [Next] at hsc
      rw [runState_succ, hsc]
      dsimp only
      rw [ih (by omega)]

/-- `runState` reports `.halt d val n` at fuel budget `fuel` iff the machine halts with `(d, val)`
in `n ≤ fuel` instructions. -/
theorem runState_eq_halt_iff :
    runState S w p fuel s = .halt d val n ↔ HaltsState S w p s d val n ∧ n ≤ fuel := by
  refine ⟨fun h => ?_, fun ⟨h, hf⟩ => h.runState_eq_of_le hf⟩
  induction fuel generalizing s n with
  | zero => simp at h
  | succ fuel ih =>
    rw [runState_succ] at h
    cases hstep : step S w p s with
    | next t =>
      simp only [hstep] at h
      cases hr : runState S w p fuel t with
      | halt d' val' k =>
        simp only [hr, RunState.halt.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨ht, hle⟩ := ih hr
        exact ⟨ht.head hstep, Nat.add_le_add_right hle 1⟩
      | fault _ => simp [hr] at h
      | outOfFuel => simp [hr] at h
    | halt d' val' =>
      simp only [hstep, RunState.halt.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨.halt hstep, Nat.succ_le_succ (Nat.zero_le _)⟩
    | fault => simp [hstep] at h

/-- `runState` reports `.fault n` at fuel budget `fuel` iff the machine faults on instruction
`n ≤ fuel`. -/
theorem runState_eq_fault_iff :
    runState S w p fuel s = .fault n ↔ Faults S w p s n ∧ n ≤ fuel := by
  refine ⟨fun h => ?_, fun ⟨h, hf⟩ => h.runState_eq_of_le hf⟩
  induction fuel generalizing s n with
  | zero => simp at h
  | succ fuel ih =>
    rw [runState_succ] at h
    cases hstep : step S w p s with
    | next t =>
      simp only [hstep] at h
      cases hr : runState S w p fuel t with
      | halt _ _ _ => simp [hr] at h
      | fault k =>
        simp only [hr, RunState.fault.injEq] at h
        obtain rfl := h
        obtain ⟨ht, hle⟩ := ih hr
        exact ⟨ht.head hstep, Nat.add_le_add_right hle 1⟩
      | outOfFuel => simp [hr] at h
    | halt _ _ => simp [hstep] at h
    | fault =>
      simp only [hstep, RunState.fault.injEq] at h
      obtain rfl := h
      exact ⟨.fault hstep, Nat.succ_le_succ (Nat.zero_le _)⟩

/-- `runState` exhausts `fuel` iff the machine makes `fuel` continuing steps from `s`. -/
theorem runState_eq_outOfFuel_iff :
    runState S w p fuel s = .outOfFuel ↔ ∃ t, Runs S w p s t fuel := by
  induction fuel generalizing s with
  | zero =>
    exact ⟨fun _ => ⟨s, .refl s⟩, fun _ => rfl⟩
  | succ fuel ih =>
    constructor
    · intro h
      rw [runState_succ] at h
      cases hstep : step S w p s with
      | next t =>
        simp only [hstep] at h
        cases hr : runState S w p fuel t with
        | halt _ _ _ => simp [hr] at h
        | fault _ => simp [hr] at h
        | outOfFuel =>
          obtain ⟨u, hu⟩ := ih.1 hr
          exact ⟨u, hu.head s t u fuel hstep⟩
      | halt _ _ => simp [hstep] at h
      | fault => simp [hstep] at h
    · rintro ⟨u, hu⟩
      obtain ⟨t, hstep, hrest⟩ := hu.succ'
      rw [Next] at hstep
      rw [runState_succ, hstep]
      dsimp only
      rw [ih.2 ⟨u, hrest⟩]

/-- Soundness of `runState` for halting runs. -/
theorem HaltsState.of_runState (h : runState S w p fuel s = .halt d val n) :
    HaltsState S w p s d val n :=
  (runState_eq_halt_iff.1 h).1

/-- Soundness of `runState` for faulting runs. -/
theorem Faults.of_runState (h : runState S w p fuel s = .fault n) : Faults S w p s n :=
  (runState_eq_fault_iff.1 h).1

/-- `run` reports `.halt val n` at fuel budget `fuel` iff the machine halts with output `val` in
`n ≤ fuel` instructions. -/
theorem run_eq_halt_iff :
    run S w p fuel s = .halt val n ↔ Halts S w p s val n ∧ n ≤ fuel := by
  constructor
  · intro h
    unfold run at h
    cases hr : runState S w p fuel s with
    | halt d val' n' =>
      simp only [hr, RunState.toResult_halt, RunResult.halt.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hh, hle⟩ := runState_eq_halt_iff.1 hr
      exact ⟨hh.halts, hle⟩
    | fault _ => simp [hr] at h
    | outOfFuel => simp [hr] at h
  · rintro ⟨⟨d, hd⟩, hle⟩
    simp [run, hd.runState_eq_of_le hle]

/-- `run` reports `.fault n` at fuel budget `fuel` iff the machine faults on instruction
`n ≤ fuel`. -/
theorem run_eq_fault_iff :
    run S w p fuel s = .fault n ↔ Faults S w p s n ∧ n ≤ fuel := by
  constructor
  · intro h
    unfold run at h
    cases hr : runState S w p fuel s with
    | halt _ _ _ => simp [hr] at h
    | fault n' =>
      simp only [hr, RunState.toResult_fault, RunResult.fault.injEq] at h
      obtain rfl := h
      exact runState_eq_fault_iff.1 hr
    | outOfFuel => simp [hr] at h
  · rintro ⟨hf, hle⟩
    simp [run, hf.runState_eq_of_le hle]

/-- `run` exhausts `fuel` iff the machine makes `fuel` continuing steps from `s`. -/
theorem run_eq_outOfFuel_iff :
    run S w p fuel s = .outOfFuel ↔ ∃ t, Runs S w p s t fuel := by
  rw [← runState_eq_outOfFuel_iff]
  unfold run
  cases runState S w p fuel s <;> simp

/-- Soundness of `run` for scalar halting executions. -/
theorem Halts.of_run (h : run S w p fuel s = .halt val n) : Halts S w p s val n :=
  (run_eq_halt_iff.1 h).1

/-- Completeness of `run` for scalar halting executions with at least `n` units of fuel. -/
theorem Halts.run_eq_of_le (h : Halts S w p s val n) (hf : n ≤ fuel) :
    run S w p fuel s = .halt val n :=
  run_eq_halt_iff.2 ⟨h, hf⟩

/-- Soundness of `run` for faulting runs. -/
theorem Faults.of_run (h : run S w p fuel s = .fault n) : Faults S w p s n :=
  (run_eq_fault_iff.1 h).1

/-- Completeness of `run` for faulting runs with at least `n` units of fuel. -/
theorem Faults.run_eq_of_le (h : Faults S w p s n) (hf : n ≤ fuel) :
    run S w p fuel s = .fault n :=
  run_eq_fault_iff.2 ⟨h, hf⟩

/-- `runState` characterizes exact halting executions with final data. -/
theorem haltsState_iff_exists_runState_eq_halt :
    HaltsState S w p s d val n ↔ ∃ fuel, runState S w p fuel s = .halt d val n :=
  ⟨fun h => ⟨n, h.runState_eq_of_le le_rfl⟩, fun ⟨_, h⟩ => .of_runState h⟩

/-- `run` characterizes exact scalar halting executions. -/
theorem halts_iff_exists_run_eq_halt :
    Halts S w p s val n ↔ ∃ fuel, run S w p fuel s = .halt val n :=
  ⟨fun h => ⟨n, h.run_eq_of_le le_rfl⟩, fun ⟨_, h⟩ => .of_run h⟩

/-- `runState` characterizes exact faulting runs. -/
theorem faults_iff_exists_runState_eq_fault :
    Faults S w p s n ↔ ∃ fuel, runState S w p fuel s = .fault n :=
  ⟨fun h => ⟨n, h.runState_eq_of_le le_rfl⟩, fun ⟨_, h⟩ => .of_runState h⟩

/-- `run` characterizes exact faulting runs. -/
theorem faults_iff_exists_run_eq_fault :
    Faults S w p s n ↔ ∃ fuel, run S w p fuel s = .fault n :=
  ⟨fun h => ⟨n, h.run_eq_of_le le_rfl⟩, fun ⟨_, h⟩ => .of_run h⟩

/-- Determinism of halting executions: final data, scalar output, and exact instruction count are
uniquely determined. -/
theorem HaltsState.unique (h : HaltsState S w p s d val n) (h' : HaltsState S w p s d' val' n') :
    d = d' ∧ val = val' ∧ n = n' := by
  have heq := (h.runState_eq_of_le (le_max_left n n')).symm.trans
    (h'.runState_eq_of_le (le_max_right n n'))
  simpa using heq

/-- Determinism of scalar halting executions: output and exact instruction count are unique. -/
theorem Halts.unique (h : Halts S w p s val n) (h' : Halts S w p s val' n') :
    val = val' ∧ n = n' :=
  let ⟨_, hd⟩ := h
  let ⟨_, hd'⟩ := h'
  (hd.unique hd').2

/-- Determinism of faulting runs: the faulting instruction index is unique. -/
theorem Faults.unique (h : Faults S w p s n) (h' : Faults S w p s n') : n = n' := by
  have heq := (h.runState_eq_of_le (le_max_left n n')).symm.trans
    (h'.runState_eq_of_le (le_max_right n n'))
  simpa using heq

/-- A faulting run cannot also halt. -/
theorem Faults.not_haltsState (hf : Faults S w p s m) : ¬HaltsState S w p s d val n := by
  intro hh
  have heq := (hf.runState_eq_of_le (le_max_left m n)).symm.trans
    (hh.runState_eq_of_le (le_max_right m n))
  cases heq

/-- A faulting run cannot halt with any scalar output. -/
theorem Faults.not_halts (hf : Faults S w p s m) : ¬Halts S w p s val n :=
  fun ⟨_, hh⟩ => hf.not_haltsState hh

end HaltsAndRun

/-! ## Word-size monotonicity -/

/-- Whether an instruction is width-monotonic under semantics `S` (trivially true for every
non-ALU instruction, and `S.WidthMono f` for `alu f dst args`). -/
def Instr.WidthMono (i : Instr σ r) (S : Semantics σ) : Prop :=
  match i with
  | .alu f _ _ => S.WidthMono f
  | _ => True

/-- `Instr.const` is width-monotonic under every semantics. -/
@[simp]
theorem Instr.widthMono_const (S : Semantics σ) (dst : Fin r) (val : ℕ) :
    (Instr.const dst val).WidthMono S := trivial

/-- `Instr.copy` is width-monotonic under every semantics. -/
@[simp]
theorem Instr.widthMono_copy (S : Semantics σ) (dst src : Fin r) :
    (Instr.copy dst src).WidthMono S := trivial

/-- `Instr.alu f dst args` is width-monotonic under `S` iff `S.WidthMono f`. -/
@[simp]
theorem Instr.widthMono_alu {S : Semantics σ} {f : σ.Op} {dst : Fin r}
    {args : Fin (σ.arity f) → Fin r} :
    (Instr.alu f dst args).WidthMono S ↔ S.WidthMono f := Iff.rfl

/-- `Instr.load` is width-monotonic under every semantics. -/
@[simp]
theorem Instr.widthMono_load (S : Semantics σ) (dst addr : Fin r) :
    (Instr.load dst addr).WidthMono S := trivial

/-- `Instr.store` is width-monotonic under every semantics. -/
@[simp]
theorem Instr.widthMono_store (S : Semantics σ) (addr src : Fin r) :
    (Instr.store addr src).WidthMono S := trivial

/-- `Instr.jump` is width-monotonic under every semantics. -/
@[simp]
theorem Instr.widthMono_jump (S : Semantics σ) (target : ℕ) :
    (Instr.jump (σ := σ) (r := r) target).WidthMono S := trivial

/-- `Instr.branch` is width-monotonic under every semantics. -/
@[simp]
theorem Instr.widthMono_branch (S : Semantics σ) (c : Cond r) (target : ℕ) :
    (Instr.branch (σ := σ) c target).WidthMono S := trivial

/-- `Instr.halt` is width-monotonic under every semantics. -/
@[simp]
theorem Instr.widthMono_halt (S : Semantics σ) (reg : Fin r) :
    (Instr.halt (σ := σ) reg).WidthMono S := trivial

/-- Whether every instruction in program `p` is width-monotonic under semantics `S`. -/
def Program.WidthMono (p : Program σ r) (S : Semantics σ) : Prop :=
  ∀ i ∈ p, i.WidthMono S

/-- The empty program is width-monotonic under every semantics. -/
@[simp]
theorem Program.widthMono_nil (S : Semantics σ) :
    Program.WidthMono ([] : Program σ r) S := by
  simp [Program.WidthMono]

/-- A cons program is width-monotonic iff its head and tail are. -/
@[simp]
theorem Program.widthMono_cons {S : Semantics σ} {i : Instr σ r} {p : Program σ r} :
    Program.WidthMono (i :: p) S ↔ i.WidthMono S ∧ Program.WidthMono p S := by
  simp [Program.WidthMono]

/-- A concatenated program is width-monotonic iff both parts are. -/
@[simp]
theorem Program.widthMono_append {S : Semantics σ} {p q : Program σ r} :
    Program.WidthMono (p ++ q) S ↔ Program.WidthMono p S ∧ Program.WidthMono q S := by
  simp [Program.WidthMono, or_imp, forall_and]

section MonoWidth

variable {S : Semantics σ} {w' : ℕ} {p : Program σ r} {s t : State w r} {d : Data w r}
  {val : BitVec w} {n : ℕ}

/-- A continuing step of a width-monotonic program lifts unconditionally via `State.setWidth` to
every larger word width `w' ≥ w`. -/
theorem Next.mono_width (h : Next S w p s t) (hp : p.WidthMono S) (hw : w ≤ w') :
    Next S w' p (s.setWidth w') (t.setWidth w') := by
  cases h using Next.casesOn with
  | const dst val hpc hv =>
    have hv' : val < 2 ^ w' := hv.trans_le (Nat.pow_le_pow_right Nat.two_pos hw)
    simpa only [State.setWidth, Data.setWidth_setReg, setWidth_ofNat_of_lt hv hw] using
      Next.of_const (S := S) (s := s.setWidth w') hpc hv'
  | copy dst src hpc =>
    simpa only [State.setWidth, Data.setWidth_setReg, Data.setWidth_regs] using
      Next.of_copy (S := S) (s := s.setWidth w') hpc
  | alu f dst args val hpc hf =>
    have hm : S.WidthMono f := hp _ (List.mem_of_getElem? hpc)
    simpa only [State.setWidth, Data.setWidth_setReg] using
      Next.of_alu (S := S) (s := s.setWidth w') hpc (hm hf hw)
  | load dst addr hpc =>
    simpa only [State.setWidth, Data.setWidth_setReg, Data.setWidth_regs,
      Data.setWidth_mem_setWidth _ _ hw] using
      Next.of_load (S := S) (s := s.setWidth w') hpc
  | store addr src hpc =>
    simpa only [State.setWidth, Data.setWidth_setMem _ _ _ hw, Data.setWidth_regs] using
      Next.of_store (S := S) (s := s.setWidth w') hpc
  | jump target hpc =>
    exact Next.of_jump (S := S) (s := s.setWidth w') hpc
  | branch c target hpc =>
    simpa only [State.setWidth, Cond.holds_setWidth_iff hw] using
      Next.of_branch (S := S) (s := s.setWidth w') hpc

/-- Multi-step runs of a width-monotonic program lift unconditionally to every larger word width. -/
theorem Runs.mono_width (h : Runs S w p s t n) (hp : p.WidthMono S) (hw : w ≤ w') :
    Runs S w' p (s.setWidth w') (t.setWidth w') n :=
  h.map (State.setWidth w') fun _ _ hstep => hstep.mono_width hp hw

/-- Word-size monotonicity: a halting execution of a width-monotonic program succeeds with
zero-extended final data and output and the same exact instruction count at every larger word
width `w' ≥ w`. -/
theorem HaltsState.mono_width (h : HaltsState S w p s d val n) (hp : p.WidthMono S)
    (hw : w ≤ w') : HaltsState S w' p (s.setWidth w') (d.setWidth w') (val.setWidth w') n := by
  obtain ⟨t, m, hr, ht, rfl⟩ := h
  obtain ⟨rfl, i, hpc, rfl⟩ := step_eq_halt_iff.1 ht
  exact ⟨t.setWidth w', m, hr.mono_width hp hw, step_halt hpc, rfl⟩

/-- Word-size monotonicity for halting executions with final data from `State.init`. -/
theorem HaltsState.mono_width_init {input : List (BitVec w)} (hlen : input.length < 2 ^ w)
    (h : HaltsState S w p (State.init input hlen) d val n) (hp : p.WidthMono S) (hw : w ≤ w') :
    HaltsState S w' p
      (State.init (input.map (BitVec.setWidth w'))
        (by simpa only [List.length_map] using
          hlen.trans_le (Nat.pow_le_pow_right Nat.two_pos hw)))
      (d.setWidth w') (val.setWidth w') n :=
  State.setWidth_init input hlen hw ▸ h.mono_width hp hw

/-- Word-size monotonicity for scalar halting executions. -/
theorem Halts.mono_width (h : Halts S w p s val n) (hp : p.WidthMono S) (hw : w ≤ w') :
    Halts S w' p (s.setWidth w') (val.setWidth w') n :=
  let ⟨d, hd⟩ := h
  ⟨d.setWidth w', hd.mono_width hp hw⟩

/-- Word-size monotonicity for scalar halting executions from `State.init`. -/
theorem Halts.mono_width_init {input : List (BitVec w)} (hlen : input.length < 2 ^ w)
    (h : Halts S w p (State.init input hlen) val n) (hp : p.WidthMono S) (hw : w ≤ w') :
    Halts S w' p
      (State.init (input.map (BitVec.setWidth w'))
        (by simpa only [List.length_map] using
          hlen.trans_le (Nat.pow_le_pow_right Nat.two_pos hw)))
      (val.setWidth w') n :=
  State.setWidth_init input hlen hw ▸ h.mono_width hp hw

end MonoWidth

/-! ## Semantic refinement -/

section Refinement

variable {S₁ S₂ : Semantics σ} {p : Program σ r} {s t : State w r} {d : Data w r}
  {val : BitVec w} {n : ℕ}

/-- A continuing transition is preserved unconditionally under semantic refinement. -/
theorem Next.of_refines (h : Next S₁ w p s t) (href : S₁.Refines S₂) : Next S₂ w p s t := by
  cases h using Next.casesOn with
  | const dst val hpc hv => exact Next.of_const hpc hv
  | copy dst src hpc => exact Next.of_copy hpc
  | alu f dst args val hpc hf => exact Next.of_alu hpc (href hf)
  | load dst addr hpc => exact Next.of_load hpc
  | store addr src hpc => exact Next.of_store hpc
  | jump target hpc => exact Next.of_jump hpc
  | branch c target hpc => exact Next.of_branch hpc

/-- Multi-step runs are preserved unconditionally under semantic refinement. -/
theorem Runs.of_refines (h : Runs S₁ w p s t n) (href : S₁.Refines S₂) : Runs S₂ w p s t n :=
  h.map id fun _ _ hstep => hstep.of_refines href

/-- Halting executions (with final data, output, and exact step count) are preserved
unconditionally under semantic refinement. -/
theorem HaltsState.of_refines (h : HaltsState S₁ w p s d val n) (href : S₁.Refines S₂) :
    HaltsState S₂ w p s d val n := by
  obtain ⟨t, m, hr, ht, rfl⟩ := h
  exact ⟨t, m, hr.of_refines href, step_eq_halt_iff.2 (step_eq_halt_iff.1 ht), rfl⟩

/-- Scalar halting executions are preserved unconditionally under semantic refinement. -/
theorem Halts.of_refines (h : Halts S₁ w p s val n) (href : S₁.Refines S₂) :
    Halts S₂ w p s val n :=
  let ⟨d, hd⟩ := h
  ⟨d, hd.of_refines href⟩

end Refinement

end Cslib.WordRAM
