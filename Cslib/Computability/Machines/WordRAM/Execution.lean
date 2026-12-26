/-
Copyright (c) 2026 Erik Demaine, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Samuel Schlesinger
-/

module

public import Cslib.Computability.Machines.WordRAM.Defs
public import Mathlib.Order.RelSeries

/-!
# Operational semantics of word RAMs

Unit-cost operational semantics following [Cormen, Leiserson, Rivest and Stein][CLRS2009],
Section 2.2 and [MIT–ULB CompGeom Group][Tromino2025]. Every executed step costs `1`, including
the final stopping step (halt, faulting instruction, or out-of-bounds fetch); preparing `Data.init`
and inspecting final memory or output are uncharged calling conventions.

* `step` continues to a successor state (`Outcome.next`) or stops with a `Terminal` outcome
  (`Terminal.halt` retaining final data and scalar output, or `Terminal.fault`).
* `RunPath` is a `RelSeries` of continuing steps (`Next`). Determinism gives uniqueness of
  terminal outcomes and exact instruction counts (`Terminates.unique`).
* `Terminates.of_refines` preserves halting executions under semantic refinement.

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

/-- Terminal outcome of a word-RAM execution: either halting (retaining final registers and memory
alongside the scalar output word) or faulting. -/
inductive Terminal (w r : ℕ) where
  /-- Execution halts with final data `data` and scalar output `val`. -/
  | halt (data : Data w r) (val : BitVec w)
  /-- Execution faults (out-of-bounds fetch, undefined operation, or overflow). -/
  | fault

/-- Outcome of executing a single instruction at word width `w`: either continuing to a successor
state or stopping with a `Terminal` outcome. -/
inductive Outcome (w r : ℕ) where
  /-- Execution continues in state `s`. -/
  | next (s : State w r)
  /-- Execution terminates with `out`. -/
  | stop (out : Terminal w r)

/-- Execute one instruction of program `p` under semantics `S` at word width `w`. Fetching past
the end of `p` or applying an ALU operation that returns `none` faults. -/
def step (S : Semantics σ) (w : ℕ) (p : Program σ r) (s : State w r) : Outcome w r :=
  match p[s.pc]? with
  | none => .stop .fault
  | some (.copy dst src) =>
    .next ⟨s.pc + 1, s.data.setReg dst (s.data.regs src)⟩
  | some (.alu f dst args) =>
    match S.interp w f (s.data.regs ∘ args) with
    | some val => .next ⟨s.pc + 1, s.data.setReg dst val⟩
    | none => .stop .fault
  | some (.load dst addr) =>
    .next ⟨s.pc + 1, s.data.setReg dst (s.data.mem (s.data.regs addr))⟩
  | some (.store addr src) =>
    .next ⟨s.pc + 1, s.data.setMem (s.data.regs addr) (s.data.regs src)⟩
  | some (.jump target) =>
    .next ⟨target, s.data⟩
  | some (.branch c target) =>
    .next ⟨if c.Holds s.data then target else s.pc + 1, s.data⟩
  | some (.halt i) =>
    .stop (.halt s.data (s.data.regs i))

section Step

variable {S : Semantics σ} {p : Program σ r} {s : State w r}

/-- Stepping past the end of `p` faults. -/
theorem step_of_length_le (h : p.length ≤ s.pc) : step S w p s = .stop .fault := by
  simp [step, List.getElem?_eq_none h]

/-- Stepping on `alu f dst args` faults if `f` returns `none`. -/
theorem step_alu_fault {f : σ.Op} {dst : Fin r} {args : Fin (σ.Arity f) → Fin r}
    (hp : p[s.pc]? = some (.alu f dst args))
    (hf : S.interp w f (s.data.regs ∘ args) = none) :
    step S w p s = .stop .fault := by
  simp only [step, hp, hf]

/-- Stepping on `halt i` halts with `s.data` and output `s.data.regs i`. -/
theorem step_halt {i : Fin r} (hp : p[s.pc]? = some (.halt i)) :
    step S w p s = .stop (.halt s.data (s.data.regs i)) := by
  simp only [step, hp]

/-- Characterization of halting steps. -/
theorem step_eq_halt_iff {d : Data w r} {val : BitVec w} :
    step S w p s = .stop (.halt d val) ↔
      d = s.data ∧ ∃ i, p[s.pc]? = some (.halt i) ∧ s.data.regs i = val := by
  constructor
  · intro h
    unfold step at h
    split at h <;> try cases h
    · split at h <;> cases h
    · next i hpc => exact ⟨rfl, i, hpc, rfl⟩
  · rintro ⟨rfl, i, hpc, rfl⟩
    exact step_halt hpc

end Step

/-! ## Continuing transitions, computation paths, and termination -/

/-- Single-step continuing transition relation: one step of `p` under `S` at word width `w` leads
from `s` to `t`. -/
def Next (S : Semantics σ) (w : ℕ) (p : Program σ r) (s t : State w r) : Prop :=
  step S w p s = .next t

namespace Next

variable {S : Semantics σ} {p : Program σ r} {s t : State w r}

/-- `Next S w p` is deterministic: each state has at most one successor. -/
theorem deterministic : Relator.RightUnique (Next S w p) :=
  fun _ _ _ h₁ h₂ => Outcome.next.inj (h₁.symm.trans h₂)

/-- `Next` introduction for `copy`. -/
theorem of_copy {dst src : Fin r} (hp : p[s.pc]? = some (.copy dst src)) :
    Next S w p s ⟨s.pc + 1, s.data.setReg dst (s.data.regs src)⟩ := by
  simp only [Next, step, hp]

/-- `Next` introduction for `alu`. -/
theorem of_alu {f : σ.Op} {dst : Fin r} {args : Fin (σ.Arity f) → Fin r} {val : BitVec w}
    (hp : p[s.pc]? = some (.alu f dst args))
    (hf : S.interp w f (s.data.regs ∘ args) = some val) :
    Next S w p s ⟨s.pc + 1, s.data.setReg dst val⟩ := by
  simp only [Next, step, hp, hf]

/-- `Next` introduction for `load`. -/
theorem of_load {dst addr : Fin r} (hp : p[s.pc]? = some (.load dst addr)) :
    Next S w p s ⟨s.pc + 1, s.data.setReg dst (s.data.mem (s.data.regs addr))⟩ := by
  simp only [Next, step, hp]

/-- `Next` introduction for `store`. -/
theorem of_store {addr src : Fin r} (hp : p[s.pc]? = some (.store addr src)) :
    Next S w p s ⟨s.pc + 1, s.data.setMem (s.data.regs addr) (s.data.regs src)⟩ := by
  simp only [Next, step, hp]

/-- `Next` introduction for `jump`. -/
theorem of_jump {target : ℕ} (hp : p[s.pc]? = some (.jump target)) :
    Next S w p s ⟨target, s.data⟩ := by
  simp only [Next, step, hp]

/-- `Next` introduction for `branch`. -/
theorem of_branch {c : Cond r} {target : ℕ} (hp : p[s.pc]? = some (.branch c target)) :
    Next S w p s ⟨if c.Holds s.data then target else s.pc + 1, s.data⟩ := by
  simp only [Next, step, hp]

/-- `Next` introduction for a taken `branch`. -/
theorem of_branch_pos {c : Cond r} {target : ℕ} (hp : p[s.pc]? = some (.branch c target))
    (hc : c.Holds s.data) : Next S w p s ⟨target, s.data⟩ := by
  simp only [Next, step, hp, hc, ↓reduceIte]

/-- `Next` introduction for a fall-through `branch`. -/
theorem of_branch_neg {c : Cond r} {target : ℕ} (hp : p[s.pc]? = some (.branch c target))
    (hc : ¬c.Holds s.data) : Next S w p s ⟨s.pc + 1, s.data⟩ := by
  simp only [Next, step, hp, hc, ↓reduceIte]

end Next

/-- A nonempty sequence of states connected by continuing machine steps. -/
abbrev RunPath (S : Semantics σ) (w : ℕ) (p : Program σ r) :=
  RelSeries (α := State w r) {(s, t) | Next S w p s t}

namespace RunPath

variable {S : Semantics σ} {p : Program σ r}

/-- Two continuing paths from the same starting state agree at every shared step index. -/
theorem apply_eq_of_head_eq {q₁ q₂ : RunPath S w p} (hhead : q₁.head = q₂.head)
    (i : ℕ) (h₁ : i ≤ q₁.length) (h₂ : i ≤ q₂.length) :
    q₁ ⟨i, Nat.lt_succ_of_le h₁⟩ = q₂ ⟨i, Nat.lt_succ_of_le h₂⟩ := by
  induction i with
  | zero => exact hhead
  | succ i ih =>
    exact Next.deterministic (q₁.step ⟨i, h₁⟩)
      (ih (Nat.le_of_succ_le h₁) (Nat.le_of_succ_le h₂) ▸ q₂.step ⟨i, h₂⟩)

/-- Two continuing paths from the same starting state that end at states with no outgoing
transition are equal. -/
theorem eq_of_terminal {q₁ q₂ : RunPath S w p} (hhead : q₁.head = q₂.head)
    (h₁ : ∀ v, ¬Next S w p q₁.last v) (h₂ : ∀ v, ¬Next S w p q₂.last v) :
    q₁ = q₂ := by
  have hle : ∀ {a b : RunPath S w p}, a.head = b.head → (∀ v, ¬Next S w p a.last v) →
      b.length ≤ a.length := fun {a b} hab ha => by
    by_contra! hlt
    exact ha _ (apply_eq_of_head_eq hab a.length le_rfl hlt.le ▸ b.step ⟨a.length, hlt⟩)
  have hlen : q₁.length = q₂.length := le_antisymm (hle hhead.symm h₂) (hle hhead h₁)
  exact RelSeries.ext hlen (funext fun i =>
    apply_eq_of_head_eq hhead i (Nat.le_of_lt_succ i.isLt) (hlen ▸ Nat.le_of_lt_succ i.isLt))

end RunPath

/-- `Terminates S w p s out n`: running `p` under `S` at word width `w` from `s` terminates with
`out` (either `.halt d val` or `.fault`) after `n` steps, including the final stopping step (halt,
faulting instruction, or out-of-bounds fetch). -/
def Terminates (S : Semantics σ) (w : ℕ) (p : Program σ r) (s : State w r) (out : Terminal w r)
    (n : ℕ) : Prop :=
  ∃ q : RunPath S w p, q.head = s ∧ step S w p q.last = .stop out ∧ n = q.length + 1

namespace Terminates

variable {S : Semantics σ} {p : Program σ r} {s t : State w r}
  {out out' : Terminal w r} {n n' : ℕ}

/-- A state that immediately stops does so in `1` step. -/
theorem of_step (h : step S w p s = .stop out) : Terminates S w p s out 1 :=
  ⟨.singleton _ s, rfl, h, rfl⟩

/-- Prepending a continuing transition increments the termination step count by `1`. -/
theorem head (h : Next S w p s t) (ht : Terminates S w p t out n) :
    Terminates S w p s out (n + 1) := by
  obtain ⟨q, rfl, hstop, rfl⟩ := ht
  exact ⟨q.cons s h, rfl, by simpa using hstop, by simp⟩

/-- Prepending a continuing path adds its length to the termination step count. -/
theorem of_path (q : RunPath S w p) (ht : Terminates S w p q.last out n) :
    Terminates S w p q.head out (q.length + n) := by
  obtain ⟨q', hhead, hstop, rfl⟩ := ht
  exact ⟨q.smash q' hhead.symm, RelSeries.head_smash _, by simpa using hstop,
    by simp [Nat.add_assoc]⟩

/-- Determinism of termination: the terminal outcome (halting data and output, or fault) and exact
step count are unique. -/
theorem unique (h : Terminates S w p s out n) (h' : Terminates S w p s out' n') :
    out = out' ∧ n = n' := by
  obtain ⟨q, rfl, hstop, rfl⟩ := h
  obtain ⟨q', hhead, hstop', rfl⟩ := h'
  obtain rfl : q = q' := RunPath.eq_of_terminal hhead.symm
    (fun _ hv => by cases hstop.symm.trans hv) (fun _ hv => by cases hstop'.symm.trans hv)
  exact ⟨Outcome.stop.inj (hstop.symm.trans hstop'), rfl⟩

end Terminates

/-! ## Semantic refinement -/

section Refinement

variable {S₁ S₂ : Semantics σ} {p : Program σ r} {s t : State w r} {d : Data w r}
  {val : BitVec w} {n : ℕ}

/-- A continuing transition is preserved under semantic refinement. -/
theorem Next.of_refines (h : Next S₁ w p s t) (href : S₁.Refines S₂) : Next S₂ w p s t := by
  unfold Next step at h ⊢
  cases hpc : p[s.pc]? with
  | none => simp [hpc] at h
  | some instr =>
    cases instr with
    | alu f dst args =>
      simp only [hpc] at h ⊢
      cases hf : S₁.interp w f (s.data.regs ∘ args) with
      | none => simp [hf] at h
      | some val =>
        simp only [hf] at h
        simpa only [href hf] using h
    | copy _ _ | load _ _ | store _ _ | jump _ | branch _ _ | halt _ =>
      simpa only [hpc] using h

/-- Halting executions (with final data, output, and exact step count) are preserved under
semantic refinement. -/
theorem Terminates.of_refines (h : Terminates S₁ w p s (.halt d val) n) (href : S₁.Refines S₂) :
    Terminates S₂ w p s (.halt d val) n := by
  obtain ⟨q, rfl, ht, rfl⟩ := h
  exact ⟨q.map ⟨id, fun hstep => hstep.of_refines href⟩, rfl,
    step_eq_halt_iff.2 (step_eq_halt_iff.1 ht), rfl⟩

end Refinement

end Cslib.WordRAM
