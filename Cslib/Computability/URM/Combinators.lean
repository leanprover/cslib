/-
Copyright (c) 2026 Coleman Maher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Coleman Maher
-/

module

public import Cslib.Computability.URM.StandardForm

/-! # URM Program Combinators

This file develops compositional semantics and program combinators for Unlimited Register
Machines (URMs), following [Cutland1980]:

- `evalRegs p r`: partial register-bank semantics of running `p` from `⟨0, r⟩`.
- `Program.seq p q`: sequential composition of programs via `toStandardForm` and `shiftJumps`,
  with exact monadic semantics `evalRegs (p.seq q) r = (evalRegs p r).bind (evalRegs q)`.
- `Program.shiftRegisters`: register-relocation semantics (`evalRegs_shiftRegisters`), proving that
  shifting a program by `k` leaves all registers `< k` untouched.
- `Program.clearRange`, `Program.loadInputs`, `Program.callSubroutine`: safe subroutine invocation
  preserving all registers `< scratch` other than `outReg`.
- `Program.whileNe r₁ r₂ body`: conditional loop `while R[r₁] ≠ R[r₂] do body`, characterized by
  its unfolding equation (`evalRegs_whileNe_eq`) and finite iteration (`mem_evalRegs_whileNe_iff`).

## References

* [N.J. Cutland, *Computability: An Introduction to Recursive Function Theory*][Cutland1980]
-/

@[expose] public section

namespace Cslib.URM

/-! ## Register-Bank Semantics -/

/-- A program halts from arbitrary starting registers `r` if execution from `⟨0, r⟩` reaches a
halted state. -/
def HaltsFrom (p : Program) (r : Regs) : Prop :=
  ∃ s, Steps p ⟨0, r⟩ s ∧ s.isHalted p

/-- Partial register-bank semantics: runs `p` starting at `⟨0, r⟩` and returns the final register
bank if execution halts. -/
noncomputable def evalRegs (p : Program) (r : Regs) : Part Regs :=
  ⟨HaltsFrom p r, fun h => (Classical.choose h).regs⟩

/-- Membership characterization of `evalRegs`. -/
theorem mem_evalRegs_iff {p : Program} {r r' : Regs} :
    r' ∈ evalRegs p r ↔ ∃ s, Steps p ⟨0, r⟩ s ∧ s.isHalted p ∧ s.regs = r' := by
  constructor
  · rintro ⟨hdom, rfl⟩
    have hspec := Classical.choose_spec hdom
    exact ⟨Classical.choose hdom, hspec.1, hspec.2, rfl⟩
  · rintro ⟨s, hsteps, hhalted, rfl⟩
    have hdom : HaltsFrom p r := ⟨s, hsteps, hhalted⟩
    refine ⟨hdom, ?_⟩
    have hspec := Classical.choose_spec hdom
    have heq := Steps.eq_of_halts hspec.1 hspec.2 hsteps hhalted
    exact congrArg State.regs heq

/-- `evalRegs` domain coincides with `HaltsFrom`. -/
theorem evalRegs_dom_iff {p : Program} {r : Regs} :
    (evalRegs p r).Dom ↔ HaltsFrom p r := Iff.rfl

/-- `eval p inputs` is obtained by extracting register `0` from `evalRegs p (Regs.ofInputs inputs)`.
-/
theorem eval_eq_evalRegs_output (p : Program) (inputs : List ℕ) :
    eval p inputs = (evalRegs p (Regs.ofInputs inputs)).map Regs.output := by
  apply Part.ext
  intro v
  rw [← Part.eq_some_iff, ← haltsWithResult_iff_eval, Part.mem_map_iff]
  constructor
  · rintro ⟨s, hsteps, hhalted, hv⟩
    exact ⟨s.regs, mem_evalRegs_iff.mpr ⟨s, hsteps, hhalted, rfl⟩, hv⟩
  · rintro ⟨r', hr', rfl⟩
    obtain ⟨s, hsteps, hhalted, rfl⟩ := mem_evalRegs_iff.mp hr'
    exact ⟨s, hsteps, hhalted, rfl⟩

/-- Converting a program to standard form preserves register-bank semantics. -/
theorem evalRegs_toStandardForm (p : Program) (r : Regs) :
    evalRegs p.toStandardForm r = evalRegs p r := by
  apply Part.ext
  intro r'
  rw [mem_evalRegs_iff, mem_evalRegs_iff]
  constructor
  · rintro ⟨s, hsteps, hhalted, rfl⟩
    obtain ⟨s₂, hsteps₂, hhalted₂, hregs⟩ := Steps.from_toStandardForm_halts hsteps hhalted
    exact ⟨s₂, hsteps₂, hhalted₂, hregs.symm⟩
  · rintro ⟨s, hsteps, hhalted, rfl⟩
    obtain ⟨s₂, hsteps₂, hhalted₂, hregs⟩ := Steps.toStandardForm_halts hsteps hhalted
    exact ⟨s₂, hsteps₂, hhalted₂, hregs.symm⟩

/-- Standard-form programs never overshoot `p.length` in a single step. -/
theorem Step.pc_le_of_isStandardForm {p : Program} (hp : p.IsStandardForm) {s s' : State}
    (hstep : Step p s s') : s'.pc ≤ p.length := by
  cases hstep with
  | zero h | succ h | transfer h | jump_ne h _ =>
    have hlt : s.pc < p.length := (List.getElem?_eq_some_iff.mp h).1
    dsimp only
    omega
  | jump_eq h _ =>
    have hmem := List.mem_of_getElem? h
    exact hp _ hmem

/-- Standard-form programs starting at `pc ≤ p.length` stay at `pc ≤ p.length`. -/
theorem Steps.pc_le_of_isStandardForm {p : Program} (hp : p.IsStandardForm) {s s' : State}
    (hpc : s.pc ≤ p.length) (hsteps : Steps p s s') : s'.pc ≤ p.length := by
  induction hsteps using Relation.ReflTransGen.head_induction_on with
  | refl => exact hpc
  | head hstep _ ih => exact ih (Step.pc_le_of_isStandardForm hp hstep)

/-- A halted state reached by a standard-form program from `⟨0, r⟩` has `pc = p.length`. -/
theorem Steps.pc_eq_of_isStandardForm_halted {p : Program} (hp : p.IsStandardForm) {r : Regs}
    {s : State} (hsteps : Steps p ⟨0, r⟩ s) (hhalted : s.isHalted p) :
    s.pc = p.length :=
  Nat.le_antisymm (Steps.pc_le_of_isStandardForm hp (Nat.zero_le _) hsteps) hhalted

/-! ## Single-Instruction Semantics -/

/-- The empty program halts immediately without modifying registers. -/
@[simp]
theorem evalRegs_nil (r : Regs) : evalRegs [] r = Part.some r := by
  rw [Part.eq_some_iff, mem_evalRegs_iff]
  exact ⟨⟨0, r⟩, .refl, Nat.le_refl 0, rfl⟩

/-- Register-bank semantics of `[Instr.Z n]`. -/
@[simp]
theorem evalRegs_Z (n : ℕ) (r : Regs) : evalRegs [Instr.Z n] r = Part.some (r.write n 0) := by
  rw [Part.eq_some_iff, mem_evalRegs_iff]
  exact ⟨⟨1, r.write n 0⟩, .single (Step.zero rfl), Nat.le_refl 1, rfl⟩

/-- Register-bank semantics of `[Instr.S n]`. -/
@[simp]
theorem evalRegs_S (n : ℕ) (r : Regs) :
    evalRegs [Instr.S n] r = Part.some (r.write n (r.read n + 1)) := by
  rw [Part.eq_some_iff, mem_evalRegs_iff]
  exact ⟨⟨1, r.write n (r.read n + 1)⟩, .single (Step.succ rfl), Nat.le_refl 1, rfl⟩

/-- Register-bank semantics of `[Instr.T m n]`. -/
@[simp]
theorem evalRegs_T (m n : ℕ) (r : Regs) :
    evalRegs [Instr.T m n] r = Part.some (r.write n (r.read m)) := by
  rw [Part.eq_some_iff, mem_evalRegs_iff]
  exact ⟨⟨1, r.write n (r.read m)⟩, .single (Step.transfer rfl), Nat.le_refl 1, rfl⟩

/-! ## Register Locality (`maxRegister` Congruence) -/

/-- Single-step execution depends only on registers `≤ p.maxRegister`. -/
theorem Step.congr_le_maxRegister {p : Program} {s₁ s₂ s₁' : State}
    (hpc : s₁.pc = s₂.pc)
    (hagree : ∀ i ≤ p.maxRegister, s₁.regs i = s₂.regs i)
    (hstep : Step p s₁ s₁') :
    ∃ s₂', Step p s₂ s₂' ∧ s₁'.pc = s₂'.pc ∧
      ∀ i ≤ p.maxRegister, s₁'.regs i = s₂'.regs i := by
  cases hstep with
  | @zero n h =>
    have hmem : Instr.Z n ∈ p := List.mem_of_getElem? h
    have hle : n ≤ p.maxRegister := Program.mem_maxRegister hmem
    refine ⟨⟨s₂.pc + 1, s₂.regs.write n 0⟩, Step.zero (hpc ▸ h), by dsimp only; omega,
      fun i hi => ?_⟩
    by_cases hin : i = n
    · subst hin; simp [Regs.write]
    · simp only [Regs.write, Function.update_of_ne hin]; exact hagree i hi
  | @succ n h =>
    have hmem : Instr.S n ∈ p := List.mem_of_getElem? h
    have hle : n ≤ p.maxRegister := Program.mem_maxRegister hmem
    refine ⟨⟨s₂.pc + 1, s₂.regs.write n (s₂.regs.read n + 1)⟩,
      Step.succ (hpc ▸ h), by dsimp only; omega, fun i hi => ?_⟩
    by_cases hin : i = n
    · subst hin; simp [Regs.write, Regs.read, hagree i hle]
    · simp only [Regs.write, Function.update_of_ne hin]; exact hagree i hi
  | @transfer m n h =>
    have hmem : Instr.T m n ∈ p := List.mem_of_getElem? h
    have hmax : max m n ≤ p.maxRegister := Program.mem_maxRegister hmem
    have hm : m ≤ p.maxRegister := le_trans (le_max_left m n) hmax
    refine ⟨⟨s₂.pc + 1, s₂.regs.write n (s₂.regs.read m)⟩,
      Step.transfer (hpc ▸ h), by dsimp only; omega, fun i hi => ?_⟩
    by_cases hin : i = n
    · subst hin; simp [Regs.write, Regs.read, hagree m hm]
    · simp only [Regs.write, Function.update_of_ne hin]; exact hagree i hi
  | @jump_eq m n q h heq =>
    have hmem : Instr.J m n q ∈ p := List.mem_of_getElem? h
    have hmax : max m n ≤ p.maxRegister := Program.mem_maxRegister hmem
    have hm : m ≤ p.maxRegister := le_trans (le_max_left m n) hmax
    have hn : n ≤ p.maxRegister := le_trans (le_max_right m n) hmax
    have heq₂ : s₂.regs.read m = s₂.regs.read n := by
      simp only [Regs.read, ← hagree m hm, ← hagree n hn]; exact heq
    exact ⟨⟨q, s₂.regs⟩, Step.jump_eq (hpc ▸ h) heq₂, rfl, hagree⟩
  | @jump_ne m n q h hne =>
    have hmem : Instr.J m n q ∈ p := List.mem_of_getElem? h
    have hmax : max m n ≤ p.maxRegister := Program.mem_maxRegister hmem
    have hm : m ≤ p.maxRegister := le_trans (le_max_left m n) hmax
    have hn : n ≤ p.maxRegister := le_trans (le_max_right m n) hmax
    have hne₂ : s₂.regs.read m ≠ s₂.regs.read n := by
      simp only [Regs.read, ← hagree m hm, ← hagree n hn]; exact hne
    exact ⟨⟨s₂.pc + 1, s₂.regs⟩, Step.jump_ne (hpc ▸ h) hne₂, by dsimp only; omega, hagree⟩

/-- Multi-step execution depends only on registers `≤ p.maxRegister`. -/
theorem Steps.congr_le_maxRegister {p : Program} {s₁ s₂ s₁' : State}
    (hpc : s₁.pc = s₂.pc)
    (hagree : ∀ i ≤ p.maxRegister, s₁.regs i = s₂.regs i)
    (hsteps : Steps p s₁ s₁') :
    ∃ s₂', Steps p s₂ s₂' ∧ s₁'.pc = s₂'.pc ∧
      ∀ i ≤ p.maxRegister, s₁'.regs i = s₂'.regs i := by
  induction hsteps using Relation.ReflTransGen.head_induction_on generalizing s₂ with
  | refl => exact ⟨s₂, .refl, hpc, hagree⟩
  | head hstep _ ih =>
    obtain ⟨s₂_mid, hstep₂, hpc_mid, hagree_mid⟩ :=
      Step.congr_le_maxRegister hpc hagree hstep
    obtain ⟨s₂', hsteps₂, hpc', hagree'⟩ := ih hpc_mid hagree_mid
    exact ⟨s₂', .head hstep₂ hsteps₂, hpc', hagree'⟩

/-- Two starting register banks that agree on all registers `≤ p.maxRegister` produce the same
output (in register `0`) under `p`. -/
theorem evalRegs_map_output_congr {p : Program} {r₁ r₂ : Regs}
    (hagree : ∀ i ≤ p.maxRegister, r₁ i = r₂ i) :
    (evalRegs p r₁).map Regs.output = (evalRegs p r₂).map Regs.output := by
  apply Part.ext
  intro v
  simp only [Part.mem_map_iff, mem_evalRegs_iff]
  constructor
  · rintro ⟨_, ⟨s₁, hsteps₁, hhalted₁, rfl⟩, rfl⟩
    obtain ⟨s₂, hsteps₂, hpc, hagree'⟩ :=
      Steps.congr_le_maxRegister (s₁ := ⟨0, r₁⟩) (s₂ := ⟨0, r₂⟩) rfl hagree hsteps₁
    have hhalted₂ : s₂.isHalted p := by rw [State.isHalted, ← hpc]; exact hhalted₁
    exact ⟨s₂.regs, ⟨s₂, hsteps₂, hhalted₂, rfl⟩, (hagree' 0 (Nat.zero_le _)).symm⟩
  · rintro ⟨_, ⟨s₂, hsteps₂, hhalted₂, rfl⟩, rfl⟩
    obtain ⟨s₁, hsteps₁, hpc, hagree'⟩ :=
      Steps.congr_le_maxRegister (s₁ := ⟨0, r₂⟩) (s₂ := ⟨0, r₁⟩) rfl
        (fun i hi => (hagree i hi).symm) hsteps₂
    have hhalted₁ : s₁.isHalted p := by rw [State.isHalted, ← hpc]; exact hhalted₂
    exact ⟨s₁.regs, ⟨s₁, hsteps₁, hhalted₁, rfl⟩, (hagree' 0 (Nat.zero_le _)).symm⟩

/-! ## Sequential Composition -/

namespace Program

/-- Sequential composition of two URM programs: normalize both to standard form, shift the jump
targets of the second program by the length of the first, and concatenate. -/
def seq (p q : Program) : Program :=
  p.toStandardForm ++ q.toStandardForm.shiftJumps p.length

/-- Shifting jumps preserves program length. -/
@[simp]
theorem shiftJumps_length (p : Program) (offset : ℕ) :
    (p.shiftJumps offset).length = p.length := by
  simp [shiftJumps]

/-- Indexing into `p.shiftJumps offset`. -/
theorem getElem?_shiftJumps (p : Program) (offset i : ℕ) :
    (p.shiftJumps offset)[i]? = (p[i]?).map (Instr.shiftJumps offset) := by
  simp [shiftJumps]

/-- Sequential composition produces a standard-form program. -/
theorem seq_isStandardForm (p q : Program) : (p.seq q).IsStandardForm := by
  intro instr hmem
  simp only [seq, List.length_append, toStandardForm_length, shiftJumps_length,
    List.mem_append] at hmem ⊢
  rcases hmem with hmem | hmem
  · exact (p.toStandardForm_isStandardForm instr hmem).mono
      (by rw [toStandardForm_length]; exact Nat.le_add_right _ _)
  · simp only [shiftJumps, List.mem_map] at hmem
    obtain ⟨orig, horig, rfl⟩ := hmem
    have hq := q.toStandardForm_isStandardForm orig horig
    rw [toStandardForm_length] at hq
    exact hq.shiftJumps

end Program

private theorem step_append_shiftJumps_left {p q : Program} {s s' : State}
    (hstep : Step p s s') :
    Step (p ++ q.shiftJumps p.length) s s' := by
  cases hstep with
  | zero h =>
    have hlt := (List.getElem?_eq_some_iff.mp h).1
    exact Step.zero (by rw [List.getElem?_append_left hlt]; exact h)
  | succ h =>
    have hlt := (List.getElem?_eq_some_iff.mp h).1
    exact Step.succ (by rw [List.getElem?_append_left hlt]; exact h)
  | transfer h =>
    have hlt := (List.getElem?_eq_some_iff.mp h).1
    exact Step.transfer (by rw [List.getElem?_append_left hlt]; exact h)
  | jump_eq h heq =>
    have hlt := (List.getElem?_eq_some_iff.mp h).1
    exact Step.jump_eq (by rw [List.getElem?_append_left hlt]; exact h) heq
  | jump_ne h hne =>
    have hlt := (List.getElem?_eq_some_iff.mp h).1
    exact Step.jump_ne (by rw [List.getElem?_append_left hlt]; exact h) hne

private theorem step_of_append_shiftJumps_lt {p q : Program} {s s' : State}
    (hlt : s.pc < p.length) (hstep : Step (p ++ q.shiftJumps p.length) s s') :
    Step p s s' := by
  cases hstep with
  | zero h => rw [List.getElem?_append_left hlt] at h; exact Step.zero h
  | succ h => rw [List.getElem?_append_left hlt] at h; exact Step.succ h
  | transfer h => rw [List.getElem?_append_left hlt] at h; exact Step.transfer h
  | jump_eq h heq => rw [List.getElem?_append_left hlt] at h; exact Step.jump_eq h heq
  | jump_ne h hne => rw [List.getElem?_append_left hlt] at h; exact Step.jump_ne h hne

private theorem step_append_shiftJumps_right {p q : Program} {s s' : State}
    (hstep : Step q s s') :
    Step (p ++ q.shiftJumps p.length) ⟨s.pc + p.length, s.regs⟩ ⟨s'.pc + p.length, s'.regs⟩ := by
  have hget : ∀ {instr}, q[s.pc]? = some instr →
      (p ++ q.shiftJumps p.length)[s.pc + p.length]? = some (instr.shiftJumps p.length) := by
    intro instr h
    rw [List.getElem?_append_right (Nat.le_add_left _ _), Nat.add_sub_cancel,
      Program.getElem?_shiftJumps, h]
    rfl
  cases hstep with
  | zero h =>
    have hs := Step.zero (s := ⟨s.pc + p.length, s.regs⟩) (hget h)
    rwa [show s.pc + 1 + p.length = s.pc + p.length + 1 by omega]
  | succ h =>
    have hs := Step.succ (s := ⟨s.pc + p.length, s.regs⟩) (hget h)
    rwa [show s.pc + 1 + p.length = s.pc + p.length + 1 by omega]
  | transfer h =>
    have hs := Step.transfer (s := ⟨s.pc + p.length, s.regs⟩) (hget h)
    rwa [show s.pc + 1 + p.length = s.pc + p.length + 1 by omega]
  | jump_eq h heq =>
    exact Step.jump_eq (s := ⟨s.pc + p.length, s.regs⟩) (hget h) heq
  | jump_ne h hne =>
    have hs := Step.jump_ne (s := ⟨s.pc + p.length, s.regs⟩) (hget h) hne
    rwa [show s.pc + 1 + p.length = s.pc + p.length + 1 by omega]

private theorem step_of_append_shiftJumps_ge {p q : Program} {s s' : State}
    (hge : p.length ≤ s.pc) (hstep : Step (p ++ q.shiftJumps p.length) s s') :
    ∃ t', Step q ⟨s.pc - p.length, s.regs⟩ t' ∧ s' = ⟨t'.pc + p.length, t'.regs⟩ := by
  have hdec : ∀ {instr}, (p ++ q.shiftJumps p.length)[s.pc]? = some instr →
      ∃ orig, q[s.pc - p.length]? = some orig ∧ orig.shiftJumps p.length = instr := by
    intro instr h
    rw [List.getElem?_append_right hge, Program.getElem?_shiftJumps] at h
    exact Option.map_eq_some_iff.mp h
  cases hstep with
  | zero h =>
    obtain ⟨orig, horig, heq⟩ := hdec h
    cases orig with
    | Z n =>
      simp only [Instr.shiftJumps, Instr.Z.injEq] at heq; subst heq
      exact ⟨⟨s.pc - p.length + 1, s.regs.write n 0⟩, Step.zero horig,
        State.ext (by dsimp only; omega) rfl⟩
    | _ => simp [Instr.shiftJumps] at heq
  | succ h =>
    obtain ⟨orig, horig, heq⟩ := hdec h
    cases orig with
    | S n =>
      simp only [Instr.shiftJumps, Instr.S.injEq] at heq; subst heq
      exact ⟨⟨s.pc - p.length + 1, s.regs.write n (s.regs.read n + 1)⟩, Step.succ horig,
        State.ext (by dsimp only; omega) rfl⟩
    | _ => simp [Instr.shiftJumps] at heq
  | transfer h =>
    obtain ⟨orig, horig, heq⟩ := hdec h
    cases orig with
    | T m n =>
      simp only [Instr.shiftJumps, Instr.T.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
      exact ⟨⟨s.pc - p.length + 1, s.regs.write n (s.regs.read m)⟩, Step.transfer horig,
        State.ext (by dsimp only; omega) rfl⟩
    | _ => simp [Instr.shiftJumps] at heq
  | jump_eq h hreg =>
    obtain ⟨orig, horig, heq⟩ := hdec h
    cases orig with
    | J m n q' =>
      simp only [Instr.shiftJumps, Instr.J.injEq] at heq; obtain ⟨rfl, rfl, rfl⟩ := heq
      exact ⟨⟨q', s.regs⟩, Step.jump_eq horig hreg, State.ext rfl rfl⟩
    | _ => simp [Instr.shiftJumps] at heq
  | jump_ne h hreg =>
    obtain ⟨orig, horig, heq⟩ := hdec h
    cases orig with
    | J m n q' =>
      simp only [Instr.shiftJumps, Instr.J.injEq] at heq; obtain ⟨rfl, rfl, rfl⟩ := heq
      exact ⟨⟨s.pc - p.length + 1, s.regs⟩, Step.jump_ne horig hreg,
        State.ext (by dsimp only; omega) rfl⟩
    | _ => simp [Instr.shiftJumps] at heq

private theorem steps_append_shiftJumps_left {p q : Program} {s s' : State}
    (hsteps : Steps p s s') : Steps (p ++ q.shiftJumps p.length) s s' := by
  induction hsteps using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl
  | head hstep _ ih => exact .head (step_append_shiftJumps_left hstep) ih

private theorem steps_append_shiftJumps_right {p q : Program} {s t : State}
    (hsteps : Steps q s t) :
    Steps (p ++ q.shiftJumps p.length) ⟨s.pc + p.length, s.regs⟩ ⟨t.pc + p.length, t.regs⟩ := by
  induction hsteps using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl
  | head hstep _ ih => exact .head (step_append_shiftJumps_right hstep) ih

private theorem steps_of_append_shiftJumps_ge {p q : Program} {s s' : State}
    (hge : p.length ≤ s.pc) (hsteps : Steps (p ++ q.shiftJumps p.length) s s') :
    p.length ≤ s'.pc ∧ Steps q ⟨s.pc - p.length, s.regs⟩ ⟨s'.pc - p.length, s'.regs⟩ := by
  induction hsteps using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨hge, .refl⟩
  | head hstep _ ih =>
    obtain ⟨t', ht', rfl⟩ := step_of_append_shiftJumps_ge hge hstep
    obtain ⟨hge', hrest⟩ := ih (Nat.le_add_left _ _)
    simp only [Nat.add_sub_cancel] at hrest
    exact ⟨hge', .head ht' hrest⟩

private theorem steps_append_shiftJumps_decomp {p q : Program} (hp : p.IsStandardForm)
    {s s' : State} (hle : s.pc ≤ p.length) (hge : p.length ≤ s'.pc)
    (hsteps : Steps (p ++ q.shiftJumps p.length) s s') :
    ∃ r₁, Steps p s ⟨p.length, r₁⟩ ∧ Steps q ⟨0, r₁⟩ ⟨s'.pc - p.length, s'.regs⟩ := by
  induction hsteps using Relation.ReflTransGen.head_induction_on with
  | refl =>
    have hpc : s'.pc = p.length := Nat.le_antisymm hle hge
    have hEq : s' = ⟨p.length, s'.regs⟩ := State.ext hpc rfl
    refine ⟨s'.regs, ?_, ?_⟩
    · rw [← hEq]
    · rw [hpc, Nat.sub_self]
  | head hstep hrest ih =>
    rename_i s₀ s₁
    by_cases hlt : s₀.pc < p.length
    · have hpstep : Step p s₀ s₁ := step_of_append_shiftJumps_lt hlt hstep
      have hs₁_le : s₁.pc ≤ p.length := Step.pc_le_of_isStandardForm hp hpstep
      obtain ⟨r₁, hp₁, hq₁⟩ := ih hs₁_le
      exact ⟨r₁, .head hpstep hp₁, hq₁⟩
    · have hpc : s₀.pc = p.length := by omega
      have hEq : s₀ = ⟨p.length, s₀.regs⟩ := State.ext hpc rfl
      have hge₀ : p.length ≤ s₀.pc := by omega
      have ⟨_, hqsteps⟩ := steps_of_append_shiftJumps_ge hge₀ (.head hstep hrest)
      rw [hpc, Nat.sub_self] at hqsteps
      exact ⟨s₀.regs, by rw [← hEq], hqsteps⟩

/-- Exact monadic semantics of sequential composition: `p.seq q` runs `p` to completion and then
runs `q` on the resulting registers. -/
theorem evalRegs_seq (p q : Program) (r : Regs) :
    evalRegs (p.seq q) r = (evalRegs p r).bind (evalRegs q) := by
  rw [← evalRegs_toStandardForm p r]
  have hbind : (evalRegs p.toStandardForm r).bind (evalRegs q) =
      (evalRegs p.toStandardForm r).bind (evalRegs q.toStandardForm) := by
    congr 1; funext r'; exact (evalRegs_toStandardForm q r').symm
  rw [hbind]
  apply Part.ext
  intro r₂
  rw [mem_evalRegs_iff, Part.mem_bind_iff]
  simp only [mem_evalRegs_iff]
  have hp := p.toStandardForm_isStandardForm
  have hlen : p.toStandardForm.length = p.length := p.toStandardForm_length
  have hseq : p.seq q = p.toStandardForm ++ q.toStandardForm.shiftJumps p.toStandardForm.length :=
    by simp [Program.seq, hlen]
  rw [hseq]
  constructor
  · rintro ⟨s, hsteps, hhalted, rfl⟩
    have hge : p.toStandardForm.length ≤ s.pc := by
      simp only [State.isHalted, List.length_append, Program.shiftJumps_length] at hhalted
      omega
    obtain ⟨r₁, hpsteps, hqsteps⟩ :=
      steps_append_shiftJumps_decomp hp (Nat.zero_le _) hge hsteps
    refine ⟨r₁, ⟨⟨p.toStandardForm.length, r₁⟩, hpsteps, Nat.le_refl _, rfl⟩,
      ⟨⟨s.pc - p.toStandardForm.length, s.regs⟩, hqsteps, ?_, rfl⟩⟩
    simp only [State.isHalted, List.length_append, Program.shiftJumps_length] at hhalted ⊢
    omega
  · rintro ⟨r₁, ⟨s₁, hpsteps, hphalted, rfl⟩, ⟨s₂, hqsteps, hqhalted, rfl⟩⟩
    have hs₁_pc : s₁.pc = p.toStandardForm.length :=
      Steps.pc_eq_of_isStandardForm_halted hp hpsteps hphalted
    have h1 := steps_append_shiftJumps_left (q := q.toStandardForm) hpsteps
    have h2 := steps_append_shiftJumps_right (p := p.toStandardForm) hqsteps
    simp only [Nat.zero_add] at h2
    have hs₁_eq : s₁ = ⟨p.toStandardForm.length, s₁.regs⟩ := State.ext hs₁_pc rfl
    rw [hs₁_eq] at h1
    refine ⟨⟨s₂.pc + p.toStandardForm.length, s₂.regs⟩, h1.trans h2, ?_, rfl⟩
    simp only [State.isHalted, List.length_append, Program.shiftJumps_length] at hqhalted ⊢
    omega

/-! ## Register Shifting Semantics -/

namespace Regs

/-- Shift a register bank down by `k`: views registers `k, k + 1, ...` as `0, 1, ...`. -/
def shift (k : ℕ) (r : Regs) : Regs := fun i => r (i + k)

/-- Splice two register banks at `k`: uses `lo` for registers `< k` and `hi` (shifted up by `k`)
for registers `≥ k`. -/
def splice (k : ℕ) (lo hi : Regs) : Regs := fun i => if i < k then lo i else hi (i - k)

@[simp]
theorem splice_lt (k : ℕ) (lo hi : Regs) {i : ℕ} (h : i < k) :
    splice k lo hi i = lo i := by simp [splice, h]

@[simp]
theorem splice_add (k : ℕ) (lo hi : Regs) (i : ℕ) :
    splice k lo hi (i + k) = hi i := by
  simp only [splice, show ¬ (i + k < k) by omega, ↓reduceIte, Nat.add_sub_cancel]

@[simp]
theorem shift_splice (k : ℕ) (lo hi : Regs) : shift k (splice k lo hi) = hi := by
  funext i; exact splice_add k lo hi i

@[simp]
theorem splice_self_shift (k : ℕ) (r : Regs) : splice k r (shift k r) = r := by
  funext i
  simp only [splice, shift]
  split
  · rfl
  · congr 1; omega

theorem splice_write_add (k : ℕ) (lo hi : Regs) (n v : ℕ) :
    (splice k lo hi).write (n + k) v = splice k lo (hi.write n v) := by
  funext i
  by_cases hlt : i < k
  · have hne : i ≠ n + k := by omega
    simp [write, Function.update_of_ne hne, hlt]
  · by_cases heq : i = n + k
    · subst heq; simp [write]
    · have hne' : i - k ≠ n := by omega
      simp [write, Function.update_of_ne heq, Function.update_of_ne hne', splice, hlt]

end Regs

namespace Program

/-- Shifting registers preserves program length. -/
@[simp]
theorem shiftRegisters_length (p : Program) (k : ℕ) :
    (p.shiftRegisters k).length = p.length := by
  simp [shiftRegisters]

/-- Indexing into `p.shiftRegisters k`. -/
theorem getElem?_shiftRegisters (p : Program) (k i : ℕ) :
    (p.shiftRegisters k)[i]? = (p[i]?).map (Instr.shiftRegisters k) := by
  simp [shiftRegisters]

end Program

private theorem step_shiftRegisters {p : Program} {k : ℕ} {lo : Regs} {s s' : State}
    (hstep : Step p s s') :
    Step (p.shiftRegisters k) ⟨s.pc, Regs.splice k lo s.regs⟩
      ⟨s'.pc, Regs.splice k lo s'.regs⟩ := by
  have hget : ∀ {instr}, p[s.pc]? = some instr →
      (p.shiftRegisters k)[s.pc]? = some (instr.shiftRegisters k) := by
    intro instr h; rw [Program.getElem?_shiftRegisters, h]; rfl
  cases hstep with
  | zero h =>
    have hs := Step.zero (s := ⟨s.pc, Regs.splice k lo s.regs⟩) (hget h)
    rwa [Regs.splice_write_add] at hs
  | succ h =>
    have hs := Step.succ (s := ⟨s.pc, Regs.splice k lo s.regs⟩) (hget h)
    simpa only [Regs.read, Regs.splice_add, Regs.splice_write_add] using hs
  | transfer h =>
    have hs := Step.transfer (s := ⟨s.pc, Regs.splice k lo s.regs⟩) (hget h)
    simpa only [Regs.read, Regs.splice_add, Regs.splice_write_add] using hs
  | jump_eq h heq =>
    exact Step.jump_eq (s := ⟨s.pc, Regs.splice k lo s.regs⟩) (hget h)
      (by simpa only [Regs.read, Regs.splice_add] using heq)
  | jump_ne h hne =>
    exact Step.jump_ne (s := ⟨s.pc, Regs.splice k lo s.regs⟩) (hget h)
      (by simpa only [Regs.read, Regs.splice_add] using hne)

private theorem step_of_shiftRegisters {p : Program} {k : ℕ} {s s' : State}
    (hstep : Step (p.shiftRegisters k) s s') :
    ∃ t', Step p ⟨s.pc, Regs.shift k s.regs⟩ t' ∧ s' = ⟨t'.pc, Regs.splice k s.regs t'.regs⟩ := by
  have hdec : ∀ {instr}, (p.shiftRegisters k)[s.pc]? = some instr →
      ∃ orig, p[s.pc]? = some orig ∧ orig.shiftRegisters k = instr := by
    intro instr h; rw [Program.getElem?_shiftRegisters] at h; exact Option.map_eq_some_iff.mp h
  cases hstep with
  | zero h =>
    obtain ⟨orig, horig, heq⟩ := hdec h
    cases orig with
    | Z n =>
      simp only [Instr.shiftRegisters, Instr.Z.injEq] at heq; subst heq
      refine ⟨⟨s.pc + 1, (Regs.shift k s.regs).write n 0⟩, Step.zero horig,
        State.ext rfl ?_⟩
      rw [← Regs.splice_write_add, Regs.splice_self_shift]
    | _ => simp [Instr.shiftRegisters] at heq
  | succ h =>
    obtain ⟨orig, horig, heq⟩ := hdec h
    cases orig with
    | S n =>
      simp only [Instr.shiftRegisters, Instr.S.injEq] at heq; subst heq
      refine ⟨⟨s.pc + 1, (Regs.shift k s.regs).write n ((Regs.shift k s.regs).read n + 1)⟩,
        Step.succ horig, State.ext rfl ?_⟩
      rw [← Regs.splice_write_add, Regs.splice_self_shift]; rfl
    | _ => simp [Instr.shiftRegisters] at heq
  | transfer h =>
    obtain ⟨orig, horig, heq⟩ := hdec h
    cases orig with
    | T m n =>
      simp only [Instr.shiftRegisters, Instr.T.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
      refine ⟨⟨s.pc + 1, (Regs.shift k s.regs).write n ((Regs.shift k s.regs).read m)⟩,
        Step.transfer horig, State.ext rfl ?_⟩
      rw [← Regs.splice_write_add, Regs.splice_self_shift]; rfl
    | _ => simp [Instr.shiftRegisters] at heq
  | jump_eq h hreg =>
    obtain ⟨orig, horig, heq⟩ := hdec h
    cases orig with
    | J m n q =>
      simp only [Instr.shiftRegisters, Instr.J.injEq] at heq; obtain ⟨rfl, rfl, rfl⟩ := heq
      refine ⟨⟨q, Regs.shift k s.regs⟩, Step.jump_eq horig hreg,
        State.ext rfl (Regs.splice_self_shift k s.regs).symm⟩
    | _ => simp [Instr.shiftRegisters] at heq
  | jump_ne h hreg =>
    obtain ⟨orig, horig, heq⟩ := hdec h
    cases orig with
    | J m n q =>
      simp only [Instr.shiftRegisters, Instr.J.injEq] at heq; obtain ⟨rfl, rfl, rfl⟩ := heq
      refine ⟨⟨s.pc + 1, Regs.shift k s.regs⟩, Step.jump_ne horig hreg,
        State.ext rfl (Regs.splice_self_shift k s.regs).symm⟩
    | _ => simp [Instr.shiftRegisters] at heq

private theorem steps_shiftRegisters {p : Program} {k : ℕ} {lo : Regs} {s s' : State}
    (hsteps : Steps p s s') :
    Steps (p.shiftRegisters k) ⟨s.pc, Regs.splice k lo s.regs⟩
      ⟨s'.pc, Regs.splice k lo s'.regs⟩ := by
  induction hsteps using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl
  | head hstep _ ih => exact .head (step_shiftRegisters hstep) ih

private theorem steps_of_shiftRegisters {p : Program} {k : ℕ} {s s' : State}
    (hsteps : Steps (p.shiftRegisters k) s s') :
    ∃ t', Steps p ⟨s.pc, Regs.shift k s.regs⟩ t' ∧ s' = ⟨t'.pc, Regs.splice k s.regs t'.regs⟩ := by
  induction hsteps using Relation.ReflTransGen.head_induction_on with
  | refl =>
    exact ⟨⟨s'.pc, Regs.shift k s'.regs⟩, .refl, State.ext rfl (Regs.splice_self_shift k _).symm⟩
  | head hstep _ ih =>
    rename_i s₀ s₁
    obtain ⟨t₁, ht₁, rfl⟩ := step_of_shiftRegisters hstep
    obtain ⟨t', ht', heq⟩ := ih
    simp only [Regs.shift_splice] at ht'
    refine ⟨t', .head ht₁ ht', ?_⟩
    rw [heq]
    refine State.ext rfl ?_
    funext i
    by_cases hlt : i < k
    · simp [Regs.splice, hlt]
    · simp [Regs.splice, hlt]

/-- Register-shifting semantics: `p.shiftRegisters k` runs `p` on registers `≥ k` while leaving
registers `< k` untouched. -/
theorem evalRegs_shiftRegisters (p : Program) (k : ℕ) (r : Regs) :
    evalRegs (p.shiftRegisters k) r = (evalRegs p (Regs.shift k r)).map (Regs.splice k r) := by
  apply Part.ext
  intro r'
  rw [mem_evalRegs_iff, Part.mem_map_iff]
  simp only [mem_evalRegs_iff]
  constructor
  · rintro ⟨s, hsteps, hhalted, rfl⟩
    obtain ⟨t', ht', hs_eq⟩ := steps_of_shiftRegisters hsteps
    refine ⟨t'.regs, ⟨t', ht', ?_, rfl⟩, ?_⟩
    · simp only [State.isHalted, Program.shiftRegisters_length] at hhalted ⊢
      rw [hs_eq] at hhalted; exact hhalted
    · exact (congrArg State.regs hs_eq).symm
  · rintro ⟨r₁, ⟨t', ht', hhalted, rfl⟩, rfl⟩
    have hsteps := steps_shiftRegisters (k := k) (lo := r) ht'
    rw [Regs.splice_self_shift] at hsteps
    refine ⟨⟨t'.pc, Regs.splice k r t'.regs⟩, hsteps, ?_, rfl⟩
    simpa only [State.isHalted, Program.shiftRegisters_length] using hhalted

/-! ## Safe Subroutine Invocation -/

namespace Program

private theorem part_some_bind {α β : Type*} (a : α) (f : α → Part β) :
    (Part.some a).bind f = f a := by
  apply Part.ext
  intro b
  simp

/-- Straight-line program that sets registers `lo, lo + 1, ..., lo + count - 1` to `0`. -/
def clearRange (lo : ℕ) : ℕ → Program
  | 0 => []
  | count + 1 => Program.seq [Instr.Z lo] (clearRange (lo + 1) count)

/-- Exact semantics of `clearRange`. -/
theorem evalRegs_clearRange (lo count : ℕ) (r : Regs) :
    evalRegs (clearRange lo count) r =
      Part.some (fun i => if lo ≤ i ∧ i < lo + count then 0 else r i) := by
  induction count generalizing lo r with
  | zero =>
    simp only [clearRange, evalRegs_nil]
    congr 1; funext i; simp only [Nat.add_zero, show ¬(lo ≤ i ∧ i < lo) by omega, ↓reduceIte]
  | succ count ih =>
    rw [clearRange, evalRegs_seq, evalRegs_Z, part_some_bind, ih]
    congr 1; funext i
    by_cases h1 : i = lo
    · subst h1
      simp [Regs.write, show ¬(i + 1 ≤ i ∧ i < i + 1 + count) by omega]
    · simp only [Regs.write, Function.update_of_ne h1]
      have hiff : (lo + 1 ≤ i ∧ i < lo + 1 + count) ↔ (lo ≤ i ∧ i < lo + (count + 1)) := by omega
      simp [hiff]

/-- Copies registers listed in `inRegs` sequentially into `dst, dst + 1, ...`. -/
def loadInputs (inRegs : List ℕ) (dst : ℕ) : Program :=
  match inRegs with
  | [] => []
  | src :: rest => Program.seq [Instr.T src dst] (loadInputs rest (dst + 1))

/-- Exact semantics of `loadInputs` when all source registers are strictly below `dst`. -/
theorem evalRegs_loadInputs (inRegs : List ℕ) (dst : ℕ) (r : Regs)
    (hlt : ∀ x ∈ inRegs, x < dst) :
    evalRegs (loadInputs inRegs dst) r =
      Part.some (fun i =>
        if h : dst ≤ i ∧ i < dst + inRegs.length then r (inRegs[i - dst]'(by omega)) else r i) := by
  induction inRegs generalizing dst r with
  | nil =>
    simp only [loadInputs, evalRegs_nil, List.length_nil, Nat.add_zero]
    congr 1; funext i; simp [show ¬(dst ≤ i ∧ i < dst) by omega]
  | cons src rest ih =>
    have hsrc : src < dst := hlt src List.mem_cons_self
    have hrest : ∀ x ∈ rest, x < dst + 1 := fun x hx =>
      Nat.lt_succ_of_lt (hlt x (List.mem_cons_of_mem _ hx))
    rw [loadInputs, evalRegs_seq, evalRegs_T, part_some_bind, ih (dst + 1) _ hrest]
    congr 1; funext i
    by_cases h1 : i = dst
    · subst h1
      have hne : ¬(i + 1 ≤ i ∧ i < i + 1 + rest.length) := by omega
      simp [hne, Regs.write, Regs.read]
    · by_cases h2 : dst + 1 ≤ i ∧ i < dst + 1 + rest.length
      · have h3 : dst ≤ i ∧ i < dst + (src :: rest).length := by simp; omega
        rw [dite_eq_left h2, dite_eq_left h3]
        have hidx : i - dst = (i - (dst + 1)) + 1 := by omega
        have hmem_rest : rest[i - (dst + 1)]'(by omega) ∈ rest := List.getElem_mem _
        have hne_dst : rest[i - (dst + 1)]'(by omega) ≠ dst :=
          Nat.ne_of_lt (hlt _ (List.mem_cons_of_mem _ hmem_rest))
        simp only [Regs.write, Function.update_of_ne hne_dst]
        congr 1
        simp [hidx]
      · have h3 : ¬(dst ≤ i ∧ i < dst + (src :: rest).length) := by simp; omega
        rw [dite_eq_right h2, dite_eq_right h3]
        simp [Regs.write, Function.update_of_ne h1]

/-- Calls `p` as a clean subroutine on input registers `inRegs`, writing the output into `outReg`
and using registers `≥ scratch` as isolated workspace. -/
def callSubroutine (p : Program) (inRegs : List ℕ) (outReg scratch : ℕ) : Program :=
  let workSize := max p.maxRegister inRegs.length + 1
  Program.seq (clearRange scratch workSize)
    (Program.seq (loadInputs inRegs scratch)
      (Program.seq (p.shiftRegisters scratch) [Instr.T scratch outReg]))

private theorem callSubroutine_regs_agree (p : Program) (inRegs : List ℕ) (scratch : ℕ)
    (r : Regs) (hin : ∀ x ∈ inRegs, x < scratch) :
    let r₁ : Regs := fun i =>
      if scratch ≤ i ∧ i < scratch + (max p.maxRegister inRegs.length + 1) then 0 else r i
    let r₂ : Regs := fun i =>
      if h : scratch ≤ i ∧ i < scratch + inRegs.length
      then r₁ (inRegs[i - scratch]'(by omega)) else r₁ i
    ∀ i ≤ p.maxRegister, Regs.shift scratch r₂ i = Regs.ofInputs (inRegs.map r) i := by
  intro r₁ r₂ i hi
  simp only [Regs.shift, Regs.ofInputs, List.getD_eq_getElem?_getD]
  dsimp only [r₂]
  by_cases hlt : i < inRegs.length
  · have hcond : scratch ≤ i + scratch ∧ i + scratch < scratch + inRegs.length := by omega
    rw [dite_eq_left hcond]
    have hidx : i + scratch - scratch = i := Nat.add_sub_cancel i scratch
    simp only [hidx]
    have hsrc : inRegs[i] < scratch := hin _ (List.getElem_mem hlt)
    have hnot : ¬(scratch ≤ inRegs[i] ∧
        inRegs[i] < scratch + (max p.maxRegister inRegs.length + 1)) := by omega
    dsimp only [r₁]
    rw [ite_eq_right hnot, List.getElem?_eq_getElem (by simp [hlt])]
    simp
  · have hcond : ¬(scratch ≤ i + scratch ∧ i + scratch < scratch + inRegs.length) := by omega
    have hcond₁ : scratch ≤ i + scratch ∧
        i + scratch < scratch + (max p.maxRegister inRegs.length + 1) := by omega
    rw [dite_eq_right hcond]
    dsimp only [r₁]
    rw [ite_eq_left hcond₁, List.getElem?_eq_none (by simp; omega)]
    rfl

/-- Domain specification of `callSubroutine`: when all `inRegs` lie strictly below `scratch`,
the subroutine call halts iff `p` halts on `inRegs.map r`. -/
theorem evalRegs_callSubroutine_dom (p : Program) (inRegs : List ℕ) (outReg scratch : ℕ)
    (r : Regs) (hin : ∀ x ∈ inRegs, x < scratch) :
    (evalRegs (callSubroutine p inRegs outReg scratch) r).Dom ↔
      (eval p (inRegs.map r)).Dom := by
  have hclear := evalRegs_clearRange scratch (max p.maxRegister inRegs.length + 1) r
  set r₁ : Regs := fun i =>
    if scratch ≤ i ∧ i < scratch + (max p.maxRegister inRegs.length + 1) then 0 else r i
  have hload := evalRegs_loadInputs inRegs scratch r₁ hin
  set r₂ : Regs := fun i =>
    if h : scratch ≤ i ∧ i < scratch + inRegs.length
    then r₁ (inRegs[i - scratch]'(by omega)) else r₁ i
  have hagree := callSubroutine_regs_agree p inRegs scratch r hin
  have hout := evalRegs_map_output_congr hagree
  rw [eval_eq_evalRegs_output]
  simp only [callSubroutine, evalRegs_seq, hclear, part_some_bind, hload, evalRegs_shiftRegisters,
    Part.bind_dom, Part.map_Dom, evalRegs_T, Part.some_dom]
  have hdom : (evalRegs p (Regs.shift scratch r₂)).Dom =
      (evalRegs p (Regs.ofInputs (inRegs.map r))).Dom := by
    simpa only [Part.map_Dom] using congrArg Part.Dom hout
  exact ⟨fun ⟨h, _⟩ => hdom.mp h, fun h => ⟨hdom.mpr h, trivial⟩⟩

/-- Result and frame condition for `callSubroutine`: when all `inRegs` and `outReg` lie strictly
below `scratch`, the output lands in `outReg` and every other register `< scratch` is unchanged. -/
theorem mem_evalRegs_callSubroutine {p : Program} {inRegs : List ℕ} {outReg scratch : ℕ}
    {r r' : Regs} (hin : ∀ x ∈ inRegs, x < scratch)
    (hmem : r' ∈ evalRegs (callSubroutine p inRegs outReg scratch) r) :
    r' outReg ∈ eval p (inRegs.map r) ∧ ∀ i < scratch, i ≠ outReg → r' i = r i := by
  have hclear := evalRegs_clearRange scratch (max p.maxRegister inRegs.length + 1) r
  set r₁ : Regs := fun i =>
    if scratch ≤ i ∧ i < scratch + (max p.maxRegister inRegs.length + 1) then 0 else r i
  have hload := evalRegs_loadInputs inRegs scratch r₁ hin
  set r₂ : Regs := fun i =>
    if h : scratch ≤ i ∧ i < scratch + inRegs.length
    then r₁ (inRegs[i - scratch]'(by omega)) else r₁ i
  have hagree := callSubroutine_regs_agree p inRegs scratch r hin
  simp only [callSubroutine, evalRegs_seq, hclear, part_some_bind, hload,
    evalRegs_shiftRegisters, Part.mem_bind_iff] at hmem
  obtain ⟨r₃, hr₃, hr'⟩ := hmem
  rw [Part.mem_map_iff] at hr₃
  obtain ⟨r_mid, hr_mid, rfl⟩ := hr₃
  rw [evalRegs_T, Part.mem_some_iff] at hr'
  subst hr'
  constructor
  · rw [eval_eq_evalRegs_output, ← evalRegs_map_output_congr hagree, Part.mem_map_iff]
    refine ⟨r_mid, hr_mid, ?_⟩
    simp only [Regs.write, Regs.read, Function.update_self, Regs.output]
    simpa only [Nat.zero_add] using (Regs.splice_add scratch r₂ r_mid 0).symm
  · intro i hi hne
    simp only [Regs.write, Function.update_of_ne hne, Regs.splice_lt scratch r₂ r_mid hi]
    have hnot₂ : ¬(scratch ≤ i ∧ i < scratch + inRegs.length) := by omega
    have hnot₁ : ¬(scratch ≤ i ∧ i < scratch + (max p.maxRegister inRegs.length + 1)) := by omega
    simp only [r₂, hnot₂, ↓reduceDIte, r₁, hnot₁, ↓reduceIte]

end Program

/-! ## While-Loop Combinator -/

namespace Program

/-- Loop `while R[r₁] ≠ R[r₂] do body`:
- PC `0`: `J r₁ r₂ (b.length + 2)` (exit if `R[r₁] = R[r₂]`)
- PC `1 .. b.length`: `b.shiftJumps 1` (body, where `b := body.toStandardForm`)
- PC `b.length + 1`: `J 0 0 0` (jump back to PC `0`). -/
def whileNe (r₁ r₂ : ℕ) (body : Program) : Program :=
  let b := body.toStandardForm
  [Instr.J r₁ r₂ (b.length + 2)] ++ b.shiftJumps 1 ++ [Instr.J 0 0 0]

/-- `whileNe` has length `body.length + 2`. -/
@[simp]
theorem whileNe_length (r₁ r₂ : ℕ) (body : Program) :
    (whileNe r₁ r₂ body).length = body.length + 2 := by
  simp [whileNe]

/-- Finite bounded iteration of a partial register transformer while `r r₁ ≠ r r₂`. -/
def iterWhile (r₁ r₂ : ℕ) (f : Regs → Part Regs) : ℕ → Regs → Part Regs
  | 0, r => if r r₁ = r r₂ then Part.some r else Part.none
  | k + 1, r => if r r₁ = r r₂ then Part.some r else (f r).bind (iterWhile r₁ r₂ f k)

/-- `iterWhile` is monotone in the iteration bound `k`. -/
theorem iterWhile_mono {r₁ r₂ : ℕ} {f : Regs → Part Regs} {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂)
    {r r' : Regs} (h : r' ∈ iterWhile r₁ r₂ f k₁ r) :
    r' ∈ iterWhile r₁ r₂ f k₂ r := by
  induction k₁ generalizing k₂ r with
  | zero =>
    by_cases heq : r r₁ = r r₂
    · simp only [iterWhile, heq, ↓reduceIte] at h
      cases k₂ <;> simp [iterWhile, heq, h]
    · simp [iterWhile, heq] at h
  | succ k₁ ih =>
    obtain ⟨k₂', rfl⟩ : ∃ k₂', k₂ = k₂' + 1 := ⟨k₂ - 1, by omega⟩
    by_cases heq : r r₁ = r r₂
    · simp only [iterWhile, heq, ↓reduceIte] at h ⊢
      exact h
    · simp only [iterWhile, heq, ↓reduceIte, Part.mem_bind_iff] at h ⊢
      obtain ⟨r_mid, hmid, hrest⟩ := h
      exact ⟨r_mid, hmid, ih (by omega) hrest⟩

private inductive StepsN (p : Program) : ℕ → State → State → Prop where
  | zero {s : State} : StepsN p 0 s s
  | succ {n : ℕ} {s s₁ s₂ : State} : Step p s s₁ → StepsN p n s₁ s₂ → StepsN p (n + 1) s s₂

private theorem stepsN_to_steps {p : Program} {n : ℕ} {s s' : State}
    (h : StepsN p n s s') : Steps p s s' := by
  induction h with
  | zero => exact .refl
  | succ hstep _ ih => exact .head hstep ih

private theorem steps_to_exists_stepsN {p : Program} {s s' : State}
    (h : Steps p s s') : ∃ n, StepsN p n s s' := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, .zero⟩
  | head hstep _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, .succ hstep hn⟩

private theorem step_whileNe_body {r₁ r₂ : ℕ} {body : Program} {s s' : State}
    (hstep : Step body.toStandardForm s s') :
    Step (whileNe r₁ r₂ body) ⟨s.pc + 1, s.regs⟩ ⟨s'.pc + 1, s'.regs⟩ := by
  have hget : ∀ {instr}, body.toStandardForm[s.pc]? = some instr →
      (whileNe r₁ r₂ body)[s.pc + 1]? = some (instr.shiftJumps 1) := by
    intro instr h
    have hlt : s.pc < body.toStandardForm.length := (List.getElem?_eq_some_iff.mp h).1
    have h1 : s.pc + 1 < ([Instr.J r₁ r₂ (body.toStandardForm.length + 2)] ++
        body.toStandardForm.shiftJumps 1).length := by
      simp only [List.length_append, List.length_singleton, shiftJumps_length]
      omega
    simp only [whileNe, List.getElem?_append_left h1]
    rw [List.getElem?_append_right (by simp : 1 ≤ s.pc + 1)]
    simp only [List.length_singleton, Nat.add_sub_cancel, Program.getElem?_shiftJumps, h]
    rfl
  cases hstep with
  | zero h =>
    exact Step.zero (s := ⟨s.pc + 1, s.regs⟩) (hget h)
  | succ h =>
    exact Step.succ (s := ⟨s.pc + 1, s.regs⟩) (hget h)
  | transfer h =>
    exact Step.transfer (s := ⟨s.pc + 1, s.regs⟩) (hget h)
  | jump_eq h heq =>
    exact Step.jump_eq (s := ⟨s.pc + 1, s.regs⟩) (hget h) heq
  | jump_ne h hne =>
    exact Step.jump_ne (s := ⟨s.pc + 1, s.regs⟩) (hget h) hne

private theorem steps_whileNe_body {r₁ r₂ : ℕ} {body : Program} {s t : State}
    (hsteps : Steps body.toStandardForm s t) :
    Steps (whileNe r₁ r₂ body) ⟨s.pc + 1, s.regs⟩ ⟨t.pc + 1, t.regs⟩ := by
  induction hsteps using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl
  | head hstep _ ih => exact .head (step_whileNe_body hstep) ih

private theorem step_whileNe_of_in_body {r₁ r₂ : ℕ} {body : Program} {s s' : State}
    (hlo : 1 ≤ s.pc) (hhi : s.pc < body.length + 1)
    (hstep : Step (whileNe r₁ r₂ body) s s') :
    ∃ t', Step body.toStandardForm ⟨s.pc - 1, s.regs⟩ t' ∧ s' = ⟨t'.pc + 1, t'.regs⟩ := by
  have hdec : ∀ {instr}, (whileNe r₁ r₂ body)[s.pc]? = some instr →
      ∃ orig, body.toStandardForm[s.pc - 1]? = some orig ∧ orig.shiftJumps 1 = instr := by
    intro instr h
    have h1 : s.pc < ([Instr.J r₁ r₂ (body.toStandardForm.length + 2)] ++
        body.toStandardForm.shiftJumps 1).length := by
      simp only [List.length_append, List.length_singleton, shiftJumps_length,
        toStandardForm_length]
      omega
    simp only [whileNe, List.getElem?_append_left h1] at h
    rw [List.getElem?_append_right (by simp only [List.length_singleton]; omega)] at h
    simp only [List.length_singleton, Program.getElem?_shiftJumps] at h
    exact Option.map_eq_some_iff.mp h
  cases hstep with
  | zero h =>
    obtain ⟨orig, horig, heq⟩ := hdec h
    cases orig with
    | Z n =>
      simp only [Instr.shiftJumps, Instr.Z.injEq] at heq; subst heq
      exact ⟨⟨s.pc - 1 + 1, s.regs.write n 0⟩, Step.zero horig,
        State.ext (by dsimp only; omega) rfl⟩
    | _ => simp [Instr.shiftJumps] at heq
  | succ h =>
    obtain ⟨orig, horig, heq⟩ := hdec h
    cases orig with
    | S n =>
      simp only [Instr.shiftJumps, Instr.S.injEq] at heq; subst heq
      exact ⟨⟨s.pc - 1 + 1, s.regs.write n (s.regs.read n + 1)⟩, Step.succ horig,
        State.ext (by dsimp only; omega) rfl⟩
    | _ => simp [Instr.shiftJumps] at heq
  | transfer h =>
    obtain ⟨orig, horig, heq⟩ := hdec h
    cases orig with
    | T m n =>
      simp only [Instr.shiftJumps, Instr.T.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
      exact ⟨⟨s.pc - 1 + 1, s.regs.write n (s.regs.read m)⟩, Step.transfer horig,
        State.ext (by dsimp only; omega) rfl⟩
    | _ => simp [Instr.shiftJumps] at heq
  | jump_eq h hreg =>
    obtain ⟨orig, horig, heq⟩ := hdec h
    cases orig with
    | J m n q =>
      simp only [Instr.shiftJumps, Instr.J.injEq] at heq; obtain ⟨rfl, rfl, rfl⟩ := heq
      exact ⟨⟨q, s.regs⟩, Step.jump_eq horig hreg, State.ext rfl rfl⟩
    | _ => simp [Instr.shiftJumps] at heq
  | jump_ne h hreg =>
    obtain ⟨orig, horig, heq⟩ := hdec h
    cases orig with
    | J m n q =>
      simp only [Instr.shiftJumps, Instr.J.injEq] at heq; obtain ⟨rfl, rfl, rfl⟩ := heq
      exact ⟨⟨s.pc - 1 + 1, s.regs⟩, Step.jump_ne horig hreg,
        State.ext (by dsimp only; omega) rfl⟩
    | _ => simp [Instr.shiftJumps] at heq

private theorem step_whileNe_backjump (r₁ r₂ : ℕ) (body : Program) (r : Regs) :
    Step (whileNe r₁ r₂ body) ⟨body.length + 1, r⟩ ⟨0, r⟩ := by
  have hget : (whileNe r₁ r₂ body)[body.length + 1]? = some (Instr.J 0 0 0) := by
    simp only [whileNe]
    rw [List.getElem?_append_right (by simp)]
    simp
  exact Step.jump_eq (s := ⟨body.length + 1, r⟩) hget rfl

private theorem steps_whileNe_exit_body {r₁ r₂ : ℕ} {body : Program} {s s' : State}
    (hlo : 1 ≤ s.pc) (hhi : s.pc ≤ body.length + 1) (hhalted : s'.isHalted (whileNe r₁ r₂ body))
    (hsteps : Steps (whileNe r₁ r₂ body) s s') :
    ∃ r₁', Steps body.toStandardForm ⟨s.pc - 1, s.regs⟩ ⟨body.length, r₁'⟩ ∧
      Steps (whileNe r₁ r₂ body) ⟨0, r₁'⟩ s' := by
  induction hsteps using Relation.ReflTransGen.head_induction_on with
  | refl =>
    simp only [State.isHalted, whileNe_length] at hhalted
    omega
  | head hstep hrest ih =>
    rename_i s₀ s₁
    by_cases hlt : s₀.pc < body.length + 1
    · obtain ⟨t₁, ht₁, rfl⟩ := step_whileNe_of_in_body hlo hlt hstep
      have ht₁_le : t₁.pc ≤ body.length := by
        simpa only [toStandardForm_length] using
          Step.pc_le_of_isStandardForm body.toStandardForm_isStandardForm ht₁
      obtain ⟨r₁', hbody, htail⟩ := ih (by dsimp only; omega) (by dsimp only; omega)
      simp only [Nat.add_sub_cancel] at hbody
      exact ⟨r₁', .head ht₁ hbody, htail⟩
    · have hpc : s₀.pc = body.length + 1 := by omega
      have hEq : s₀ = ⟨body.length + 1, s₀.regs⟩ := State.ext hpc rfl
      have hback : Step (whileNe r₁ r₂ body) s₀ ⟨0, s₀.regs⟩ := by
        rw [hEq]; exact step_whileNe_backjump r₁ r₂ body s₀.regs
      have hs₁_eq : s₁ = ⟨0, s₀.regs⟩ := Step.deterministic hstep hback
      subst hs₁_eq
      exact ⟨s₀.regs, by rw [hpc, Nat.add_sub_cancel], hrest⟩

private theorem stepsN_whileNe_exit_body {r₁ r₂ : ℕ} {body : Program} {m : ℕ} {u s : State}
    (hlo : 1 ≤ u.pc) (hhi : u.pc ≤ body.length + 1) (hhalted : s.isHalted (whileNe r₁ r₂ body))
    (hpow : StepsN (whileNe r₁ r₂ body) m u s) :
    ∃ r_mid m', m' < m ∧
      Steps body.toStandardForm ⟨u.pc - 1, u.regs⟩ ⟨body.length, r_mid⟩ ∧
      StepsN (whileNe r₁ r₂ body) m' ⟨0, r_mid⟩ s := by
  induction m generalizing u with
  | zero =>
    cases hpow
    simp only [State.isHalted, whileNe_length] at hhalted
    omega
  | succ m ihm =>
    cases hpow with
    | succ hu hpow' =>
      by_cases hlt : u.pc < body.length + 1
      · obtain ⟨t₁, ht₁, rfl⟩ := step_whileNe_of_in_body hlo hlt hu
        have ht₁_le : t₁.pc ≤ body.length := by
          simpa only [toStandardForm_length] using
            Step.pc_le_of_isStandardForm body.toStandardForm_isStandardForm ht₁
        obtain ⟨r_mid, m', hm', hbody, htail⟩ :=
          ihm (by dsimp only; omega) (by dsimp only; omega) hpow'
        simp only [Nat.add_sub_cancel] at hbody
        exact ⟨r_mid, m', Nat.lt_succ_of_lt hm', .head ht₁ hbody, htail⟩
      · have hpc : u.pc = body.length + 1 := by omega
        have hEq : u = ⟨body.length + 1, u.regs⟩ := State.ext hpc rfl
        have hback : Step (whileNe r₁ r₂ body) u ⟨0, u.regs⟩ := by
          rw [hEq]; exact step_whileNe_backjump r₁ r₂ body u.regs
        have hu₁ := Step.deterministic hu hback
        subst hu₁
        exact ⟨u.regs, m, Nat.lt_succ_self m,
          by rw [hpc, Nat.add_sub_cancel], hpow'⟩

/-- Exact unfolding equation for `whileNe`. -/
theorem evalRegs_whileNe_eq (r₁ r₂ : ℕ) (body : Program) (r : Regs) :
    evalRegs (whileNe r₁ r₂ body) r =
      if r r₁ = r r₂ then Part.some r
      else (evalRegs body r).bind (evalRegs (whileNe r₁ r₂ body)) := by
  by_cases heq : r r₁ = r r₂
  · simp only [heq, ↓reduceIte]
    rw [Part.eq_some_iff, mem_evalRegs_iff]
    have hstep : Step (whileNe r₁ r₂ body) ⟨0, r⟩ ⟨body.length + 2, r⟩ := by
      have hget : (whileNe r₁ r₂ body)[0]? = some (Instr.J r₁ r₂ (body.length + 2)) := by
        simp [whileNe]
      exact Step.jump_eq (s := ⟨0, r⟩) hget heq
    exact ⟨⟨body.length + 2, r⟩, .single hstep, by simp [State.isHalted], rfl⟩
  · simp only [heq, ↓reduceIte]
    apply Part.ext
    intro r'
    rw [mem_evalRegs_iff, Part.mem_bind_iff]
    simp only [mem_evalRegs_iff]
    have hfirst : Step (whileNe r₁ r₂ body) ⟨0, r⟩ ⟨1, r⟩ := by
      have hget : (whileNe r₁ r₂ body)[0]? = some (Instr.J r₁ r₂ (body.length + 2)) := by
        simp [whileNe]
      exact Step.jump_ne (s := ⟨0, r⟩) hget heq
    constructor
    · rintro ⟨s, hsteps, hhalted, rfl⟩
      rcases Relation.ReflTransGen.cases_head hsteps with rfl | ⟨s₁, hstep, hrest⟩
      · simp only [State.isHalted, whileNe_length] at hhalted
        omega
      · have hs₁ : s₁ = ⟨1, r⟩ := Step.deterministic hstep hfirst
        subst hs₁
        obtain ⟨r_mid, hbody, htail⟩ :=
          steps_whileNe_exit_body (Nat.le_refl 1) (by dsimp only; omega) hhalted hrest
        refine ⟨r_mid, ?_, ⟨s, htail, hhalted, rfl⟩⟩
        rw [← mem_evalRegs_iff, ← evalRegs_toStandardForm, mem_evalRegs_iff]
        exact ⟨⟨body.length, r_mid⟩, hbody, by simp [State.isHalted], rfl⟩
    · rintro ⟨r_mid, hr_mid, ⟨s, htail, hhalted, rfl⟩⟩
      rw [← mem_evalRegs_iff, ← evalRegs_toStandardForm, mem_evalRegs_iff] at hr_mid
      obtain ⟨s_b, hbody, hbhalted, rfl⟩ := hr_mid
      have hpc : s_b.pc = body.length := by
        simpa only [toStandardForm_length] using
          Steps.pc_eq_of_isStandardForm_halted body.toStandardForm_isStandardForm hbody hbhalted
      have hrun_b := steps_whileNe_body (r₁ := r₁) (r₂ := r₂) hbody
      simp only [Nat.zero_add, hpc] at hrun_b
      have hback := step_whileNe_backjump r₁ r₂ body s_b.regs
      exact ⟨s, .head hfirst (hrun_b.trans (.head hback htail)), hhalted, rfl⟩

/-- Exact characterization of `whileNe` via finite bounded iterations `iterWhile`. -/
theorem mem_evalRegs_whileNe_iff (r₁ r₂ : ℕ) (body : Program) (r r' : Regs) :
    r' ∈ evalRegs (whileNe r₁ r₂ body) r ↔
      ∃ k, r' ∈ iterWhile r₁ r₂ (evalRegs body) k r := by
  constructor
  · intro hmem
    obtain ⟨s, hsteps, hhalted, rfl⟩ := mem_evalRegs_iff.mp hmem
    obtain ⟨n, hn⟩ := steps_to_exists_stepsN hsteps
    clear hmem hsteps
    induction n using Nat.strong_induction_on generalizing r with
    | ind n ih =>
      by_cases heq : r r₁ = r r₂
      · refine ⟨0, ?_⟩
        have hstep : Step (whileNe r₁ r₂ body) ⟨0, r⟩ ⟨body.length + 2, r⟩ := by
          have hget : (whileNe r₁ r₂ body)[0]? = some (Instr.J r₁ r₂ (body.length + 2)) := by
            simp [whileNe]
          exact Step.jump_eq (s := ⟨0, r⟩) hget heq
        have hEq := Steps.eq_of_halts (stepsN_to_steps hn) hhalted
          (.single hstep) (by simp [State.isHalted])
        simp [iterWhile, heq, hEq]
      · cases hn with
        | zero =>
          simp only [State.isHalted, whileNe_length] at hhalted
          omega
        | succ hstep hrest =>
          rename_i n' s₁
          have hfirst : Step (whileNe r₁ r₂ body) ⟨0, r⟩ ⟨1, r⟩ := by
            have hget : (whileNe r₁ r₂ body)[0]? = some (Instr.J r₁ r₂ (body.length + 2)) := by
              simp [whileNe]
            exact Step.jump_ne (s := ⟨0, r⟩) hget heq
          have hs₁ : s₁ = ⟨1, r⟩ := Step.deterministic hstep hfirst
          subst hs₁
          obtain ⟨r_mid, m', hm', hbody, htail⟩ :=
            stepsN_whileNe_exit_body (Nat.le_refl 1) (by dsimp only; omega) hhalted hrest
          obtain ⟨k, hk⟩ := ih m' (Nat.lt_succ_of_lt hm') r_mid htail
          refine ⟨k + 1, ?_⟩
          simp only [iterWhile, heq, ↓reduceIte, Part.mem_bind_iff]
          refine ⟨r_mid, ?_, hk⟩
          rw [← evalRegs_toStandardForm, mem_evalRegs_iff]
          exact ⟨⟨body.length, r_mid⟩, hbody, by simp [State.isHalted], rfl⟩
  · rintro ⟨k, hk⟩
    induction k generalizing r with
    | zero =>
      rw [evalRegs_whileNe_eq]
      by_cases heq : r r₁ = r r₂
      · simp only [iterWhile, heq, ↓reduceIte] at hk ⊢; exact hk
      · simp [iterWhile, heq] at hk
    | succ k ih =>
      rw [evalRegs_whileNe_eq]
      by_cases heq : r r₁ = r r₂
      · simp only [iterWhile, heq, ↓reduceIte] at hk ⊢; exact hk
      · simp only [iterWhile, heq, ↓reduceIte, Part.mem_bind_iff] at hk ⊢
        obtain ⟨r_mid, hmid, hrest⟩ := hk
        exact ⟨r_mid, hmid, ih r_mid hrest⟩

end Program

end Cslib.URM
