/-
Copyright (c) 2026 Coleman Maher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Coleman Maher
-/

module

public import Cslib.Computability.URM.Closure
public import Mathlib.Computability.Partrec

/-! # Equivalence of URM-Computability and Partial Recursive Functions

This file proves the Shepherdson–Sturgis / Cutland equivalence theorem: a unary partial function
`f : ℕ →. ℕ` is URM-computable if and only if it is partial recursive (`Nat.Partrec`).

- **Completeness** (`natPartrec_to_urmComputable`): Every `Nat.Partrec` function is URM-computable,
  proved by structural induction on `Nat.Partrec` using the closure theorems in
  `Cslib.Computability.URM.Closure`.
- **Soundness** (`eval_unary_natPartrec`, `urmComputable_to_natPartrec`): Every URM program is
  simulated on a finite register window of size `p.maxRegister + 1` by a primitive recursive
  single-step function (`simStep`), so `fun x => eval p [x]` is `Nat.Partrec` via
  `Partrec.rfindOpt`.
- **Main theorem** (`urmComputable_iff_natPartrec`):
  `URM.Computable 1 (fun v => f (v 0)) ↔ Nat.Partrec f`.

## References

* [N.J. Cutland, *Computability: An Introduction to Recursive Function Theory*][Cutland1980]
* [J.C. Shepherdson and H.E. Sturgis,
  *Computability of Recursive Functions*][ShepherdsonSturgis1963]
-/

@[expose] public section

namespace Cslib.URM

/-! ## Completeness: `Nat.Partrec → URM.Computable` -/

/-- Every partial recursive function `f : ℕ →. ℕ` is URM-computable. -/
theorem natPartrec_to_urmComputable {f : ℕ →. ℕ} (hf : Nat.Partrec f) :
    Computable 1 fun v => f (v 0) := by
  induction hf with
  | zero =>
    exact (Computable.zero 1).of_eq fun _ => rfl
  | succ =>
    exact Computable.succ
  | left =>
    exact Computable.natUnpairLeft
  | right =>
    exact Computable.natUnpairRight
  | pair _ _ ihf ihg =>
    refine (Computable.comp₂ Computable.natPair ihf ihg).of_eq fun v => ?_
    apply Part.ext; intro z
    simp only [Seq.seq, Functor.map, Part.mem_bind_iff, Part.mem_map_iff, Part.mem_some_iff]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      exact ⟨Nat.pair x, ⟨x, hx, rfl⟩, y, hy, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, y, hy, rfl⟩
      exact ⟨x, hx, y, hy, rfl⟩
  | comp _ _ ihf ihg =>
    exact (Computable.comp₁ ihf ihg).of_eq fun _ => rfl
  | @prec f g _ _ ihf ihg =>
    have hp12 : Computable 3 fun w => Part.some (Nat.pair (w 1) (w 2)) :=
      (Computable.comp₂ Computable.natPair (Computable.proj 1) (Computable.proj 2)).of_eq
        fun _ => by simp
    have hpair3 : Computable 3 fun w => Part.some (Nat.pair (w 0) (Nat.pair (w 1) (w 2))) :=
      (Computable.comp₂ Computable.natPair (Computable.proj 0) hp12).of_eq fun _ => by simp
    have hg3 : Computable 3 fun w => g (Nat.pair (w 0) (Nat.pair (w 1) (w 2))) :=
      (Computable.comp₁ ihg hpair3).of_eq fun w => by
        apply Part.ext; intro z; simp
    have hprec2 : Computable 2 (precFun (fun u : Fin 1 → ℕ => f (u 0))
        (fun w : Fin 3 → ℕ => g (Nat.pair (w 0) (Nat.pair (w 1) (w 2))))) :=
      Computable.prec ihf hg3
    have hrec (a n : ℕ) :
        precFun (fun u : Fin 1 → ℕ => f (u 0))
          (fun w : Fin 3 → ℕ => g (Nat.pair (w 0) (Nat.pair (w 1) (w 2)))) ![a, n] =
        Nat.rec (f a) (fun y ih => ih.bind fun acc => g (Nat.pair a (Nat.pair y acc))) n := by
      have hcast : (fun i : Fin 1 => ![a, n] i.castSucc) = ![a] := by
        funext i; rw [Fin.eq_zero i]; rfl
      have h0 (y acc : ℕ) : (Fin.snoc (Fin.snoc ![a] y) acc : Fin 3 → ℕ) 0 = a := by
        simp [Fin.snoc]
      have h1 (y acc : ℕ) : (Fin.snoc (Fin.snoc ![a] y) acc : Fin 3 → ℕ) 1 = y := by
        simp [Fin.snoc]
      have h2 (y acc : ℕ) : (Fin.snoc (Fin.snoc ![a] y) acc : Fin 3 → ℕ) 2 = acc := by
        simp [Fin.snoc]
      simp only [precFun, hcast, h0, h1, h2, Fin.last]
      rfl
    refine (Computable.comp₂ hprec2 Computable.natUnpairLeft Computable.natUnpairRight).of_eq
      fun v => ?_
    apply Part.ext; intro z
    simp only [Nat.unpaired, Part.mem_bind_iff, Part.mem_some_iff]
    constructor
    · rintro ⟨a, rfl, n, rfl, hz⟩
      rwa [hrec] at hz
    · intro hz
      exact ⟨(v 0).unpair.1, rfl, (v 0).unpair.2, rfl, by rwa [hrec]⟩
  | @rfind f _ ihf =>
    have hf2 : Computable 2 fun w => f (Nat.pair (w 0) (w 1)) :=
      (Computable.comp₁ ihf Computable.natPair).of_eq fun w => by
        apply Part.ext; intro z; simp
    refine (Computable.rfind hf2).of_eq fun v => ?_
    congr 1

/-! ## Soundness: `URM.Computable → Nat.Partrec` -/

/-- Executes a single URM instruction on a finite register list. -/
def simInstr (pc : ℕ) (regs : List ℕ) : Instr → ℕ × List ℕ
  | .Z n => (pc + 1, regs.set n 0)
  | .S n => (pc + 1, regs.set n (regs.getD n 0 + 1))
  | .T m n => (pc + 1, regs.set n (regs.getD m 0))
  | .J m n q => (if regs.getD m 0 = regs.getD n 0 then q else pc + 1, regs)

/-- Auxiliary finite-window single-step simulator traversing `p` starting at index `offset`. -/
def simStepAux : Program → ℕ → ℕ × List ℕ → ℕ × List ℕ
  | [], _, cfg => cfg
  | instr :: rest, offset, (pc, regs) =>
    if pc = offset then simInstr pc regs instr else simStepAux rest (offset + 1) (pc, regs)

/-- Finite-window single-step simulator for a fixed URM program `p`. -/
def simStep (p : Program) (cfg : ℕ × List ℕ) : ℕ × List ℕ :=
  simStepAux p 0 cfg

private theorem primrec_simInstr (instr : Instr) :
    Primrec fun cfg : ℕ × List ℕ => simInstr cfg.1 cfg.2 instr := by
  cases instr with
  | Z n =>
    exact Primrec.pair (Primrec.succ.comp Primrec.fst)
      (Primrec.list_set.comp Primrec.snd (Primrec.const (n, 0)))
  | S n =>
    have hval : Primrec fun cfg : ℕ × List ℕ => cfg.2.getD n 0 + 1 :=
      Primrec.succ.comp ((Primrec.list_getD 0).comp Primrec.snd (Primrec.const n))
    exact Primrec.pair (Primrec.succ.comp Primrec.fst)
      (Primrec.list_set.comp Primrec.snd (Primrec.pair (Primrec.const n) hval))
  | T m n =>
    have hval : Primrec fun cfg : ℕ × List ℕ => cfg.2.getD m 0 :=
      (Primrec.list_getD 0).comp Primrec.snd (Primrec.const m)
    exact Primrec.pair (Primrec.succ.comp Primrec.fst)
      (Primrec.list_set.comp Primrec.snd (Primrec.pair (Primrec.const n) hval))
  | J m n q =>
    have heq : PrimrecPred fun cfg : ℕ × List ℕ => cfg.2.getD m 0 = cfg.2.getD n 0 :=
      PrimrecRel.comp Primrec.eq
        ((Primrec.list_getD 0).comp Primrec.snd (Primrec.const m))
        ((Primrec.list_getD 0).comp Primrec.snd (Primrec.const n))
    exact Primrec.pair
      (Primrec.ite heq (Primrec.const q) (Primrec.succ.comp Primrec.fst))
      Primrec.snd

private theorem primrec_simStepAux (p : Program) (offset : ℕ) :
    Primrec (simStepAux p offset) := by
  induction p generalizing offset with
  | nil => exact Primrec.id
  | cons instr rest ih =>
    have hcond : PrimrecPred (fun cfg : ℕ × List ℕ => cfg.1 = offset) :=
      PrimrecRel.comp Primrec.eq Primrec.fst (Primrec.const offset)
    exact (Primrec.ite hcond (primrec_simInstr instr) (ih (offset + 1))).of_eq fun cfg => by
      cases cfg; rfl

/-- `simStep p` is primitive recursive for every fixed program `p`. -/
theorem primrec_simStep (p : Program) : Primrec (simStep p) :=
  primrec_simStepAux p 0

private theorem simStepAux_eq_none {p : Program} {offset : ℕ} {cfg : ℕ × List ℕ}
    (h : cfg.1 < offset ∨ p[cfg.1 - offset]? = none) :
    simStepAux p offset cfg = cfg := by
  induction p generalizing offset with
  | nil => rfl
  | cons instr rest ih =>
    rcases cfg with ⟨pc, regs⟩
    dsimp only at h
    have hne : pc ≠ offset := by
      intro heq; subst heq
      rcases h with hlt | hnone
      · omega
      · simp at hnone
    simp only [simStepAux, hne, ↓reduceIte]
    apply ih
    rcases h with hlt | hnone
    · left; omega
    · by_cases hlt' : pc < offset + 1
      · left; omega
      · right
        have hidx : pc - offset = (pc - (offset + 1)) + 1 := by omega
        rw [hidx, List.getElem?_cons_succ] at hnone
        exact hnone

private theorem simStepAux_eq_some {p : Program} {offset : ℕ} {pc : ℕ} {regs : List ℕ}
    {instr : Instr} (hle : offset ≤ pc) (h : p[pc - offset]? = some instr) :
    simStepAux p offset (pc, regs) = simInstr pc regs instr := by
  induction p generalizing offset with
  | nil => simp at h
  | cons head rest ih =>
    by_cases heq : pc = offset
    · subst heq
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp [simStepAux]
    · simp only [simStepAux, heq, ↓reduceIte]
      have hidx : pc - offset = (pc - (offset + 1)) + 1 := by omega
      rw [hidx, List.getElem?_cons_succ] at h
      exact ih (by omega) h

/-- When `pc ≥ p.length`, `simStep p` leaves the configuration unchanged. -/
theorem simStep_of_halted {p : Program} {cfg : ℕ × List ℕ} (h : p.length ≤ cfg.1) :
    simStep p cfg = cfg :=
  simStepAux_eq_none (Or.inr (List.getElem?_eq_none (by omega)))

/-- `simStep p` preserves the register list length. -/
theorem simStep_length (p : Program) (cfg : ℕ × List ℕ) :
    (simStep p cfg).2.length = cfg.2.length := by
  rcases cfg with ⟨pc, regs⟩
  by_cases hlt : pc < p.length
  · have hsome : p[pc - 0]? = some p[pc] := by
      rw [Nat.sub_zero]
      exact List.getElem?_eq_getElem hlt
    have h := simStepAux_eq_some (offset := 0) (regs := regs) (Nat.zero_le pc) hsome
    rw [simStep, h]
    cases p[pc] <;> simp [simInstr]
  · rw [simStep_of_halted (by omega)]

private theorem ofInputs_set {regs : List ℕ} {n v : ℕ} (hn : n < regs.length) :
    Regs.ofInputs (regs.set n v) = (Regs.ofInputs regs).write n v := by
  funext i
  by_cases hi : i = n
  · subst hi
    simp [Regs.ofInputs, Regs.write, List.getD_eq_getElem?_getD, List.getElem?_set_self hn]
  · simp [Regs.ofInputs, Regs.write, List.getD_eq_getElem?_getD, Function.update_of_ne hi,
      List.getElem?_set_ne (Ne.symm hi)]

/-- One non-halted step of `simStep p` corresponds to a valid `Step p` transition whenever the
register list covers `0 .. p.maxRegister`. -/
theorem step_of_simStep {p : Program} {cfg : ℕ × List ℕ}
    (hlen : p.maxRegister < cfg.2.length) (hlt : cfg.1 < p.length) :
    Step p ⟨cfg.1, Regs.ofInputs cfg.2⟩
      ⟨(simStep p cfg).1, Regs.ofInputs (simStep p cfg).2⟩ := by
  rcases cfg with ⟨pc, regs⟩
  dsimp only at hlen hlt
  have hsome : p[pc]? = some p[pc] := List.getElem?_eq_getElem hlt
  have hsome0 : p[pc - 0]? = some p[pc] := by
    rw [Nat.sub_zero]
    exact hsome
  have hmem : p[pc] ∈ p := List.getElem_mem hlt
  have hmax : p[pc].maxRegister ≤ p.maxRegister := Program.mem_maxRegister hmem
  have hsim : simStep p (pc, regs) = simInstr pc regs p[pc] :=
    simStepAux_eq_some (offset := 0) (Nat.zero_le pc) hsome0
  rw [hsim]
  cases hp : p[pc] with
  | Z n =>
    rw [hp] at hsome hmax
    have hn : n < regs.length := by simp [Instr.maxRegister] at hmax; omega
    simpa only [simInstr, ofInputs_set hn] using Step.zero (s := ⟨pc, Regs.ofInputs regs⟩) hsome
  | S n =>
    rw [hp] at hsome hmax
    have hn : n < regs.length := by simp [Instr.maxRegister] at hmax; omega
    simpa only [simInstr, ofInputs_set hn, Regs.read, Regs.ofInputs] using
      Step.succ (s := ⟨pc, Regs.ofInputs regs⟩) hsome
  | T m n =>
    rw [hp] at hsome hmax
    have hn : n < regs.length := by simp [Instr.maxRegister] at hmax; omega
    simpa only [simInstr, ofInputs_set hn, Regs.read, Regs.ofInputs] using
      Step.transfer (s := ⟨pc, Regs.ofInputs regs⟩) hsome
  | J m n q =>
    rw [hp] at hsome
    by_cases heq : regs.getD m 0 = regs.getD n 0
    · simp only [simInstr, heq, ↓reduceIte]
      exact Step.jump_eq (s := ⟨pc, Regs.ofInputs regs⟩) hsome heq
    · simp only [simInstr, heq, ↓reduceIte]
      exact Step.jump_ne (s := ⟨pc, Regs.ofInputs regs⟩) hsome heq

/-- Iterated finite-window simulation for `k` steps. -/
def simRun (p : Program) (k : ℕ) (cfg : ℕ × List ℕ) : ℕ × List ℕ :=
  (simStep p)^[k] cfg

private theorem simRun_succ (p : Program) (k : ℕ) (cfg : ℕ × List ℕ) :
    simRun p (k + 1) cfg = simStep p (simRun p k cfg) :=
  Function.iterate_succ_apply' (simStep p) k cfg

/-- Initial register list for unary input `x` padded to cover `0 .. p.maxRegister`. -/
def simInit (p : Program) (x : ℕ) : List ℕ :=
  x :: List.replicate p.maxRegister 0

private theorem ofInputs_simInit (p : Program) (x : ℕ) :
    Regs.ofInputs (simInit p x) = Regs.ofInputs [x] := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    simp only [simInit, Regs.ofInputs, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
      List.getElem?_nil, Option.getD_none]
    by_cases hi : i < p.maxRegister
    · rw [List.getElem?_eq_getElem (by simp [hi])]
      simp
    · rw [List.getElem?_eq_none (by simp; omega)]
      rfl

private theorem simRun_length (p : Program) (k : ℕ) (cfg : ℕ × List ℕ) :
    (simRun p k cfg).2.length = cfg.2.length := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [simRun_succ, simStep_length, ih]

private theorem simRun_fixed_of_halted {p : Program} {cfg : ℕ × List ℕ}
    (h : p.length ≤ cfg.1) (k : ℕ) :
    simRun p k cfg = cfg :=
  Function.iterate_fixed (simStep_of_halted h) k

private theorem steps_of_simRun {p : Program} {cfg : ℕ × List ℕ}
    (hlen : p.maxRegister < cfg.2.length) (k : ℕ) :
    Steps p ⟨cfg.1, Regs.ofInputs cfg.2⟩
      ⟨(simRun p k cfg).1, Regs.ofInputs (simRun p k cfg).2⟩ := by
  induction k with
  | zero => exact .refl
  | succ k ih =>
    rw [simRun_succ]
    have hlenk : p.maxRegister < (simRun p k cfg).2.length := by
      rw [simRun_length]; exact hlen
    by_cases hlt : (simRun p k cfg).1 < p.length
    · exact ih.tail (step_of_simStep hlenk hlt)
    · rw [simStep_of_halted (by omega)]
      exact ih

private theorem exists_simRun_of_steps {p : Program} {s₀ s : State}
    (hsteps : Steps p s₀ s) :
    ∀ {cfg : ℕ × List ℕ}, s₀ = ⟨cfg.1, Regs.ofInputs cfg.2⟩ →
      p.maxRegister < cfg.2.length →
      ∃ k, (simRun p k cfg).1 = s.pc ∧ Regs.ofInputs (simRun p k cfg).2 = s.regs := by
  induction hsteps using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro cfg hs₀ _
    refine ⟨0, ?_, ?_⟩
    · exact (congrArg State.pc hs₀).symm
    · exact (congrArg State.regs hs₀).symm
  | head hstep _ ih =>
    intro cfg hs₀ hlen
    subst hs₀
    have hlt : cfg.1 < p.length := by
      by_contra hge
      exact Step.no_step_of_halted (by simp [State.isHalted]; omega) hstep
    have hsim := step_of_simStep hlen hlt
    have hs₁ := Step.deterministic hstep hsim
    have hlen' : p.maxRegister < (simStep p cfg).2.length := by
      rw [simStep_length]; exact hlen
    obtain ⟨k, hpc, hregs⟩ := ih hs₁ hlen'
    refine ⟨k + 1, ?_, ?_⟩
    · simpa only [simRun, Function.iterate_succ_apply] using hpc
    · simpa only [simRun, Function.iterate_succ_apply] using hregs

/-- Optional output at step `k` of simulating `p` on unary input `x`. -/
def simOut (p : Program) (x k : ℕ) : Option ℕ :=
  let cfg := simRun p k (0, simInit p x)
  if p.length ≤ cfg.1 then some (cfg.2.getD 0 0) else none

private theorem primrec₂_simOut (p : Program) : Primrec₂ (simOut p) := by
  have hinit : Primrec (simInit p) :=
    Primrec.list_cons.comp Primrec.id (Primrec.const (List.replicate p.maxRegister 0))
  have hrun : Primrec fun a : ℕ × ℕ => simRun p a.2 (0, simInit p a.1) :=
    Primrec.nat_iterate Primrec.snd
      (Primrec.pair (Primrec.const 0) (hinit.comp Primrec.fst))
      ((primrec_simStep p).comp Primrec.snd).to₂
  have hcond : PrimrecPred fun a : ℕ × ℕ => p.length ≤ (simRun p a.2 (0, simInit p a.1)).1 :=
    PrimrecRel.comp Primrec.nat_le (Primrec.const p.length) (Primrec.fst.comp hrun)
  have hval : Primrec fun a : ℕ × ℕ =>
      Option.some ((simRun p a.2 (0, simInit p a.1)).2.getD 0 0) :=
    Primrec.option_some.comp
      ((Primrec.list_getD 0).comp (Primrec.snd.comp hrun) (Primrec.const 0))
  exact (Primrec.ite hcond hval (Primrec.const none)).to₂

private theorem simOut_mono {p : Program} {x v m n : ℕ} (hmn : m ≤ n)
    (hm : v ∈ simOut p x m) : v ∈ simOut p x n := by
  simp only [simOut, Option.mem_def] at hm ⊢
  by_cases hhalt : p.length ≤ (simRun p m (0, simInit p x)).1
  · rw [ite_eq_left hhalt] at hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    have hrun_eq : simRun p (m + d) (0, simInit p x) = simRun p m (0, simInit p x) := by
      simp only [simRun, Nat.add_comm m d, Function.iterate_add_apply]
      exact simRun_fixed_of_halted hhalt d
    rw [hrun_eq, ite_eq_left hhalt]
    exact hm
  · rw [ite_eq_right hhalt] at hm
    simp at hm

/-- For every URM program `p`, its unary semantics `fun x => eval p [x]` coincides with
`Nat.rfindOpt (simOut p x)`. -/
theorem eval_unary_eq_rfindOpt (p : Program) (x : ℕ) :
    eval p [x] = Nat.rfindOpt (simOut p x) := by
  have hlen : p.maxRegister < (simInit p x).length := by simp [simInit]
  apply Part.ext
  intro v
  rw [← Part.eq_some_iff, ← haltsWithResult_iff_eval, Nat.rfindOpt_mono simOut_mono]
  constructor
  · rintro ⟨s, hsteps, hhalted, rfl⟩
    have hsteps' : Steps p ⟨0, Regs.ofInputs (simInit p x)⟩ s := by
      rwa [ofInputs_simInit]
    obtain ⟨k, hpc, hregs⟩ := exists_simRun_of_steps hsteps' (cfg := (0, simInit p x)) rfl hlen
    refine ⟨k, ?_⟩
    simp only [simOut, Option.mem_def]
    have hhalt : p.length ≤ (simRun p k (0, simInit p x)).1 := by rw [hpc]; exact hhalted
    rw [ite_eq_left hhalt]
    congr 1
    exact congrFun hregs 0
  · rintro ⟨k, hk⟩
    simp only [simOut, Option.mem_def] at hk
    by_cases hhalt : p.length ≤ (simRun p k (0, simInit p x)).1
    · rw [ite_eq_left hhalt, Option.some.injEq] at hk
      have hsteps := steps_of_simRun (cfg := (0, simInit p x)) hlen k
      rw [ofInputs_simInit] at hsteps
      exact ⟨⟨(simRun p k (0, simInit p x)).1, Regs.ofInputs (simRun p k (0, simInit p x)).2⟩,
        hsteps, hhalt, hk⟩
    · rw [ite_eq_right hhalt] at hk
      simp at hk

/-- Every URM program computes a `Nat.Partrec` unary partial function. -/
theorem eval_unary_natPartrec (p : Program) : Nat.Partrec fun x => eval p [x] := by
  have hpart : Partrec fun x => Nat.rfindOpt (simOut p x) :=
    Partrec.rfindOpt (primrec₂_simOut p).to_comp
  exact (Partrec.nat_iff.mp hpart).of_eq fun x => (eval_unary_eq_rfindOpt p x).symm

/-- Every unary URM-computable partial function is `Nat.Partrec`. -/
theorem urmComputable_to_natPartrec {f : ℕ →. ℕ}
    (h : Computable 1 fun v => f (v 0)) : Nat.Partrec f := by
  obtain ⟨p, hp⟩ := h
  exact (eval_unary_natPartrec p).of_eq fun x => by
    have hx := hp ![x]
    simpa using hx

/-! ## Main Equivalence Theorem -/

/-- Shepherdson–Sturgis / Cutland equivalence theorem: a unary partial function on `ℕ` is
URM-computable if and only if it is partial recursive (`Nat.Partrec`). -/
theorem urmComputable_iff_natPartrec (f : ℕ →. ℕ) :
    Computable 1 (fun v => f (v 0)) ↔ Nat.Partrec f :=
  ⟨urmComputable_to_natPartrec, natPartrec_to_urmComputable⟩

end Cslib.URM
