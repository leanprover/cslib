/-
Copyright (c) 2026 Coleman Maher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Coleman Maher
-/

module

public import Cslib.Computability.URM.Combinators
public import Cslib.Computability.URM.Computable
public import Mathlib.Computability.Partrec
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Tactic.FinCases

/-! # Closure Properties of URM-Computable Functions

This file proves that the class `URM.Computable` of URM-computable partial functions contains the
basic functions and is closed under composition, primitive recursion, and unbounded minimization
(μ-recursion), following [Cutland1980]:

- Basic functions: `Computable.zero`, `Computable.succ`, `Computable.proj`, `Computable.const`.
- Arbitrary-arity partial composition: `Computable.comp` (and unary/binary/ternary corollaries).
- Arbitrary-arity primitive recursion: `Computable.prec`.
- Arbitrary-arity unbounded minimization: `Computable.rfind`.
- Arithmetic and Cantor/square pairing: `Computable.add`, `Computable.mul`, `Computable.pred`,
  `Computable.sub`, `Computable.condZero`, `Computable.sqrt`, `Computable.natPair`,
  `Computable.natUnpairLeft`, `Computable.natUnpairRight`.

## References

* [N.J. Cutland, *Computability: An Introduction to Recursive Function Theory*][Cutland1980]
-/

@[expose] public section

namespace Cslib.URM

private theorem part_some_bind {α β : Type*} (a : α) (f : α → Part β) :
    (Part.some a).bind f = f a := by
  apply Part.ext; intro b; simp

/-! ## Extensionality and Basic Functions -/

/-- Extensionality for `Computable`. -/
theorem Computable.of_eq {n : ℕ} {f g : (Fin n → ℕ) → Part ℕ}
    (hf : Computable n f) (h : ∀ v, f v = g v) : Computable n g := by
  obtain ⟨p, hp⟩ := hf
  exact ⟨p, fun v => (hp v).trans (h v)⟩

/-- Helper to prove `Computes n p f` from register-bank semantics on `Regs.ofInputs`. -/
theorem computes_of_evalRegs {n : ℕ} {p : Program} {f : (Fin n → ℕ) → Part ℕ}
    (h : ∀ v : Fin n → ℕ, (evalRegs p (Regs.ofInputs (List.ofFn v))).map Regs.output = f v) :
    Computes n p f := by
  intro v
  rw [eval_eq_evalRegs_output]
  exact h v

/-- The constant zero function of any arity is URM-computable. -/
theorem Computable.zero (n : ℕ) : Computable n (fun _ => Part.some 0) := by
  refine ⟨[Instr.Z 0], computes_of_evalRegs fun v => ?_⟩
  simp [evalRegs_Z, Regs.output, Regs.write]

/-- The unary successor function is URM-computable. -/
theorem Computable.succ : Computable 1 (fun v => Part.some (v 0 + 1)) := by
  refine ⟨[Instr.S 0], computes_of_evalRegs fun v => ?_⟩
  simp [evalRegs_S, Regs.output, Regs.write, Regs.read, Regs.ofInputs]

/-- Every projection `v ↦ v i` is URM-computable. -/
theorem Computable.proj {n : ℕ} (i : Fin n) : Computable n (fun v => Part.some (v i)) := by
  refine ⟨[Instr.T i.val 0], computes_of_evalRegs fun v => ?_⟩
  simp [evalRegs_T, Regs.output, Regs.write, Regs.read, Regs.ofInputs,
    List.getD_eq_getElem?_getD]

/-- Every constant function of any arity is URM-computable. -/
theorem Computable.const (n c : ℕ) : Computable n (fun _ => Part.some c) := by
  induction c with
  | zero => exact Computable.zero n
  | succ c ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨Program.seq p [Instr.S 0], computes_of_evalRegs fun v => ?_⟩
    rw [evalRegs_seq]
    have hpv := hp v
    rw [eval_eq_evalRegs_output, Part.eq_some_iff, Part.mem_map_iff] at hpv
    obtain ⟨r', hr', hout⟩ := hpv
    rw [Regs.output] at hout
    rw [Part.eq_some_iff.mpr hr', part_some_bind, evalRegs_S]
    simp [Regs.output, Regs.write, Regs.read, hout]

/-! ## Arbitrary-Arity Composition -/

/-- Sequences a tuple of partial values into a partial tuple. -/
def partOfFn : ∀ {m : ℕ}, (Fin m → Part ℕ) → Part (Fin m → ℕ)
  | 0, _ => Part.some Fin.elim0
  | _ + 1, fs => (fs 0).bind fun x => (partOfFn fun i => fs i.succ).map (Fin.cons x)

/-- Membership characterization of `partOfFn`. -/
theorem mem_partOfFn_iff {m : ℕ} {fs : Fin m → Part ℕ} {w : Fin m → ℕ} :
    w ∈ partOfFn fs ↔ ∀ j : Fin m, w j ∈ fs j := by
  induction m with
  | zero =>
    simp only [partOfFn, Part.mem_some_iff]
    exact ⟨fun _ j => j.elim0, fun _ => funext fun j => j.elim0⟩
  | succ m ih =>
    simp only [partOfFn, Part.mem_bind_iff, Part.mem_map_iff]
    constructor
    · rintro ⟨x, hx, tail, htail, rfl⟩ j
      refine Fin.cases ?_ ?_ j
      · simpa using hx
      · intro i; simpa using ih.mp htail i
    · intro h
      refine ⟨w 0, h 0, fun i => w i.succ, ih.mpr fun i => h i.succ, ?_⟩
      funext j
      refine Fin.cases rfl (fun _ => rfl) j

/-- Evaluates `k` subroutines sequentially on shared input registers `inRegs`, storing their
results in `base, base + 1, ..., base + k - 1`. -/
def Program.evalSubroutines : ∀ {k : ℕ}, (Fin k → Program) → List ℕ → ℕ → ℕ → Program
  | 0, _, _, _, _ => []
  | _ + 1, ps, inRegs, base, scratch =>
    Program.seq (Program.callSubroutine (ps 0) inRegs base scratch)
      (evalSubroutines (fun i => ps i.succ) inRegs (base + 1) scratch)

private theorem evalRegs_evalSubroutines_dom {k : ℕ} (ps : Fin k → Program) (inRegs : List ℕ)
    (base scratch : ℕ) (r : Regs)
    (hin_scratch : ∀ x ∈ inRegs, x < scratch)
    (hin_base : ∀ x ∈ inRegs, x < base)
    (hbase : base + k ≤ scratch) :
    (evalRegs (Program.evalSubroutines ps inRegs base scratch) r).Dom ↔
      ∀ j : Fin k, (eval (ps j) (inRegs.map r)).Dom := by
  induction k generalizing base r with
  | zero =>
    simp only [Program.evalSubroutines, evalRegs_nil, Part.some_dom, true_iff]
    intro j; exact j.elim0
  | succ k ih =>
    rw [Program.evalSubroutines, evalRegs_seq, Part.bind_dom]
    have hdom0 := Program.evalRegs_callSubroutine_dom (ps 0) inRegs base scratch r hin_scratch
    constructor
    · rintro ⟨h0, hrest⟩ j
      refine Fin.cases (hdom0.mp h0) (fun i => ?_) j
      have hmem0 : (evalRegs (Program.callSubroutine (ps 0) inRegs base scratch) r).get h0 ∈
          evalRegs (Program.callSubroutine (ps 0) inRegs base scratch) r := Part.get_mem h0
      have hframe := (Program.mem_evalRegs_callSubroutine hin_scratch hmem0).2
      have hmap : inRegs.map
          ((evalRegs (Program.callSubroutine (ps 0) inRegs base scratch) r).get h0) =
          inRegs.map r := by
        apply List.map_congr_left
        intro x hx
        exact hframe x (hin_scratch x hx) (Nat.ne_of_lt (hin_base x hx))
      have hrest' := (ih (fun i => ps i.succ) (base + 1) _
        (fun x hx => Nat.lt_succ_of_lt (hin_base x hx)) (by omega)).mp hrest i
      rwa [hmap] at hrest'
    · intro hall
      have h0 : (evalRegs (Program.callSubroutine (ps 0) inRegs base scratch) r).Dom :=
        hdom0.mpr (hall 0)
      refine ⟨h0, ?_⟩
      have hmem0 := Part.get_mem h0
      have hframe := (Program.mem_evalRegs_callSubroutine hin_scratch hmem0).2
      have hmap : inRegs.map
          ((evalRegs (Program.callSubroutine (ps 0) inRegs base scratch) r).get h0) =
          inRegs.map r := by
        apply List.map_congr_left
        intro x hx
        exact hframe x (hin_scratch x hx) (Nat.ne_of_lt (hin_base x hx))
      refine (ih (fun i => ps i.succ) (base + 1) _
        (fun x hx => Nat.lt_succ_of_lt (hin_base x hx)) (by omega)).mpr fun i => ?_
      rw [hmap]
      exact hall i.succ

private theorem mem_evalRegs_evalSubroutines {k : ℕ} {ps : Fin k → Program} {inRegs : List ℕ}
    {base scratch : ℕ} {r r' : Regs}
    (hin_scratch : ∀ x ∈ inRegs, x < scratch)
    (hin_base : ∀ x ∈ inRegs, x < base)
    (hbase : base + k ≤ scratch)
    (hmem : r' ∈ evalRegs (Program.evalSubroutines ps inRegs base scratch) r) :
    (∀ j : Fin k, r' (base + j.val) ∈ eval (ps j) (inRegs.map r)) ∧
      (∀ i < scratch, i < base ∨ base + k ≤ i → r' i = r i) := by
  induction k generalizing base r with
  | zero =>
    simp only [Program.evalSubroutines, evalRegs_nil, Part.mem_some_iff] at hmem
    subst hmem
    exact ⟨fun j => j.elim0, fun _ _ _ => rfl⟩
  | succ k ih =>
    rw [Program.evalSubroutines, evalRegs_seq, Part.mem_bind_iff] at hmem
    obtain ⟨r₁, hr₁, hrest⟩ := hmem
    obtain ⟨hout0, hframe0⟩ := Program.mem_evalRegs_callSubroutine hin_scratch hr₁
    have hmap : inRegs.map r₁ = inRegs.map r := by
      apply List.map_congr_left
      intro x hx
      exact hframe0 x (hin_scratch x hx) (Nat.ne_of_lt (hin_base x hx))
    obtain ⟨houts, hframes⟩ := ih (ps := fun i => ps i.succ) (base := base + 1)
      (fun x hx => Nat.lt_succ_of_lt (hin_base x hx)) (by omega) hrest
    constructor
    · intro j
      refine Fin.cases ?_ ?_ j
      · have heq : r' base = r₁ base := hframes base (by omega) (Or.inl (Nat.lt_succ_self base))
        simpa [heq] using hout0
      · intro i
        have hi := houts i
        rw [hmap] at hi
        simpa [Nat.add_assoc, Nat.add_comm 1] using hi
    · intro i hi hrange
      have hrange' : i < base + 1 ∨ base + 1 + k ≤ i := by omega
      rw [hframes i hi hrange']
      exact hframe0 i hi (by omega)

/-- `URM.Computable` is closed under arbitrary-arity partial composition. -/
theorem Computable.comp {m n : ℕ} {f : (Fin m → ℕ) → Part ℕ}
    {gs : Fin m → (Fin n → ℕ) → Part ℕ}
    (hf : Computable m f) (hgs : ∀ j : Fin m, Computable n (gs j)) :
    Computable n fun v => (partOfFn fun j => gs j v).bind f := by
  obtain ⟨pf, hpf⟩ := hf
  choose pg hpg using hgs
  let saved := List.range' n n
  let outSlots := List.range' (2 * n) m
  let scratch := 2 * n + m + 1
  let prog :=
    Program.seq (Program.loadInputs (List.range n) n)
      (Program.seq (Program.evalSubroutines pg saved (2 * n) scratch)
        (Program.callSubroutine pf outSlots 0 scratch))
  refine ⟨prog, computes_of_evalRegs fun v => ?_⟩
  have hload := Program.evalRegs_loadInputs (List.range n) n (Regs.ofInputs (List.ofFn v))
    (fun x hx => List.mem_range.mp hx)
  set r₁ : Regs := fun i =>
    if h : n ≤ i ∧ i < n + (List.range n).length
    then Regs.ofInputs (List.ofFn v) ((List.range n)[i - n]'(by omega))
    else Regs.ofInputs (List.ofFn v) i
  have hsaved_map : saved.map r₁ = List.ofFn v := by
    apply List.ext_getElem (by simp [saved])
    intro i hi₁ hi₂
    simp only [List.length_map, List.length_range', saved] at hi₁
    simp only [List.getElem_map, saved, List.getElem_range', Nat.one_mul, List.getElem_ofFn, r₁]
    have hcond : n ≤ n + i ∧ n + i < n + (List.range n).length := by simp; omega
    rw [dite_eq_left hcond]
    have hidx : n + i - n = i := Nat.add_sub_cancel_left n i
    simp only [hidx, List.getElem_range, Regs.ofInputs, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (by simp [hi₁])]
    simp
  have hsaved_lt_scratch : ∀ x ∈ saved, x < scratch := by
    intro x hx; simp only [saved, List.mem_range'] at hx; omega
  have hsaved_lt_base : ∀ x ∈ saved, x < 2 * n := by
    intro x hx; simp only [saved, List.mem_range'] at hx; omega
  have hout_lt_scratch : ∀ x ∈ outSlots, x < scratch := by
    intro x hx; simp only [outSlots, List.mem_range'] at hx; omega
  apply Part.ext
  intro res
  simp only [prog, evalRegs_seq, hload, part_some_bind, Part.mem_map_iff, Part.mem_bind_iff]
  constructor
  · rintro ⟨r_final, ⟨r₂, hr₂, hcall⟩, rfl⟩
    obtain ⟨hg_outs, _⟩ := mem_evalRegs_evalSubroutines hsaved_lt_scratch hsaved_lt_base
      (by omega) hr₂
    obtain ⟨hf_out, _⟩ := Program.mem_evalRegs_callSubroutine hout_lt_scratch hcall
    let w : Fin m → ℕ := fun j => r₂ (2 * n + j.val)
    have hw_mem : w ∈ partOfFn fun j => gs j v := by
      rw [mem_partOfFn_iff]
      intro j
      have hj := hg_outs j
      rw [hsaved_map, hpg j v] at hj
      exact hj
    have hout_map : outSlots.map r₂ = List.ofFn w := by
      apply List.ext_getElem (by simp [outSlots])
      intro i hi₁ hi₂
      simp [outSlots, w]
    rw [hout_map, hpf w] at hf_out
    exact ⟨w, hw_mem, hf_out⟩
  · rintro ⟨w, hw_mem, hres⟩
    have hw_all := mem_partOfFn_iff.mp hw_mem
    have hdom_g : (evalRegs (Program.evalSubroutines pg saved (2 * n) scratch) r₁).Dom := by
      rw [evalRegs_evalSubroutines_dom pg saved (2 * n) scratch r₁ hsaved_lt_scratch
        hsaved_lt_base (by omega)]
      intro j
      rw [hsaved_map, hpg j v]
      exact (hw_all j).fst
    let r₂ := (evalRegs (Program.evalSubroutines pg saved (2 * n) scratch) r₁).get hdom_g
    have hr₂ : r₂ ∈ evalRegs (Program.evalSubroutines pg saved (2 * n) scratch) r₁ :=
      Part.get_mem hdom_g
    obtain ⟨hg_outs, _⟩ := mem_evalRegs_evalSubroutines hsaved_lt_scratch hsaved_lt_base
      (by omega) hr₂
    have hout_map : outSlots.map r₂ = List.ofFn w := by
      apply List.ext_getElem (by simp [outSlots])
      intro i hi₁ hi₂
      simp only [List.length_map, List.length_range', outSlots] at hi₁
      simp only [List.getElem_map, outSlots, List.getElem_range', Nat.one_mul, List.getElem_ofFn]
      have hj := hg_outs ⟨i, hi₁⟩
      rw [hsaved_map, hpg ⟨i, hi₁⟩ v] at hj
      exact Part.mem_unique hj (hw_all ⟨i, hi₁⟩)
    have hdom_f : (evalRegs (Program.callSubroutine pf outSlots 0 scratch) r₂).Dom := by
      rw [Program.evalRegs_callSubroutine_dom pf outSlots 0 scratch r₂ hout_lt_scratch,
        hout_map, hpf w]
      exact hres.fst
    let r_final := (evalRegs (Program.callSubroutine pf outSlots 0 scratch) r₂).get hdom_f
    have hr_final : r_final ∈ evalRegs (Program.callSubroutine pf outSlots 0 scratch) r₂ :=
      Part.get_mem hdom_f
    obtain ⟨hf_out, _⟩ := Program.mem_evalRegs_callSubroutine hout_lt_scratch hr_final
    rw [hout_map, hpf w] at hf_out
    exact ⟨r_final, ⟨r₂, hr₂, hr_final⟩, Part.mem_unique hf_out hres⟩

/-- Unary composition of URM-computable partial functions. -/
theorem Computable.comp₁ {n : ℕ} {f : (Fin 1 → ℕ) → Part ℕ} {g : (Fin n → ℕ) → Part ℕ}
    (hf : Computable 1 f) (hg : Computable n g) :
    Computable n fun v => (g v).bind fun y => f ![y] := by
  refine (Computable.comp hf (fun (_ : Fin 1) => hg)).of_eq fun v => ?_
  apply Part.ext; intro z
  simp only [Part.mem_bind_iff, mem_partOfFn_iff]
  constructor
  · rintro ⟨w, hw, hz⟩
    refine ⟨w 0, hw 0, ?_⟩
    have heq : ![w 0] = w := funext fun j => by fin_cases j; rfl
    rwa [heq]
  · rintro ⟨y, hy, hz⟩
    exact ⟨![y], fun j => by fin_cases j; exact hy, hz⟩

/-- Binary composition of URM-computable partial functions. -/
theorem Computable.comp₂ {n : ℕ} {f : (Fin 2 → ℕ) → Part ℕ}
    {g₁ g₂ : (Fin n → ℕ) → Part ℕ}
    (hf : Computable 2 f) (hg₁ : Computable n g₁) (hg₂ : Computable n g₂) :
    Computable n fun v => (g₁ v).bind fun y₁ => (g₂ v).bind fun y₂ => f ![y₁, y₂] := by
  refine (Computable.comp hf (gs := ![g₁, g₂]) fun j => by fin_cases j <;> assumption).of_eq
    fun v => ?_
  apply Part.ext; intro z
  simp only [Part.mem_bind_iff, mem_partOfFn_iff]
  constructor
  · rintro ⟨w, hw, hz⟩
    refine ⟨w 0, hw 0, w 1, hw 1, ?_⟩
    have heq : ![w 0, w 1] = w := funext fun j => by fin_cases j <;> rfl
    rwa [heq]
  · rintro ⟨y₁, hy₁, y₂, hy₂, hz⟩
    refine ⟨![y₁, y₂], fun j => by fin_cases j <;> assumption, hz⟩

/-- Ternary composition of URM-computable total functions. -/
theorem Computable.comp₃_total {n : ℕ} {f : (Fin 3 → ℕ) → ℕ}
    {g₁ g₂ g₃ : (Fin n → ℕ) → ℕ}
    (hf : Computable 3 fun w => Part.some (f w))
    (hg₁ : Computable n fun v => Part.some (g₁ v))
    (hg₂ : Computable n fun v => Part.some (g₂ v))
    (hg₃ : Computable n fun v => Part.some (g₃ v)) :
    Computable n fun v => Part.some (f ![g₁ v, g₂ v, g₃ v]) := by
  refine (Computable.comp hf (gs := ![fun v => Part.some (g₁ v), fun v => Part.some (g₂ v),
      fun v => Part.some (g₃ v)]) fun j => by fin_cases j <;> assumption).of_eq fun v => ?_
  apply Part.ext; intro z
  simp only [Part.mem_bind_iff, mem_partOfFn_iff, Part.mem_some_iff]
  constructor
  · rintro ⟨w, hw, rfl⟩
    have heq : w = ![g₁ v, g₂ v, g₃ v] := by
      funext j
      fin_cases j
      · exact Part.mem_some_iff.mp (hw 0)
      · exact Part.mem_some_iff.mp (hw 1)
      · exact Part.mem_some_iff.mp (hw 2)
    rw [heq]
  · rintro rfl
    refine ⟨![g₁ v, g₂ v, g₃ v], fun j => ?_, rfl⟩
    fin_cases j <;> exact Part.mem_some _

/-! ## Primitive Recursion -/

/-- Partial primitive recursion operator on `Fin (k + 1) → ℕ`: the last argument is the recursion
variable. -/
def precFun {k : ℕ} (f : (Fin k → ℕ) → Part ℕ) (g : (Fin (k + 2) → ℕ) → Part ℕ)
    (v : Fin (k + 1) → ℕ) : Part ℕ :=
  let a : Fin k → ℕ := fun i => v i.castSucc
  (v (Fin.last k)).rec (f a) fun y ih => ih.bind fun acc => g (Fin.snoc (Fin.snoc a y) acc)

private def precTail {k : ℕ} (g : (Fin (k + 2) → ℕ) → Part ℕ) (a : Fin k → ℕ) :
    ℕ → ℕ → ℕ → Part ℕ
  | 0, _, acc => Part.some acc
  | d + 1, c, acc => (g (Fin.snoc (Fin.snoc a c) acc)).bind fun acc' => precTail g a d (c + 1) acc'

private theorem precTail_eq_precFun {k : ℕ} (f : (Fin k → ℕ) → Part ℕ)
    (g : (Fin (k + 2) → ℕ) → Part ℕ) (a : Fin k → ℕ) (n : ℕ) :
    (f a).bind (precTail g a n 0) =
      n.rec (f a) (fun y ih => ih.bind fun acc => g (Fin.snoc (Fin.snoc a y) acc)) := by
  suffices h : ∀ (d c : ℕ) (base : Part ℕ),
      base.bind (precTail g a d c) =
        d.rec base (fun y ih => ih.bind fun acc => g (Fin.snoc (Fin.snoc a (c + y)) acc)) by
    simpa only [Nat.zero_add] using h n 0 (f a)
  intro d
  induction d with
  | zero =>
    intro c base
    apply Part.ext; intro z; simp [precTail]
  | succ d ih =>
    intro c base
    have hstep : base.bind (precTail g a (d + 1) c) =
        (base.bind fun acc => g (Fin.snoc (Fin.snoc a c) acc)).bind
          (precTail g a d (c + 1)) := by
      apply Part.ext; intro z
      simp only [precTail, Part.mem_bind_iff]
      constructor
      · rintro ⟨acc, hacc, acc', hacc', hz⟩
        exact ⟨acc', ⟨acc, hacc, hacc'⟩, hz⟩
      · rintro ⟨acc', ⟨acc, hacc, hacc'⟩, hz⟩
        exact ⟨acc, hacc, acc', hacc', hz⟩
    rw [hstep, ih (c + 1)]
    clear hstep ih
    induction d generalizing c base with
    | zero => simp
    | succ d ihd =>
      have h1 := ihd c base
      dsimp only at h1 ⊢
      rw [h1]
      congr 1
      funext acc
      rw [show c + 1 + d = c + (d + 1) by omega]

private theorem prec_loop_inv {k : ℕ} {g : (Fin (k + 2) → ℕ) → Part ℕ} {pg : Program}
    (hpg : Computes (k + 2) pg g) (a : Fin k → ℕ) (n : ℕ) :
    let savedA := List.range' (k + 1) k
    let regN := 2 * k + 1
    let regC := 2 * k + 2
    let regAcc := 2 * k + 3
    let scratch := 2 * k + 4
    let body := Program.seq
      (Program.callSubroutine pg (savedA ++ [regC, regAcc]) regAcc scratch)
      [Instr.S regC]
    ∀ (d c : ℕ) (r : Regs),
      c + d = n →
      (∀ i : Fin k, r (k + 1 + i.val) = a i) →
      r regN = n →
      r regC = c →
      (evalRegs (Program.whileNe regC regN body) r).map (fun r' => r' regAcc) =
        precTail g a d c (r regAcc) := by
  intro savedA regN regC regAcc scratch body d
  have hbody_in_lt : ∀ x ∈ savedA ++ [regC, regAcc], x < scratch := by
    intro x hx
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, savedA,
      List.mem_range'] at hx
    rcases hx with hx | rfl | rfl <;> omega
  induction d with
  | zero =>
    intro c r hcd _ hN hC
    rw [Program.evalRegs_whileNe_eq]
    have heq : r regC = r regN := by omega
    simp [heq, precTail]
  | succ d ih =>
    intro c r hcd ha hN hC
    rw [Program.evalRegs_whileNe_eq]
    have hne : r regC ≠ r regN := by omega
    simp only [hne, ↓reduceIte, precTail]
    have hmap_in : (savedA ++ [regC, regAcc]).map r =
        List.ofFn (Fin.snoc (Fin.snoc a c) (r regAcc)) := by
      apply List.ext_getElem (by simp [savedA])
      intro i hi₁ hi₂
      simp only [List.length_map, List.length_append, List.length_range',
        List.length_cons, List.length_nil, savedA] at hi₁
      simp only [List.getElem_map, List.getElem_ofFn]
      by_cases hk : i < k
      · rw [List.getElem_append_left (by simp [savedA, hk])]
        simp only [savedA, List.getElem_range', Nat.one_mul]
        have h1 : (⟨i, by omega⟩ : Fin (k + 2)) =
            (⟨i, by omega⟩ : Fin (k + 1)).castSucc := rfl
        have h2 : (⟨i, by omega⟩ : Fin (k + 1)) = (⟨i, hk⟩ : Fin k).castSucc := rfl
        rw [h1, Fin.snoc_castSucc, h2, Fin.snoc_castSucc]
        exact ha ⟨i, hk⟩
      · by_cases hk1 : i = k
        · rw [List.getElem_append_right (by simp [savedA]; omega)]
          simp only [savedA, List.length_range', hk1, Nat.sub_self, List.getElem_cons_zero]
          have h1 : (⟨k, by omega⟩ : Fin (k + 2)) = (Fin.last k).castSucc := rfl
          rw [h1, Fin.snoc_castSucc, Fin.snoc_last, hC]
        · have hk2 : i = k + 1 := by omega
          rw [List.getElem_append_right (by simp [savedA]; omega)]
          simp only [savedA, List.length_range', hk2, Nat.add_sub_cancel_left,
            List.getElem_cons_succ, List.getElem_cons_zero]
          have h1 : (⟨k + 1, by omega⟩ : Fin (k + 2)) = Fin.last (k + 1) := rfl
          rw [h1, Fin.snoc_last]
    apply Part.ext
    intro res
    simp only [Part.mem_map_iff, Part.mem_bind_iff, body, evalRegs_seq]
    constructor
    · rintro ⟨r_end, ⟨r_mid, ⟨r_g, hrg, hinc⟩, htail⟩, rfl⟩
      rw [evalRegs_S, Part.mem_some_iff] at hinc
      subst hinc
      obtain ⟨hg_out, hg_frame⟩ := Program.mem_evalRegs_callSubroutine hbody_in_lt hrg
      rw [hmap_in, hpg] at hg_out
      have hrg_c : r_g regC = c := by rw [hg_frame regC (by omega) (by omega), hC]
      have hmid_c : (r_g.write regC (r_g.read regC + 1)) regC = c + 1 := by
        simp [Regs.write, Regs.read, hrg_c]
      have hmid_n : (r_g.write regC (r_g.read regC + 1)) regN = n := by
        simp only [Regs.write, Function.update_of_ne (show regN ≠ regC by omega)]
        rw [hg_frame regN (by omega) (by omega), hN]
      have hmid_a : ∀ i : Fin k,
          (r_g.write regC (r_g.read regC + 1)) (k + 1 + i.val) = a i := by
        intro i
        simp only [Regs.write, Function.update_of_ne (show k + 1 + i.val ≠ regC by omega)]
        rw [hg_frame (k + 1 + i.val) (by omega) (by omega), ha i]
      have hmid_acc : (r_g.write regC (r_g.read regC + 1)) regAcc = r_g regAcc := by
        simp [Regs.write, Function.update_of_ne (show regAcc ≠ regC by omega)]
      have hih := ih (c + 1) _ (by omega) hmid_a hmid_n hmid_c
      rw [hmid_acc] at hih
      refine ⟨r_g regAcc, hg_out, ?_⟩
      rw [← hih, Part.mem_map_iff]
      exact ⟨r_end, htail, rfl⟩
    · rintro ⟨acc', hacc', hres⟩
      have hdom_g : (evalRegs (Program.callSubroutine pg (savedA ++ [regC, regAcc])
          regAcc scratch) r).Dom := by
        rw [Program.evalRegs_callSubroutine_dom pg _ regAcc scratch r hbody_in_lt,
          hmap_in, hpg]
        exact hacc'.fst
      let r_g := (evalRegs (Program.callSubroutine pg (savedA ++ [regC, regAcc])
          regAcc scratch) r).get hdom_g
      have hrg : r_g ∈ evalRegs (Program.callSubroutine pg (savedA ++ [regC, regAcc])
          regAcc scratch) r := Part.get_mem hdom_g
      obtain ⟨hg_out, hg_frame⟩ := Program.mem_evalRegs_callSubroutine hbody_in_lt hrg
      rw [hmap_in, hpg] at hg_out
      have hacc_eq : r_g regAcc = acc' := Part.mem_unique hg_out hacc'
      let r_mid := r_g.write regC (r_g.read regC + 1)
      have hrg_c : r_g regC = c := by rw [hg_frame regC (by omega) (by omega), hC]
      have hmid_c : r_mid regC = c + 1 := by simp [r_mid, Regs.write, Regs.read, hrg_c]
      have hmid_n : r_mid regN = n := by
        simp only [r_mid, Regs.write, Function.update_of_ne (show regN ≠ regC by omega)]
        rw [hg_frame regN (by omega) (by omega), hN]
      have hmid_a : ∀ i : Fin k, r_mid (k + 1 + i.val) = a i := by
        intro i
        simp only [r_mid, Regs.write,
          Function.update_of_ne (show k + 1 + i.val ≠ regC by omega)]
        rw [hg_frame (k + 1 + i.val) (by omega) (by omega), ha i]
      have hmid_acc : r_mid regAcc = acc' := by
        simp [r_mid, Regs.write, Function.update_of_ne (show regAcc ≠ regC by omega), hacc_eq]
      have hih := ih (c + 1) r_mid (by omega) hmid_a hmid_n hmid_c
      rw [hmid_acc] at hih
      rw [← hih, Part.mem_map_iff] at hres
      obtain ⟨r_end, htail, rfl⟩ := hres
      exact ⟨r_end, ⟨r_mid, ⟨r_g, hrg, by simp [evalRegs_S, r_mid]⟩, htail⟩, rfl⟩

/-- `URM.Computable` is closed under arbitrary-arity primitive recursion. -/
theorem Computable.prec {k : ℕ} {f : (Fin k → ℕ) → Part ℕ} {g : (Fin (k + 2) → ℕ) → Part ℕ}
    (hf : Computable k f) (hg : Computable (k + 2) g) :
    Computable (k + 1) (precFun f g) := by
  obtain ⟨pf, hpf⟩ := hf
  obtain ⟨pg, hpg⟩ := hg
  let savedA := List.range' (k + 1) k
  let regN := 2 * k + 1
  let regC := 2 * k + 2
  let regAcc := 2 * k + 3
  let scratch := 2 * k + 4
  let body := Program.seq
    (Program.callSubroutine pg (savedA ++ [regC, regAcc]) regAcc scratch)
    [Instr.S regC]
  let prog :=
    Program.seq (Program.loadInputs (List.range (k + 1)) (k + 1))
      (Program.seq [Instr.Z regC]
        (Program.seq (Program.callSubroutine pf savedA regAcc scratch)
          (Program.seq (Program.whileNe regC regN body) [Instr.T regAcc 0])))
  have hsaved_lt : ∀ x ∈ savedA, x < scratch := by
    intro x hx; simp only [savedA, List.mem_range'] at hx; omega
  refine ⟨prog, computes_of_evalRegs fun v => ?_⟩
  let a : Fin k → ℕ := fun i => v i.castSucc
  let n : ℕ := v (Fin.last k)
  have hloop := prec_loop_inv hpg a n
  -- Tie initialization, base call, loop, and final transfer together
  have hload := Program.evalRegs_loadInputs (List.range (k + 1)) (k + 1)
    (Regs.ofInputs (List.ofFn v)) (fun x hx => List.mem_range.mp hx)
  set r₁ : Regs := fun i =>
    if h : k + 1 ≤ i ∧ i < k + 1 + (List.range (k + 1)).length
    then Regs.ofInputs (List.ofFn v) ((List.range (k + 1))[i - (k + 1)]'(by omega))
    else Regs.ofInputs (List.ofFn v) i
  set r₂ : Regs := r₁.write regC 0
  have hr₂_a : ∀ i : Fin k, r₂ (k + 1 + i.val) = a i := by
    intro i
    simp only [r₂, Regs.write, Function.update_of_ne (show k + 1 + i.val ≠ regC by omega), r₁]
    have hcond : k + 1 ≤ k + 1 + i.val ∧ k + 1 + i.val < k + 1 + (List.range (k + 1)).length := by
      simp only [List.length_range]; omega
    rw [dite_eq_left hcond]
    have hidx : k + 1 + i.val - (k + 1) = i.val := Nat.add_sub_cancel_left (k + 1) i.val
    simp only [hidx, List.getElem_range, Regs.ofInputs, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (by simp only [List.length_ofFn]; omega)]
    simp only [Option.getD_some, List.getElem_ofFn]
    rfl
  have hr₂_n : r₂ regN = n := by
    simp only [r₂, Regs.write, Function.update_of_ne (show regN ≠ regC by omega), r₁]
    have hcond : k + 1 ≤ regN ∧ regN < k + 1 + (List.range (k + 1)).length := by simp [regN]; omega
    rw [dite_eq_left hcond]
    have hidx : regN - (k + 1) = k := by omega
    simp only [hidx, List.getElem_range, Regs.ofInputs, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (by simp : k < (List.ofFn v).length)]
    simp only [Option.getD_some, List.getElem_ofFn]
    rfl
  have hr₂_c : r₂ regC = 0 := by simp [r₂, Regs.write]
  have hsaved_map : savedA.map r₂ = List.ofFn a := by
    apply List.ext_getElem (by simp [savedA])
    intro i hi₁ hi₂
    simp only [List.length_map, List.length_range', savedA] at hi₁
    simp only [List.getElem_map, savedA, List.getElem_range', Nat.one_mul, List.getElem_ofFn]
    exact hr₂_a ⟨i, hi₁⟩
  rw [precFun, ← precTail_eq_precFun]
  have heval_prog : evalRegs prog (Regs.ofInputs (List.ofFn v)) =
      (evalRegs (Program.callSubroutine pf savedA regAcc scratch) r₂).bind fun r_f =>
        (evalRegs (Program.whileNe regC regN body) r_f).bind (evalRegs [Instr.T regAcc 0]) := by
    simp only [prog]
    rw [evalRegs_seq, hload, part_some_bind, evalRegs_seq, evalRegs_Z, part_some_bind, evalRegs_seq]
    change (evalRegs (pf.callSubroutine savedA regAcc scratch) r₂).bind
      (evalRegs ((Program.whileNe regC regN body).seq [Instr.T regAcc 0])) = _
    congr 1; funext r_f
    exact evalRegs_seq _ _ r_f
  rw [heval_prog]
  apply Part.ext
  intro res
  simp only [Part.mem_map_iff, Part.mem_bind_iff]
  constructor
  · rintro ⟨r_out, ⟨r_f, hrf, r_end, htail, hcopy⟩, rfl⟩
    rw [evalRegs_T, Part.mem_some_iff] at hcopy
    subst hcopy
    obtain ⟨hf_out, hf_frame⟩ := Program.mem_evalRegs_callSubroutine hsaved_lt hrf
    rw [hsaved_map, hpf] at hf_out
    have hrf_a : ∀ i : Fin k, r_f (k + 1 + i.val) = a i := fun i => by
      rw [hf_frame (k + 1 + i.val) (by omega) (by omega), hr₂_a i]
    have hrf_n : r_f regN = n := by rw [hf_frame regN (by omega) (by omega), hr₂_n]
    have hrf_c : r_f regC = 0 := by rw [hf_frame regC (by omega) (by omega), hr₂_c]
    have hl := hloop n 0 r_f (Nat.zero_add n) hrf_a hrf_n hrf_c
    refine ⟨r_f regAcc, hf_out, ?_⟩
    rw [← hl, Part.mem_map_iff]
    exact ⟨r_end, htail, by simp [Regs.output, Regs.write, Regs.read, regAcc]⟩
  · rintro ⟨acc₀, hacc₀, hres⟩
    have hdom_f : (evalRegs (Program.callSubroutine pf savedA regAcc scratch) r₂).Dom := by
      rw [Program.evalRegs_callSubroutine_dom pf savedA regAcc scratch r₂ hsaved_lt,
        hsaved_map, hpf]
      exact hacc₀.fst
    let r_f := (evalRegs (Program.callSubroutine pf savedA regAcc scratch) r₂).get hdom_f
    have hrf : r_f ∈ evalRegs (Program.callSubroutine pf savedA regAcc scratch) r₂ :=
      Part.get_mem hdom_f
    obtain ⟨hf_out, hf_frame⟩ := Program.mem_evalRegs_callSubroutine hsaved_lt hrf
    rw [hsaved_map, hpf] at hf_out
    have hacc_eq : acc₀ = r_f regAcc := Part.mem_unique hacc₀ hf_out
    subst hacc_eq
    have hrf_a : ∀ i : Fin k, r_f (k + 1 + i.val) = a i := fun i => by
      rw [hf_frame (k + 1 + i.val) (by omega) (by omega), hr₂_a i]
    have hrf_n : r_f regN = n := by rw [hf_frame regN (by omega) (by omega), hr₂_n]
    have hrf_c : r_f regC = 0 := by rw [hf_frame regC (by omega) (by omega), hr₂_c]
    have hl := hloop n 0 r_f (Nat.zero_add n) hrf_a hrf_n hrf_c
    rw [← hl, Part.mem_map_iff] at hres
    obtain ⟨r_end, htail, rfl⟩ := hres
    refine ⟨r_end.write 0 (r_end.read regAcc),
      ⟨r_f, hrf, r_end, htail, by simp [evalRegs_T]⟩, ?_⟩
    simp [Regs.output, Regs.write, Regs.read, regAcc]

/-! ## Unbounded Minimization (μ-Recursion) -/

private theorem evalRegs_incIfNe (regFlag regZero regC : ℕ) (r : Regs) :
    evalRegs [Instr.J regFlag regZero 2, Instr.S regC] r =
      Part.some (if r regFlag = r regZero then r else r.write regC (r regC + 1)) := by
  rw [Part.eq_some_iff, mem_evalRegs_iff]
  by_cases heq : r regFlag = r regZero
  · simp only [heq, ↓reduceIte]
    exact ⟨⟨2, r⟩, .single (Step.jump_eq (s := ⟨0, r⟩) rfl heq), by simp [State.isHalted], rfl⟩
  · simp only [heq, ↓reduceIte]
    have h1 : Step [Instr.J regFlag regZero 2, Instr.S regC] ⟨0, r⟩ ⟨1, r⟩ :=
      Step.jump_ne (s := ⟨0, r⟩) rfl heq
    have h2 : Step [Instr.J regFlag regZero 2, Instr.S regC] ⟨1, r⟩
        ⟨2, r.write regC (r regC + 1)⟩ :=
      Step.succ (s := ⟨1, r⟩) rfl
    exact ⟨⟨2, r.write regC (r regC + 1)⟩, .head h1 (.single h2), by simp [State.isHalted], rfl⟩

private theorem rfind_map_in {k : ℕ} (a : Fin k → ℕ) (r : Regs)
    (ha : ∀ i : Fin k, r (k + i.val) = a i) :
    (List.range' k k ++ [2 * k]).map r = List.ofFn (Fin.snoc a (r (2 * k))) := by
  apply List.ext_getElem (by simp)
  intro i hi₁ hi₂
  simp only [List.length_map, List.length_append, List.length_range', List.length_singleton] at hi₁
  simp only [List.getElem_map, List.getElem_ofFn]
  by_cases hk : i < k
  · rw [List.getElem_append_left (by simp [hk])]
    simp only [List.getElem_range', Nat.one_mul]
    have h1 : (⟨i, by omega⟩ : Fin (k + 1)) = (⟨i, hk⟩ : Fin k).castSucc := rfl
    rw [h1, Fin.snoc_castSucc]
    exact ha ⟨i, hk⟩
  · have hk' : i = k := by omega
    rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_range', hk', Nat.sub_self, List.getElem_cons_zero]
    have h1 : (⟨k, by omega⟩ : Fin (k + 1)) = Fin.last k := rfl
    rw [h1, Fin.snoc_last]

private theorem rfind_iter_mp {k : ℕ} {f : (Fin (k + 1) → ℕ) → Part ℕ} {pf : Program}
    (hpf : Computes (k + 1) pf f) (a : Fin k → ℕ) :
    let savedA := List.range' k k
    let regC := 2 * k
    let regZero := 2 * k + 1
    let regFlag := 2 * k + 2
    let scratch := 2 * k + 3
    let body := Program.seq
      (Program.callSubroutine pf (savedA ++ [regC]) regFlag scratch)
      [Instr.J regFlag regZero 2, Instr.S regC]
    ∀ (iters : ℕ) (r r' : Regs),
      (∀ i : Fin k, r (k + i.val) = a i) →
      r regZero = 0 →
      r regFlag ≠ 0 →
      r' ∈ Program.iterWhile regFlag regZero (evalRegs body) iters r →
      0 ∈ f (Fin.snoc a (r' regC)) ∧
        ∀ m, r regC ≤ m → m < r' regC → ∃ v ≠ 0, v ∈ f (Fin.snoc a m) := by
  intro savedA regC regZero regFlag scratch body iters
  have hin_lt : ∀ x ∈ savedA ++ [regC], x < scratch := by
    intro x hx
    simp only [List.mem_append, List.mem_singleton, savedA, List.mem_range'] at hx
    rcases hx with hx | rfl <;> omega
  induction iters with
  | zero =>
    intro r r' _ hZ hF hmem
    simp [Program.iterWhile, hZ, hF] at hmem
  | succ iters ih =>
    intro r r' ha hZ hF hmem
    have hne : r regFlag ≠ r regZero := by omega
    simp only [Program.iterWhile, hne, ↓reduceIte, Part.mem_bind_iff, body, evalRegs_seq] at hmem
    obtain ⟨r_mid, ⟨r_f, hrf, hstep⟩, hrest⟩ := hmem
    rw [evalRegs_incIfNe, Part.mem_some_iff] at hstep
    subst hstep
    obtain ⟨hf_out, hf_frame⟩ := Program.mem_evalRegs_callSubroutine hin_lt hrf
    rw [rfind_map_in a r ha, hpf] at hf_out
    have hrf_z : r_f regZero = 0 := by rw [hf_frame regZero (by omega) (by omega), hZ]
    have hrf_c : r_f regC = r regC := hf_frame regC (by omega) (by omega)
    have hrf_a : ∀ i : Fin k, r_f (k + i.val) = a i := fun i => by
      rw [hf_frame (k + i.val) (by omega) (by omega), ha i]
    by_cases hfz : r_f regFlag = r_f regZero
    · rw [ite_eq_left hfz] at hrest
      have hzero : r_f regFlag = 0 := by omega
      have hrest_eq : r' = r_f := by
        cases iters with
        | zero =>
          simp only [Program.iterWhile, hfz, ↓reduceIte, Part.mem_some_iff] at hrest
          exact hrest
        | succ _ =>
          simp only [Program.iterWhile, hfz, ↓reduceIte, Part.mem_some_iff] at hrest
          exact hrest
      subst hrest_eq
      refine ⟨by rwa [hrf_c, ← hzero], fun m hm₁ hm₂ => by omega⟩
    · rw [ite_eq_right hfz] at hrest
      have hne0 : r_f regFlag ≠ 0 := by omega
      have hmid_a : ∀ i : Fin k, (r_f.write regC (r_f regC + 1)) (k + i.val) = a i := fun i => by
        simp only [Regs.write, Function.update_of_ne (show k + i.val ≠ regC by omega)]
        exact hrf_a i
      have hmid_z : (r_f.write regC (r_f regC + 1)) regZero = 0 := by
        simp only [Regs.write, Function.update_of_ne (show regZero ≠ regC by omega)]
        exact hrf_z
      have hmid_f : (r_f.write regC (r_f regC + 1)) regFlag ≠ 0 := by
        simp only [Regs.write, Function.update_of_ne (show regFlag ≠ regC by omega)]
        exact hne0
      have hmid_c : (r_f.write regC (r_f regC + 1)) regC = r regC + 1 := by
        simp [Regs.write, hrf_c]
      obtain ⟨h0, hlt⟩ := ih _ r' hmid_a hmid_z hmid_f hrest
      refine ⟨h0, fun m hm₁ hm₂ => ?_⟩
      by_cases hmc : m = r regC
      · subst hmc; exact ⟨r_f regFlag, hne0, hf_out⟩
      · exact hlt m (by omega) hm₂

private theorem rfind_iter_mpr {k : ℕ} {f : (Fin (k + 1) → ℕ) → Part ℕ} {pf : Program}
    (hpf : Computes (k + 1) pf f) (a : Fin k → ℕ) :
    let savedA := List.range' k k
    let regC := 2 * k
    let regZero := 2 * k + 1
    let regFlag := 2 * k + 2
    let scratch := 2 * k + 3
    let body := Program.seq
      (Program.callSubroutine pf (savedA ++ [regC]) regFlag scratch)
      [Instr.J regFlag regZero 2, Instr.S regC]
    ∀ (d : ℕ) (r : Regs) (m : ℕ),
      r regC + d = m →
      (∀ i : Fin k, r (k + i.val) = a i) →
      r regZero = 0 →
      r regFlag ≠ 0 →
      0 ∈ f (Fin.snoc a m) →
      (∀ j, r regC ≤ j → j < m → ∃ v ≠ 0, v ∈ f (Fin.snoc a j)) →
      ∃ r', r' ∈ Program.iterWhile regFlag regZero (evalRegs body) (d + 1) r ∧ r' regC = m := by
  intro savedA regC regZero regFlag scratch body d
  have hin_lt : ∀ x ∈ savedA ++ [regC], x < scratch := by
    intro x hx
    simp only [List.mem_append, List.mem_singleton, savedA, List.mem_range'] at hx
    rcases hx with hx | rfl <;> omega
  induction d with
  | zero =>
    intro r m hdm ha hZ hF h0 _
    have hcm : r regC = m := by omega
    have hdom_f : (evalRegs (Program.callSubroutine pf (savedA ++ [regC])
        regFlag scratch) r).Dom := by
      rw [Program.evalRegs_callSubroutine_dom pf _ regFlag scratch r hin_lt,
        rfind_map_in a r ha, hpf, hcm]
      exact h0.fst
    let r_f := (evalRegs (Program.callSubroutine pf (savedA ++ [regC]) regFlag scratch) r).get
      hdom_f
    have hrf : r_f ∈ evalRegs (Program.callSubroutine pf (savedA ++ [regC]) regFlag scratch) r :=
      Part.get_mem hdom_f
    obtain ⟨hf_out, hf_frame⟩ := Program.mem_evalRegs_callSubroutine hin_lt hrf
    rw [rfind_map_in a r ha, hpf, hcm] at hf_out
    have hrf_flag : r_f regFlag = 0 := Part.mem_unique hf_out h0
    have hrf_z : r_f regZero = 0 := by rw [hf_frame regZero (by omega) (by omega), hZ]
    have hrf_c : r_f regC = m := by rw [hf_frame regC (by omega) (by omega), hcm]
    refine ⟨r_f, ?_, hrf_c⟩
    have hne : r regFlag ≠ r regZero := by omega
    simp only [Program.iterWhile, hne, ↓reduceIte, Part.mem_bind_iff, body, evalRegs_seq]
    refine ⟨r_f, ⟨r_f, hrf, ?_⟩, ?_⟩
    · rw [evalRegs_incIfNe, Part.mem_some_iff]
      have hfz : r_f regFlag = r_f regZero := by omega
      rw [ite_eq_left hfz]
    · have hfz : r_f regFlag = r_f regZero := by omega
      simp [hfz]
  | succ d ih =>
    intro r m hdm ha hZ hF h0 hlt
    obtain ⟨v, hv_ne, hv_mem⟩ := hlt (r regC) (le_refl _) (by omega)
    have hdom_f : (evalRegs (Program.callSubroutine pf (savedA ++ [regC])
        regFlag scratch) r).Dom := by
      rw [Program.evalRegs_callSubroutine_dom pf _ regFlag scratch r hin_lt,
        rfind_map_in a r ha, hpf]
      exact hv_mem.fst
    let r_f := (evalRegs (Program.callSubroutine pf (savedA ++ [regC]) regFlag scratch) r).get
      hdom_f
    have hrf : r_f ∈ evalRegs (Program.callSubroutine pf (savedA ++ [regC]) regFlag scratch) r :=
      Part.get_mem hdom_f
    obtain ⟨hf_out, hf_frame⟩ := Program.mem_evalRegs_callSubroutine hin_lt hrf
    rw [rfind_map_in a r ha, hpf] at hf_out
    have hrf_flag : r_f regFlag = v := Part.mem_unique hf_out hv_mem
    have hrf_z : r_f regZero = 0 := by rw [hf_frame regZero (by omega) (by omega), hZ]
    have hrf_c : r_f regC = r regC := hf_frame regC (by omega) (by omega)
    have hrf_a : ∀ i : Fin k, r_f (k + i.val) = a i := fun i => by
      rw [hf_frame (k + i.val) (by omega) (by omega), ha i]
    let r_mid := r_f.write regC (r_f regC + 1)
    have hmid_c : r_mid regC = r regC + 1 := by simp [r_mid, Regs.write, hrf_c]
    have hmid_a : ∀ i : Fin k, r_mid (k + i.val) = a i := fun i => by
      simp only [r_mid, Regs.write, Function.update_of_ne (show k + i.val ≠ regC by omega)]
      exact hrf_a i
    have hmid_z : r_mid regZero = 0 := by
      simp only [r_mid, Regs.write, Function.update_of_ne (show regZero ≠ regC by omega)]
      exact hrf_z
    have hmid_f : r_mid regFlag ≠ 0 := by
      simp only [r_mid, Regs.write, Function.update_of_ne (show regFlag ≠ regC by omega)]
      omega
    obtain ⟨r', hr', hr'c⟩ := ih r_mid m (by omega) hmid_a hmid_z hmid_f h0
      (fun j hj₁ hj₂ => hlt j (by omega) hj₂)
    refine ⟨r', ?_, hr'c⟩
    have hne : r regFlag ≠ r regZero := by omega
    rw [Program.iterWhile]
    simp only [hne, ↓reduceIte, Part.mem_bind_iff, body, evalRegs_seq]
    refine ⟨r_mid, ⟨r_f, hrf, ?_⟩, hr'⟩
    rw [evalRegs_incIfNe, Part.mem_some_iff]
    have hfz : r_f regFlag ≠ r_f regZero := by omega
    rw [ite_eq_right hfz]

/-- `URM.Computable` is closed under arbitrary-arity unbounded minimization (`Nat.rfind`). -/
theorem Computable.rfind {k : ℕ} {f : (Fin (k + 1) → ℕ) → Part ℕ}
    (hf : Computable (k + 1) f) :
    Computable k fun a =>
      Nat.rfind fun m => (fun v => decide (v = 0)) <$> f (Fin.snoc a m) := by
  obtain ⟨pf, hpf⟩ := hf
  let savedA := List.range' k k
  let regC := 2 * k
  let regZero := 2 * k + 1
  let regFlag := 2 * k + 2
  let scratch := 2 * k + 3
  let body := Program.seq
    (Program.callSubroutine pf (savedA ++ [regC]) regFlag scratch)
    [Instr.J regFlag regZero 2, Instr.S regC]
  let prog :=
    Program.seq (Program.loadInputs (List.range k) k)
      (Program.seq [Instr.Z regC]
        (Program.seq [Instr.Z regZero]
          (Program.seq [Instr.Z regFlag]
            (Program.seq [Instr.S regFlag]
              (Program.seq (Program.whileNe regFlag regZero body) [Instr.T regC 0])))))
  refine ⟨prog, computes_of_evalRegs fun a => ?_⟩
  have hiter_mp := rfind_iter_mp hpf a
  have hiter_mpr := rfind_iter_mpr hpf a
  -- Assemble full program semantics
  have hload := Program.evalRegs_loadInputs (List.range k) k
    (Regs.ofInputs (List.ofFn a)) (fun x hx => List.mem_range.mp hx)
  set r₁ : Regs := fun i =>
    if h : k ≤ i ∧ i < k + (List.range k).length
    then Regs.ofInputs (List.ofFn a) ((List.range k)[i - k]'(by omega))
    else Regs.ofInputs (List.ofFn a) i
  set r₂ : Regs := (((r₁.write regC 0).write regZero 0).write regFlag 0).write regFlag 1
  have hr₂_a : ∀ i : Fin k, r₂ (k + i.val) = a i := by
    intro i
    simp only [r₂, Regs.write,
      Function.update_of_ne (show k + i.val ≠ regFlag by omega),
      Function.update_of_ne (show k + i.val ≠ regZero by omega),
      Function.update_of_ne (show k + i.val ≠ regC by omega), r₁]
    have hcond : k ≤ k + i.val ∧ k + i.val < k + (List.range k).length := by simp
    rw [dite_eq_left hcond]
    have hidx : k + i.val - k = i.val := Nat.add_sub_cancel_left k i.val
    simp only [hidx, List.getElem_range, Regs.ofInputs, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (by simp)]
    simp
  have hr₂_c : r₂ regC = 0 := by
    simp [r₂, Regs.write,
      Function.update_of_ne (show regC ≠ regFlag by omega),
      Function.update_of_ne (show regC ≠ regZero by omega)]
  have hr₂_z : r₂ regZero = 0 := by
    simp [r₂, Regs.write, Function.update_of_ne (show regZero ≠ regFlag by omega)]
  have hr₂_f : r₂ regFlag ≠ 0 := by simp [r₂, Regs.write]
  have heval_prog : evalRegs prog (Regs.ofInputs (List.ofFn a)) =
      (evalRegs (Program.whileNe regFlag regZero body) r₂).bind (evalRegs [Instr.T regC 0]) := by
    simp only [prog, evalRegs_seq, hload, part_some_bind, evalRegs_Z, evalRegs_S,
      Regs.write_read_self, Nat.zero_add]
    rfl
  rw [heval_prog]
  apply Part.ext
  intro m
  rw [@Nat.mem_rfind (fun m => (fun v => decide (v = 0)) <$> f (Fin.snoc a m))]
  simp only [Functor.map, Part.mem_map_iff, Part.mem_bind_iff, evalRegs_T, Part.mem_some_iff]
  constructor
  · rintro ⟨r_out, ⟨r_end, hwhile, rfl⟩, rfl⟩
    obtain ⟨iters, hiter⟩ := (Program.mem_evalRegs_whileNe_iff regFlag regZero body r₂ r_end).mp
      hwhile
    obtain ⟨h0, hlt⟩ := hiter_mp iters r₂ r_end hr₂_a hr₂_z hr₂_f hiter
    have hout : (r_end.write 0 (r_end.read regC)).output = r_end regC := by
      simp [Regs.output, Regs.write, Regs.read]
    rw [hout]
    refine ⟨⟨0, h0, by simp⟩, fun {j} hj => ?_⟩
    obtain ⟨v, hv_ne, hv_mem⟩ := hlt j (by dsimp only [regC] at hr₂_c; omega) hj
    exact ⟨v, hv_mem, by simp [hv_ne]⟩
  · rintro ⟨⟨v₀, hv₀_mem, hv₀_eq⟩, hmin⟩
    have hv₀_zero : v₀ = 0 := by simpa using hv₀_eq
    subst hv₀_zero
    have hlt : ∀ j, r₂ regC ≤ j → j < m → ∃ v ≠ 0, v ∈ f (Fin.snoc a j) := by
      intro j _ hj
      obtain ⟨v, hv_mem, hv_eq⟩ := hmin hj
      exact ⟨v, by simpa using hv_eq, hv_mem⟩
    obtain ⟨r_end, hiter, hr_end_c⟩ :=
      hiter_mpr m r₂ m (by dsimp only [regC] at hr₂_c; omega) hr₂_a hr₂_z hr₂_f hv₀_mem hlt
    have hwhile : r_end ∈ evalRegs (Program.whileNe regFlag regZero body) r₂ :=
      (Program.mem_evalRegs_whileNe_iff regFlag regZero body r₂ r_end).mpr ⟨m + 1, hiter⟩
    refine ⟨r_end.write 0 (r_end.read regC), ⟨r_end, hwhile, rfl⟩, ?_⟩
    simp [Regs.output, Regs.write, Regs.read, regC, hr_end_c]

/-! ## Arithmetic and Pairing via URM Closure -/

/-- Addition is URM-computable. -/
theorem Computable.add : Computable 2 fun v => Part.some (v 0 + v 1) := by
  have hg : Computable 3 fun w => Part.some (w 2 + 1) :=
    (Computable.comp₁ Computable.succ (Computable.proj (n := 3) 2)).of_eq fun w => by simp
  refine (Computable.prec (Computable.proj (n := 1) 0) hg).of_eq fun v => ?_
  simp only [precFun, Fin.last]
  change (v 1).rec (Part.some (v 0))
    (fun y ih => ih.bind fun acc => Part.some (acc + 1)) = Part.some (v 0 + v 1)
  induction v 1 with
  | zero => simp
  | succ y ih => simp [ih, Nat.add_assoc]

/-- Multiplication is URM-computable. -/
theorem Computable.mul : Computable 2 fun v => Part.some (v 0 * v 1) := by
  have hg : Computable 3 fun w => Part.some (w 2 + w 0) :=
    (Computable.comp₂ Computable.add (Computable.proj (n := 3) 2)
      (Computable.proj (n := 3) 0)).of_eq fun w => by simp
  refine (Computable.prec (Computable.zero 1) hg).of_eq fun v => ?_
  simp only [precFun, Fin.last]
  change (v 1).rec (Part.some 0)
    (fun y ih => ih.bind fun acc => Part.some (acc + v 0)) = Part.some (v 0 * v 1)
  induction v 1 with
  | zero => simp
  | succ y ih =>
    simp only [ih, part_some_bind, Nat.mul_add, Nat.mul_one]

/-- Predecessor `n ↦ n - 1` is URM-computable. -/
theorem Computable.pred : Computable 1 fun v => Part.some (v 0 - 1) := by
  refine (Computable.prec (k := 0) (Computable.zero 0) (Computable.proj (n := 2) 0)).of_eq
    fun v => ?_
  simp only [precFun, Fin.last]
  change (v 0).rec (Part.some 0)
    (fun y ih => ih.bind fun _ => Part.some y) = Part.some (v 0 - 1)
  cases v 0 with
  | zero => rfl
  | succ y =>
    have hdom : ∀ m : ℕ,
        (Nat.rec (motive := fun _ => Part ℕ) (Part.some 0)
          (fun y ih => ih.bind fun _ => Part.some y) m).Dom := by
      intro m
      induction m with
      | zero => trivial
      | succ m ih => exact ⟨ih, trivial⟩
    apply Part.ext; intro z
    simp only [Part.mem_bind_iff, Part.mem_some_iff, Nat.add_sub_cancel]
    exact ⟨fun ⟨_, _, hz⟩ => hz, fun hz => ⟨_, Part.get_mem (hdom y), hz⟩⟩

/-- Truncated subtraction `a - b` is URM-computable. -/
theorem Computable.sub : Computable 2 fun v => Part.some (v 0 - v 1) := by
  have hg : Computable 3 fun w => Part.some (w 2 - 1) :=
    (Computable.comp₁ Computable.pred (Computable.proj (n := 3) 2)).of_eq fun w => by simp
  refine (Computable.prec (Computable.proj (n := 1) 0) hg).of_eq fun v => ?_
  simp only [precFun, Fin.last]
  change (v 1).rec (Part.some (v 0))
    (fun y ih => ih.bind fun acc => Part.some (acc - 1)) = Part.some (v 0 - v 1)
  induction v 1 with
  | zero => simp
  | succ y ih =>
    dsimp only
    rw [ih, part_some_bind]
    rfl

/-- Conditional `if c = 0 then a else b` (arguments `![a, b, c]`) is URM-computable. -/
theorem Computable.condZero :
    Computable 3 fun v => Part.some (if v 2 = 0 then v 0 else v 1) := by
  refine (Computable.prec (k := 2) (Computable.proj (n := 2) 0)
    (Computable.proj (n := 4) 1)).of_eq fun v => ?_
  simp only [precFun, Fin.last]
  change (v 2).rec (Part.some (v 0))
    (fun _ ih => ih.bind fun _ => Part.some (v 1)) =
    Part.some (if v 2 = 0 then v 0 else v 1)
  cases v 2 with
  | zero => rfl
  | succ y =>
    have hdom : ∀ m : ℕ,
        (Nat.rec (motive := fun _ => Part ℕ) (Part.some (v 0))
          (fun _ ih => ih.bind fun _ => Part.some (v 1)) m).Dom := by
      intro m
      induction m with
      | zero => trivial
      | succ m ih => exact ⟨ih, trivial⟩
    apply Part.ext; intro z
    simp only [Part.mem_bind_iff, Part.mem_some_iff, Nat.succ_ne_zero, ↓reduceIte]
    exact ⟨fun ⟨_, _, hz⟩ => hz, fun hz => ⟨_, Part.get_mem (hdom y), hz⟩⟩

private theorem sqrt_succ_eq (y : ℕ) :
    Nat.sqrt (y + 1) = if (Nat.sqrt y + 1) * (Nat.sqrt y + 1) - (y + 1) = 0
      then Nat.sqrt y + 1 else Nat.sqrt y := by
  have hle : Nat.sqrt y * Nat.sqrt y ≤ y := Nat.sqrt_le y
  have hlt : y < (Nat.sqrt y + 1) * (Nat.sqrt y + 1) := Nat.lt_succ_sqrt y
  by_cases h : (Nat.sqrt y + 1) * (Nat.sqrt y + 1) - (y + 1) = 0
  · rw [ite_eq_left h]
    have heq : y + 1 = (Nat.sqrt y + 1) * (Nat.sqrt y + 1) := by omega
    rw [heq, Nat.sqrt_eq]
  · rw [ite_eq_right h]
    have h1 : Nat.sqrt y ≤ Nat.sqrt (y + 1) := Nat.sqrt_le_sqrt (Nat.le_succ y)
    have h2 : Nat.sqrt (y + 1) < Nat.sqrt y + 1 := Nat.sqrt_lt'.mpr (by rw [sq]; omega)
    omega

/-- Integer square root `Nat.sqrt` is URM-computable. -/
theorem Computable.sqrt : Computable 1 fun v => Part.some (Nat.sqrt (v 0)) := by
  have hih1 : Computable 2 fun w => Part.some (w 1 + 1) :=
    (Computable.comp₁ Computable.succ (Computable.proj (n := 2) 1)).of_eq fun w => by simp
  have hy1 : Computable 2 fun w => Part.some (w 0 + 1) :=
    (Computable.comp₁ Computable.succ (Computable.proj (n := 2) 0)).of_eq fun w => by simp
  have hsq : Computable 2 fun w => Part.some ((w 1 + 1) * (w 1 + 1)) :=
    (Computable.comp₂ Computable.mul hih1 hih1).of_eq fun w => by simp
  have hdiff : Computable 2 fun w => Part.some ((w 1 + 1) * (w 1 + 1) - (w 0 + 1)) :=
    (Computable.comp₂ Computable.sub hsq hy1).of_eq fun w => by simp
  have hstep : Computable 2 fun w =>
      Part.some (if (w 1 + 1) * (w 1 + 1) - (w 0 + 1) = 0 then w 1 + 1 else w 1) :=
    Computable.comp₃_total Computable.condZero hih1 (Computable.proj (n := 2) 1) hdiff
  refine (Computable.prec (k := 0) (Computable.zero 0) hstep).of_eq fun v => ?_
  simp only [precFun, Fin.last]
  change (v 0).rec (Part.some 0)
    (fun y ih => ih.bind fun acc =>
      Part.some (if (acc + 1) * (acc + 1) - (y + 1) = 0 then acc + 1 else acc)) =
    Part.some (Nat.sqrt (v 0))
  induction v 0 with
  | zero => simp
  | succ y ih =>
    dsimp only
    rw [ih, part_some_bind, sqrt_succ_eq]

/-- `Nat.pair` is URM-computable. -/
theorem Computable.natPair : Computable 2 fun v => Part.some (Nat.pair (v 0) (v 1)) := by
  have ha : Computable 2 fun v => Part.some (v 0) := Computable.proj 0
  have hb : Computable 2 fun v => Part.some (v 1) := Computable.proj 1
  have ha1 : Computable 2 fun v => Part.some (v 0 + 1) :=
    (Computable.comp₁ Computable.succ ha).of_eq fun v => by simp
  have hlt : Computable 2 fun v => Part.some (v 0 + 1 - v 1) :=
    (Computable.comp₂ Computable.sub ha1 hb).of_eq fun v => by simp
  have hbb : Computable 2 fun v => Part.some (v 1 * v 1) :=
    (Computable.comp₂ Computable.mul hb hb).of_eq fun v => by simp
  have hbranch1 : Computable 2 fun v => Part.some (v 1 * v 1 + v 0) :=
    (Computable.comp₂ Computable.add hbb ha).of_eq fun v => by simp
  have haa : Computable 2 fun v => Part.some (v 0 * v 0) :=
    (Computable.comp₂ Computable.mul ha ha).of_eq fun v => by simp
  have haa_a : Computable 2 fun v => Part.some (v 0 * v 0 + v 0) :=
    (Computable.comp₂ Computable.add haa ha).of_eq fun v => by simp
  have hbranch2 : Computable 2 fun v => Part.some (v 0 * v 0 + v 0 + v 1) :=
    (Computable.comp₂ Computable.add haa_a hb).of_eq fun v => by simp
  refine (Computable.comp₃_total Computable.condZero hbranch1 hbranch2 hlt).of_eq fun v => ?_
  congr 1
  simp only [Nat.pair]
  by_cases h : v 0 < v 1
  · have h0 : v 0 + 1 - v 1 = 0 := by omega
    simp [h, h0]
  · have h0 : v 0 + 1 - v 1 ≠ 0 := by omega
    simp [h, h0]

/-- The left projection `(Nat.unpair n).1` is URM-computable. -/
theorem Computable.natUnpairLeft :
    Computable 1 fun v => Part.some (Nat.unpair (v 0)).1 := by
  have hn : Computable 1 fun v => Part.some (v 0) := Computable.proj 0
  have hs : Computable 1 fun v => Part.some (Nat.sqrt (v 0)) := Computable.sqrt
  have hss : Computable 1 fun v => Part.some (Nat.sqrt (v 0) * Nat.sqrt (v 0)) :=
    (Computable.comp₂ Computable.mul hs hs).of_eq fun v => by simp
  have hr : Computable 1 fun v => Part.some (v 0 - Nat.sqrt (v 0) * Nat.sqrt (v 0)) :=
    (Computable.comp₂ Computable.sub hn hss).of_eq fun v => by simp
  have hr1 : Computable 1 fun v => Part.some (v 0 - Nat.sqrt (v 0) * Nat.sqrt (v 0) + 1) :=
    (Computable.comp₁ Computable.succ hr).of_eq fun v => by simp
  have hlt : Computable 1 fun v =>
      Part.some (v 0 - Nat.sqrt (v 0) * Nat.sqrt (v 0) + 1 - Nat.sqrt (v 0)) :=
    (Computable.comp₂ Computable.sub hr1 hs).of_eq fun v => by simp
  refine (Computable.comp₃_total Computable.condZero hr hs hlt).of_eq fun v => ?_
  congr 1
  simp only [Nat.unpair]
  by_cases h : v 0 - Nat.sqrt (v 0) * Nat.sqrt (v 0) < Nat.sqrt (v 0)
  · have h0 : v 0 - Nat.sqrt (v 0) * Nat.sqrt (v 0) + 1 - Nat.sqrt (v 0) = 0 := by omega
    simp [h, h0]
  · have h0 : v 0 - Nat.sqrt (v 0) * Nat.sqrt (v 0) + 1 - Nat.sqrt (v 0) ≠ 0 := by omega
    simp [h, h0]

/-- The right projection `(Nat.unpair n).2` is URM-computable. -/
theorem Computable.natUnpairRight :
    Computable 1 fun v => Part.some (Nat.unpair (v 0)).2 := by
  have hn : Computable 1 fun v => Part.some (v 0) := Computable.proj 0
  have hs : Computable 1 fun v => Part.some (Nat.sqrt (v 0)) := Computable.sqrt
  have hss : Computable 1 fun v => Part.some (Nat.sqrt (v 0) * Nat.sqrt (v 0)) :=
    (Computable.comp₂ Computable.mul hs hs).of_eq fun v => by simp
  have hr : Computable 1 fun v => Part.some (v 0 - Nat.sqrt (v 0) * Nat.sqrt (v 0)) :=
    (Computable.comp₂ Computable.sub hn hss).of_eq fun v => by simp
  have hrs : Computable 1 fun v =>
      Part.some (v 0 - Nat.sqrt (v 0) * Nat.sqrt (v 0) - Nat.sqrt (v 0)) :=
    (Computable.comp₂ Computable.sub hr hs).of_eq fun v => by simp
  have hr1 : Computable 1 fun v => Part.some (v 0 - Nat.sqrt (v 0) * Nat.sqrt (v 0) + 1) :=
    (Computable.comp₁ Computable.succ hr).of_eq fun v => by simp
  have hlt : Computable 1 fun v =>
      Part.some (v 0 - Nat.sqrt (v 0) * Nat.sqrt (v 0) + 1 - Nat.sqrt (v 0)) :=
    (Computable.comp₂ Computable.sub hr1 hs).of_eq fun v => by simp
  refine (Computable.comp₃_total Computable.condZero hs hrs hlt).of_eq fun v => ?_
  congr 1
  simp only [Nat.unpair]
  by_cases h : v 0 - Nat.sqrt (v 0) * Nat.sqrt (v 0) < Nat.sqrt (v 0)
  · have h0 : v 0 - Nat.sqrt (v 0) * Nat.sqrt (v 0) + 1 - Nat.sqrt (v 0) = 0 := by omega
    simp [h, h0]
  · have h0 : v 0 - Nat.sqrt (v 0) * Nat.sqrt (v 0) + 1 - Nat.sqrt (v 0) ≠ 0 := by omega
    simp [h, h0]

end Cslib.URM
