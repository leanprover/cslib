/-
Copyright (c) 2026 Ehab Saade, Mohamd Assi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ehab Saade, Mohamd Assi
-/

module

public import Cslib.Computability.Automata.DA.Basic
public import Cslib.Computability.Automata.TwoWayDA.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.SetTheory.Cardinal.NatCard

/-! # Shepherdson's Construction: Two-Way to One-Way Deterministic Automata

After reading a prefix `w`, the one-way automaton remembers a `TwoWayDA.ResponseTable`:
- `firstExit : Option State` is the state in which the head first leaves `⊢w` to the right;
- `reentry : State → Option State` maps a state `q`, in which the head re-enters `⊢w` at its last
  cell, to the state in which the head next leaves `⊢w` to the right.

In both cases `none` means that the head never leaves. If the two-way automaton has `n` states,
this gives `(n + 1) ^ (n + 1)` states.

## Main definitions

* `TwoWayDA.Crosses` and `TwoWayDA.Reaches`, step-free crossing and reachability relations.
* `TwoWayDA.CellExits` and `TwoWayDA.cross`, one-cell response tables.
* `TwoWayDA.ResponseTable`, the state type of Shepherdson's one-way automaton.
* `TwoWayDA.toDAFinAcc`, the equivalent `DA.FinAcc` over `TwoWayDA.ResponseTable State`.

## Main statements

* `TwoWayDA.language_toDAFinAcc`, `a.toDAFinAcc` recognises the same language as `a`.
* `TwoWayDA.card_toDAFinAcc_state`, the state space has cardinality `(n + 1) ^ (n + 1)`.

## References

* [Dexter C. Kozen, *Automata and Computability*, Lectures 17–18][Kozen1997]
* [John C. Shepherdson, *The Reduction of Two-Way Automata to One-Way Automata*,
  1959][Shepherdson1959]
-/

@[expose] public section

namespace Cslib.Automata.TwoWayDA

open Acceptor Set

variable {State Symbol : Type*}

/-! ### Semantics without step counting -/

/-- `a.Crosses t i q s`: started in state `q` at cell `i` of the tape `t`, the head first reaches
cell `i + 1` in state `s`. -/
inductive Crosses (a : TwoWayDA State Symbol) (t : ℕ → TapeSymbol Symbol) :
    ℕ → State → State → Prop
  /-- The head moves right immediately. -/
  | right {i q s} : a.tr q (t i) = (s, .right) → Crosses a t i q s
  /-- The head moves left, comes back to cell `i + 1` in state `q'`, and later crosses it. -/
  | left {i q p q' s} : a.tr q (t (i + 1)) = (p, .left) → Crosses a t i p q' →
      Crosses a t (i + 1) q' s → Crosses a t (i + 1) q s

/-- `a.Reaches t i s`: started in the initial configuration on the tape `t`, the head first reaches
cell `i` in state `s`. -/
inductive Reaches (a : TwoWayDA State Symbol) (t : ℕ → TapeSymbol Symbol) : ℕ → State → Prop
  /-- The head starts at cell `0` in the initial state. -/
  | zero : Reaches a t 0 a.start
  /-- The head reaches cell `i + 1` by crossing cell `i`. -/
  | succ {i q s} : Reaches a t i q → a.Crosses t i q s → Reaches a t (i + 1) s

/-- The head reaches cell `i + 1` iff it reaches cell `i` and then crosses it. -/
theorem reaches_succ_iff {a : TwoWayDA State Symbol} {t : ℕ → TapeSymbol Symbol} {i : ℕ}
    {s : State} : a.Reaches t (i + 1) s ↔ ∃ q, a.Reaches t i q ∧ a.Crosses t i q s := by
  constructor
  · rintro (_ | ⟨hr, hc⟩)
    exact ⟨_, hr, hc⟩
  · rintro ⟨q, hr, hc⟩
    exact .succ hr hc

/-- The head reaches cell `0` only in the initial state. -/
theorem reaches_zero_iff {a : TwoWayDA State Symbol} {t : ℕ → TapeSymbol Symbol} {s : State} :
    a.Reaches t 0 s ↔ a.start = s := by
  constructor
  · rintro ⟨⟩
    rfl
  · rintro rfl
    exact .zero

/-- The head crosses the left endmarker in a single step. -/
theorem crosses_tape_zero_iff {a : TwoWayDA State Symbol} {w : List Symbol} {q s : State} :
    a.Crosses (tape w) 0 q s ↔ (a.tr q .leftEnd).1 = s := by
  constructor
  · rintro ⟨hr⟩
    exact congrArg Prod.fst hr
  · rintro rfl
    exact .right (Prod.ext rfl (a.tr_leftEnd q))

/-- `a.Crosses t i` only depends on the cells up to `i`. -/
theorem Crosses.congr {a : TwoWayDA State Symbol} {t t' : ℕ → TapeSymbol Symbol} {i : ℕ}
    {q s : State} (h : a.Crosses t i q s) (ht : EqOn t t' (Iic i)) : a.Crosses t' i q s := by
  induction h with
  | right h => exact .right (by rw [← ht (mem_Iic.mpr le_rfl)]; exact h)
  | left h _ _ ih1 ih2 =>
    exact .left (by rw [← ht (mem_Iic.mpr le_rfl)]; exact h)
      (ih1 fun _ hj => ht (mem_Iic.mpr (Nat.le_succ_of_le (mem_Iic.mp hj)))) (ih2 ht)

/-- Two tapes that agree on the cells up to `i` have the same crossings of cell `i`. -/
theorem Crosses.congr_iff {a : TwoWayDA State Symbol} {t t' : ℕ → TapeSymbol Symbol} {i : ℕ}
    {q s : State} (ht : EqOn t t' (Iic i)) : a.Crosses t i q s ↔ a.Crosses t' i q s :=
  ⟨fun h => h.congr ht, fun h => h.congr ht.symm⟩

/-- `a.Reaches t i` only depends on the cells before `i`. -/
theorem Reaches.congr {a : TwoWayDA State Symbol} {t t' : ℕ → TapeSymbol Symbol} {i : ℕ}
    {s : State} (h : a.Reaches t i s) (ht : EqOn t t' (Iio i)) : a.Reaches t' i s := by
  induction h with
  | zero => exact .zero
  | succ _ hc ih =>
    exact .succ (ih fun _ hj => ht (mem_Iio.mpr (Nat.lt_succ_of_lt (mem_Iio.mp hj))))
      (hc.congr fun _ hj => ht (mem_Iio.mpr (Nat.lt_succ_of_le (mem_Iic.mp hj))))

/-- Two tapes that agree on the cells before `i` reach cell `i` in the same states. -/
theorem Reaches.congr_iff {a : TwoWayDA State Symbol} {t t' : ℕ → TapeSymbol Symbol} {i : ℕ}
    {s : State} (ht : EqOn t t' (Iio i)) : a.Reaches t i s ↔ a.Reaches t' i s :=
  ⟨fun h => h.congr ht, fun h => h.congr ht.symm⟩

/-- A crossing of cell `i` is realised by finitely many steps of the run. -/
theorem exists_iterate_of_crosses {a : TwoWayDA State Symbol} {w : List Symbol}
    {i : ℕ} {q s : State} (hi : i < w.length + 2) (h : a.Crosses (tape w) i q s) :
    ∃ n, (a.step w)^[n] ⟨q, ⟨i, by lia⟩⟩ = ⟨s, ⟨i + 1, by lia⟩⟩ := by
  induction h with
  | right hr =>
    exact ⟨1, by simp [step, hi, hr]⟩
  | @left j q p _ _ hl _ _ ih1 ih2 =>
    obtain ⟨n₁, hn₁⟩ := ih1 (by lia)
    obtain ⟨n₂, hn₂⟩ := ih2 hi
    refine ⟨n₂ + (n₁ + 1), ?_⟩
    rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one]
    have hstep : a.step w ⟨q, ⟨j + 1, by lia⟩⟩ = ⟨p, ⟨j, by lia⟩⟩ := by
      simp [step, hi, hl]
    rw [hstep, hn₁, hn₂]

/-- If the head reaches cell `i` in state `s`, then the run gets there after finitely many
steps. -/
theorem exists_run_of_reaches {a : TwoWayDA State Symbol} {w : List Symbol}
    {i : ℕ} {s : State} (hi : i ≤ w.length + 2) (h : a.Reaches (tape w) i s) :
    ∃ n, a.run w n = ⟨s, ⟨i, by lia⟩⟩ := by
  induction h with
  | zero => exact ⟨0, rfl⟩
  | succ _ hc ih =>
    obtain ⟨n₁, hn₁⟩ := ih (by lia)
    obtain ⟨n₂, hn₂⟩ := exists_iterate_of_crosses (by lia) hc
    exact ⟨n₂ + n₁, by rw [run, Function.iterate_add_apply, ← run, hn₁, hn₂]⟩

/-- If `n` steps started at cell `i` end to the right of cell `i`, then the head crosses cell `i`
within those `n` steps. -/
theorem crosses_of_iterate_ge {a : TwoWayDA State Symbol} {w : List Symbol} {n : ℕ} :
    ∀ {i : ℕ} {q : State} (hi : i < w.length + 2),
      i + 1 ≤ ((a.step w)^[n] ⟨q, ⟨i, by lia⟩⟩).pos.val →
      ∃ m ≤ n, ∃ s', (a.step w)^[m] ⟨q, ⟨i, by lia⟩⟩ = ⟨s', ⟨i + 1, by lia⟩⟩ ∧
        a.Crosses (tape w) i q s' := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro i q hi hpos
    cases n with
    | zero =>
      simp only [Function.iterate_zero_apply] at hpos
      lia
    | succ n' =>
      rw [Function.iterate_succ_apply] at hpos
      rcases htr : a.tr q (tape w i) with ⟨p, d⟩
      cases d with
      | right =>
        exact ⟨1, by lia, p, by simp [step, hi, htr], .right htr⟩
      | left =>
        have hi0 : i ≠ 0 := by
          intro h0
          have := a.tr_leftEnd q
          rw [h0, tape_zero] at htr
          simp [htr] at this
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
        have hstep : a.step w ⟨q, ⟨j + 1, by lia⟩⟩ = ⟨p, ⟨j, by lia⟩⟩ := by
          simp [step, hi, htr]
        rw [hstep] at hpos
        obtain ⟨m₁, hm₁_le, q', hm₁, hc₁⟩ :=
          ih n' (by lia) (i := j) (by lia) (Nat.le_of_succ_le hpos)
        have hpos' : j + 2 ≤ ((a.step w)^[n' - m₁] ⟨q', ⟨j + 1, by lia⟩⟩).pos.val := by
          rw [← hm₁, ← Function.iterate_add_apply, Nat.sub_add_cancel hm₁_le]
          exact hpos
        obtain ⟨m₂, hm₂_le, s', hm₂, hc₂⟩ := ih (n' - m₁) (by lia) hi hpos'
        refine ⟨m₂ + (m₁ + 1), by lia, s', ?_, .left htr hc₁ hc₂⟩
        rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one,
          hstep, hm₁, hm₂]

/-- If the run is at cell `j` or further after `n` steps, then it reached cell `j` within those
`n` steps. -/
theorem reaches_of_run_ge {a : TwoWayDA State Symbol} {w : List Symbol} {n j : ℕ}
    (hj : j ≤ w.length + 2) (hpos : j ≤ (a.run w n).pos.val) :
    ∃ m ≤ n, ∃ s', a.run w m = ⟨s', ⟨j, by lia⟩⟩ ∧ a.Reaches (tape w) j s' := by
  induction j with
  | zero => exact ⟨0, by lia, a.start, rfl, .zero⟩
  | succ j ih =>
    obtain ⟨m₁, hm₁_le, q, hm₁, hr⟩ := ih (by lia) (by lia)
    have hpos' : j + 1 ≤ ((a.step w)^[n - m₁] ⟨q, ⟨j, by lia⟩⟩).pos.val := by
      rw [← hm₁, run, ← Function.iterate_add_apply, Nat.sub_add_cancel hm₁_le]
      exact hpos
    obtain ⟨m₂, hm₂_le, s', hm₂, hc⟩ := crosses_of_iterate_ge (by lia) hpos'
    exact ⟨m₂ + m₁, by lia, s',
      by rw [run, Function.iterate_add_apply, ← run, hm₁, hm₂], .succ hr hc⟩

/-- The run of `a` halts in state `s` iff the head reaches the cell after `⊣` in state `s`. -/
theorem exists_run_iff_reaches (a : TwoWayDA State Symbol) (w : List Symbol) (s : State) :
    (∃ n, a.run w n = ⟨s, Fin.last _⟩) ↔ a.Reaches (tape w) (w.length + 2) s := by
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨m, hmn, s', hm, hr⟩ :=
      reaches_of_run_ge (a := a) (w := w) (n := n) le_rfl (by simp [hn])
    have hhalt : (a.run w m).IsHalted := by rw [TwoWayDACfg.IsHalted, hm]; rfl
    have heq := a.run_eq_of_isHalted_of_le hhalt hmn
    rw [hn, hm] at heq
    cases heq
    exact hr
  · exact exists_run_of_reaches le_rfl

/-! ### The construction -/

/-- `a.CellExits τ x q s`: started in state `q` on a cell containing `x`, the head leaves the cell
to the right in state `s`, where `τ` describes the behaviour of the part of the tape to its left. -/
inductive CellExits (a : TwoWayDA State Symbol) (τ : State → Option State)
    (x : TapeSymbol Symbol) : State → State → Prop
  /-- The head moves right immediately. -/
  | right {q s} : a.tr q x = (s, .right) → CellExits a τ x q s
  /-- The head moves left and comes back in the state given by `τ`. -/
  | left {q p q' s} : a.tr q x = (p, .left) → τ p = some q' → CellExits a τ x q' s →
      CellExits a τ x q s

/-- The state in which the head leaves a cell to the right is unique. -/
theorem CellExits.unique {a : TwoWayDA State Symbol} {τ : State → Option State}
    {x : TapeSymbol Symbol} {q s s' : State} (h : a.CellExits τ x q s)
    (h' : a.CellExits τ x q s') : s = s' := by
  induction h <;> cases h' <;> grind

open Classical in
/-- The state `s` such that `a.CellExits τ x q s`, or `none` if there is no such state. -/
noncomputable def cross (a : TwoWayDA State Symbol) (τ : State → Option State)
    (x : TapeSymbol Symbol) (q : State) : Option State :=
  if h : ∃ s, a.CellExits τ x q s then some h.choose else none

/-- `cross` computes `CellExits`. -/
theorem cross_eq_some_iff (a : TwoWayDA State Symbol) {τ : State → Option State}
    {x : TapeSymbol Symbol} {q s : State} :
    a.cross τ x q = some s ↔ a.CellExits τ x q s := by
  constructor
  · intro h
    simp only [cross] at h
    split_ifs at h with hex
    obtain rfl := Option.some.inj h
    exact hex.choose_spec
  · intro h
    have hex : ∃ s, a.CellExits τ x q s := ⟨s, h⟩
    simp only [cross, hex, ↓reduceDIte, Option.some.injEq]
    exact hex.choose_spec.unique h

/-- If `τ` describes the crossings of cell `i`, then `a.CellExits τ` describes those of cell
`i + 1`. -/
theorem crosses_succ_iff (a : TwoWayDA State Symbol) {t : ℕ → TapeSymbol Symbol} {i : ℕ}
    {τ : State → Option State} {q s : State}
    (hτ : ∀ p q', τ p = some q' ↔ a.Crosses t i p q') :
    a.Crosses t (i + 1) q s ↔ a.CellExits τ (t (i + 1)) q s := by
  constructor
  · intro h
    generalize hk : i + 1 = k at h
    induction h with
    | right hr => subst hk; exact .right hr
    | left hl hc _ _ ih2 =>
      cases hk
      exact .left hl ((hτ _ _).mpr hc) (ih2 rfl)
  · intro h
    induction h with
    | right hr => exact .right hr
    | left hl hτp _ ih => exact .left hl ((hτ _ _).mp hτp) ih

/-- If `τ` describes the crossings of cell `i`, then `a.cross τ` computes those of cell `i + 1`. -/
theorem cross_eq_some_iff_crosses (a : TwoWayDA State Symbol) {t : ℕ → TapeSymbol Symbol}
    {i : ℕ} {τ : State → Option State} {q s : State}
    (hτ : ∀ p q', τ p = some q' ↔ a.Crosses t i p q') :
    a.cross τ (t (i + 1)) q = some s ↔ a.Crosses t (i + 1) q s := by
  rw [a.cross_eq_some_iff, a.crosses_succ_iff hτ]

/-- The state of Shepherdson's one-way automaton after reading a prefix `w`, recording how runs
leave `⊢w` to the right. -/
structure ResponseTable (State : Type*) where
  /-- The state in which the head first leaves `⊢w` to the right, or `none` if it never leaves. -/
  firstExit : Option State
  /-- For a state `q` re-entering `⊢w` at its last cell, the state in which the head next leaves
  `⊢w` to the right, or `none` if it never leaves. -/
  reentry : State → Option State

private def ResponseTable.equiv (State : Type*) :
    ResponseTable State ≃ Option State × (State → Option State) where
  toFun t := (t.firstExit, t.reentry)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Finite State] : Finite (ResponseTable State) :=
  Finite.of_equiv _ (ResponseTable.equiv State).symm

/-- Shepherdson's one-way deterministic automaton for a two-way deterministic automaton. -/
noncomputable def toDAFinAcc (a : TwoWayDA State Symbol) :
    DA.FinAcc (ResponseTable State) Symbol where
  tr t x := ⟨t.firstExit.bind (a.cross t.reentry (.sym x)), a.cross t.reentry (.sym x)⟩
  start := ⟨some (a.tr a.start .leftEnd).1, fun q => some (a.tr q .leftEnd).1⟩
  accept := {t | ∃ s ∈ a.accept, t.firstExit.bind (a.cross t.reentry .rightEnd) = some s}

/-! ### Correctness -/

/-- The `reentry` component of the state reached after reading `w` describes the crossings of the
last cell of `⊢w`. -/
theorem mtr_toDAFinAcc_reentry (a : TwoWayDA State Symbol) (w : List Symbol) (q s : State) :
    (a.toDAFinAcc.mtr a.toDAFinAcc.start w).reentry q = some s ↔
      a.Crosses (tape w) w.length q s := by
  induction w using List.reverseRecOn generalizing q s with
  | nil => simp [toDAFinAcc, crosses_tape_zero_iff]
  | append_singleton w x ih =>
    have hτ : ∀ q s, (a.toDAFinAcc.mtr a.toDAFinAcc.start w).reentry q = some s ↔
        a.Crosses (tape (w ++ [x])) w.length q s := fun q s =>
      (ih q s).trans (Crosses.congr_iff fun _ hj => tape_append_singleton_of_le hj)
    have hx : tape (w ++ [x]) (w.length + 1) = .sym x := by simp [tape]
    rw [FLTS.mtr_concat_eq, List.length_append, List.length_singleton,
      ← a.cross_eq_some_iff_crosses hτ, hx]
    rfl

/-- The `firstExit` component of the state reached after reading `w` is the state in which the head
first leaves `⊢w` to the right. -/
theorem mtr_toDAFinAcc_firstExit (a : TwoWayDA State Symbol) (w : List Symbol) (s : State) :
    (a.toDAFinAcc.mtr a.toDAFinAcc.start w).firstExit = some s ↔
      a.Reaches (tape w) (w.length + 1) s := by
  induction w using List.reverseRecOn generalizing s with
  | nil => simp [toDAFinAcc, reaches_succ_iff, reaches_zero_iff, crosses_tape_zero_iff]
  | append_singleton w x ih =>
    have hu : ∀ q, (a.toDAFinAcc.mtr a.toDAFinAcc.start w).firstExit = some q ↔
        a.Reaches (tape (w ++ [x])) (w.length + 1) q := fun q =>
      (ih q).trans (Reaches.congr_iff fun _ hj =>
        tape_append_singleton_of_le (Nat.le_of_lt_succ hj))
    have hτ := a.mtr_toDAFinAcc_reentry (w ++ [x])
    rw [FLTS.mtr_concat_eq, List.length_append, List.length_singleton] at hτ
    rw [FLTS.mtr_concat_eq, List.length_append, List.length_singleton, reaches_succ_iff]
    simp only [← hu, ← hτ]
    exact Option.bind_eq_some_iff

/-- Shepherdson's construction preserves the language. -/
theorem language_toDAFinAcc (a : TwoWayDA State Symbol) :
    language a.toDAFinAcc = language a := by
  ext w
  have hu := a.mtr_toDAFinAcc_firstExit w
  have hτ := a.mtr_toDAFinAcc_reentry w
  rcases hmtr : a.toDAFinAcc.mtr a.toDAFinAcc.start w with ⟨u, τ⟩
  rw [hmtr] at hu hτ
  dsimp only at hu hτ
  simp only [Acceptor.mem_language, Accepts]
  rw [hmtr]
  simp only [toDAFinAcc, mem_ofPred_eq, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨s, hs, q, hq, hc⟩
    rw [← tape_last w, a.cross_eq_some_iff_crosses hτ] at hc
    obtain ⟨n, hn⟩ := (a.exists_run_iff_reaches w s).mpr (.succ ((hu q).mp hq) hc)
    exact ⟨n, by rw [TwoWayDACfg.IsAccepting, TwoWayDACfg.IsHalted, hn]; exact ⟨rfl, hs⟩⟩
  · rintro ⟨n, hhalt, hacc⟩
    have hn : a.run w n = ⟨(a.run w n).state, Fin.last _⟩ := TwoWayDACfg.ext rfl hhalt
    cases (a.exists_run_iff_reaches w _).mp ⟨n, hn⟩ with
    | succ hr hc =>
      refine ⟨(a.run w n).state, hacc, _, (hu _).mpr hr, ?_⟩
      rw [← tape_last w, a.cross_eq_some_iff_crosses hτ]
      exact hc

/-- Shepherdson's construction has `(n + 1) ^ (n + 1)` states. -/
theorem card_toDAFinAcc_state [Finite State] :
    Nat.card (ResponseTable State) = (Nat.card State + 1) ^ (Nat.card State + 1) := by
  rw [Nat.card_congr (ResponseTable.equiv State)]
  simp [Nat.card_prod, Nat.card_fun, Finite.card_option, pow_succ, mul_comm]

end Cslib.Automata.TwoWayDA
