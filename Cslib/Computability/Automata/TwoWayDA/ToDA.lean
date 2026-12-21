/-
Copyright (c) 2026 Ehab Saade, Mohamd Assi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ehab Saade, Mohamd Assi
-/

module

public import Cslib.Computability.Automata.DA.Basic
public import Cslib.Computability.Automata.TwoWayDA.Basic
public import Mathlib.SetTheory.Cardinal.NatCard

/-! # Shepherdson's Construction: Two-Way to One-Way Deterministic Automata

After reading a prefix `w`, the one-way automaton remembers a pair `(u, τ)`:
- `u : Option State` is the state in which the head first leaves `⊢w` to the right;
- `τ : State → Option State` maps a state `q`, in which the head re-enters `⊢w` at its last cell,
  to the state in which the head next leaves `⊢w` to the right.

In both cases `none` means that the head never leaves. If the two-way automaton has `n` states,
this gives `(n + 1) ^ (n + 1)` states.

## References

* [Dexter C. Kozen, *Automata and Computability*, Lectures 17–18][Kozen1997]
* [John C. Shepherdson, *The Reduction of Two-Way Automata to One-Way Automata*,
  1959][Shepherdson1959]
-/

@[expose] public section

namespace Cslib.Automata.TwoWayDA

open Acceptor

variable {State Symbol : Type*}

/-! ### Semantics without step counting -/

/-- `Crosses a t i q s`: started in state `q` at cell `i` of the tape `t`, the head first reaches
cell `i + 1` in state `s`. -/
inductive Crosses (a : TwoWayDA State Symbol) (t : ℕ → TapeSymbol Symbol) :
    ℕ → State → State → Prop
  /-- The head moves right immediately. -/
  | right {i q s} : a.tr q (t i) = (s, .right) → Crosses a t i q s
  /-- The head moves left, comes back to cell `i + 1` in state `q'`, and later crosses it. -/
  | left {i q p q' s} : a.tr q (t (i + 1)) = (p, .left) → Crosses a t i p q' →
      Crosses a t (i + 1) q' s → Crosses a t (i + 1) q s

/-- `Reaches a t i s`: started in the initial configuration on the tape `t`, the head first reaches
cell `i` in state `s`. -/
inductive Reaches (a : TwoWayDA State Symbol) (t : ℕ → TapeSymbol Symbol) : ℕ → State → Prop
  /-- The head starts at cell `0` in the initial state. -/
  | zero : Reaches a t 0 a.start
  /-- The head reaches cell `i + 1` by crossing cell `i`. -/
  | succ {i q s} : Reaches a t i q → Crosses a t i q s → Reaches a t (i + 1) s

/-- `Crosses a t i` only depends on the cells up to `i`. -/
theorem Crosses.congr {a : TwoWayDA State Symbol} {t t' : ℕ → TapeSymbol Symbol} {i : ℕ}
    {q s : State} (h : Crosses a t i q s) (ht : ∀ j ≤ i, t j = t' j) : Crosses a t' i q s := by
  induction h with
  | right h => exact .right (by rw [← ht _ le_rfl]; exact h)
  | left h _ _ ih1 ih2 =>
    exact .left (by rw [← ht _ le_rfl]; exact h) (ih1 fun j hj => ht j (by lia)) (ih2 ht)

/-- The state in which the head crosses a cell is unique. -/
theorem Crosses.unique {a : TwoWayDA State Symbol} {t : ℕ → TapeSymbol Symbol} {i : ℕ}
    {q s s' : State} (h : Crosses a t i q s) (h' : Crosses a t i q s') : s = s' := by
  sorry

/-- The run of `a` halts in state `s` iff the head reaches the cell after `⊣` in state `s`. -/
theorem exists_run_iff_reaches (a : TwoWayDA State Symbol) (w : List Symbol) (s : State) :
    (∃ n, a.run w n = ⟨s, Fin.last _⟩) ↔ Reaches a (tape w) (w.length + 2) s := by
  sorry

/-! ### The construction -/

/-- `CellExits a τ x q s`: started in state `q` on a cell containing `x`, the head leaves the cell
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
    {x : TapeSymbol Symbol} {q s s' : State} (h : CellExits a τ x q s)
    (h' : CellExits a τ x q s') : s = s' := by
  sorry

open Classical in
/-- The state `s` such that `CellExits a τ x q s`, or `none` if there is no such state. -/
noncomputable def cross (a : TwoWayDA State Symbol) (τ : State → Option State)
    (x : TapeSymbol Symbol) (q : State) : Option State :=
  if h : ∃ s, CellExits a τ x q s then some h.choose else none

/-- `cross` computes `CellExits`. -/
theorem cross_eq_some_iff (a : TwoWayDA State Symbol) {τ : State → Option State}
    {x : TapeSymbol Symbol} {q s : State} :
    a.cross τ x q = some s ↔ CellExits a τ x q s := by
  sorry

/-- If `τ` describes the crossings of cell `i`, then `CellExits a τ` describes those of cell
`i + 1`. -/
theorem crosses_succ_iff (a : TwoWayDA State Symbol) {t : ℕ → TapeSymbol Symbol} {i : ℕ}
    {τ : State → Option State} {q s : State}
    (hτ : ∀ p r, τ p = some r ↔ Crosses a t i p r) :
    Crosses a t (i + 1) q s ↔ CellExits a τ (t (i + 1)) q s := by
  sorry

/-- Shepherdson's one-way deterministic automaton for a two-way deterministic automaton. -/
noncomputable def toDAFinAcc (a : TwoWayDA State Symbol) :
    DA.FinAcc (Option State × (State → Option State)) Symbol where
  tr := fun (u, τ) x => (u.bind (a.cross τ (.sym x)), a.cross τ (.sym x))
  start := (some (a.tr a.start .leftEnd).1, fun q => some (a.tr q .leftEnd).1)
  accept := {(u, τ) | ∃ s ∈ a.accept, u.bind (a.cross τ .rightEnd) = some s}

/-! ### Correctness -/

/-- The meaning of the two components of the state reached after reading `w`. -/
theorem mtr_toDAFinAcc (a : TwoWayDA State Symbol) (w : List Symbol) :
    (∀ s, (a.toDAFinAcc.mtr a.toDAFinAcc.start w).1 = some s ↔
      Reaches a (tape w) (w.length + 1) s) ∧
    (∀ q s, (a.toDAFinAcc.mtr a.toDAFinAcc.start w).2 q = some s ↔
      Crosses a (tape w) w.length q s) := by
  sorry

/-- Shepherdson's construction preserves the language. -/
theorem language_toDAFinAcc (a : TwoWayDA State Symbol) :
    language a.toDAFinAcc = language a := by
  sorry

/-- Shepherdson's construction has `(n + 1) ^ (n + 1)` states. -/
theorem card_toDAFinAcc_state [Finite State] :
    Nat.card (Option State × (State → Option State)) =
      (Nat.card State + 1) ^ (Nat.card State + 1) := by
  simp [Nat.card_prod, Nat.card_fun, Finite.card_option, pow_succ, mul_comm]

end Cslib.Automata.TwoWayDA

end
