/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

public import Cslib.Init
public import Mathlib.Order.RelSeries

/-!
# Extensions to Mathlib's `RelSeries` API

Uniqueness lemmas for `RelSeries` along deterministic (`Relator.RightUnique`) relations.
-/

@[expose] public section

open scoped SetRel

namespace RelSeries

variable {α : Type*} {r : SetRel α α}

/-! ### Deterministic relations -/

/-- In a deterministic (`Relator.RightUnique`) relation, two series with the same head agree at
every shared index. -/
theorem apply_eq_of_head_eq (hr : Relator.RightUnique (· ~[r] ·)) {p q : RelSeries r}
    (hhead : p.head = q.head) {i : Fin (p.length + 1)} {j : Fin (q.length + 1)}
    (hij : (i : ℕ) = j) : p i = q j := by
  rcases i with ⟨n, hi⟩
  rcases j with ⟨m, hj⟩
  subst hij
  induction n with
  | zero => exact hhead
  | succ n ih =>
    exact hr (p.step ⟨n, Nat.lt_of_succ_lt_succ hi⟩)
      (ih (Nat.lt_of_succ_lt hi) (Nat.lt_of_succ_lt hj) ▸ q.step ⟨n, Nat.lt_of_succ_lt_succ hj⟩)

/-- In a deterministic (`Relator.RightUnique`) relation, two series with the same head and length
are equal. -/
theorem eq_of_head_eq_of_length_eq (hr : Relator.RightUnique (· ~[r] ·)) {p q : RelSeries r}
    (hhead : p.head = q.head) (hlen : p.length = q.length) : p = q :=
  RelSeries.ext hlen (funext fun _ => apply_eq_of_head_eq hr hhead rfl)

/-- In a deterministic (`Relator.RightUnique`) relation, a series starting at the same element as a
longer series equals its prefix of the same length. -/
theorem eq_take_of_head_eq (hr : Relator.RightUnique (· ~[r] ·)) {p q : RelSeries r}
    (hhead : p.head = q.head) (hlen : p.length ≤ q.length) :
    p = q.take ⟨p.length, Nat.lt_succ_of_le hlen⟩ :=
  eq_of_head_eq_of_length_eq hr (hhead.trans (head_take q _).symm) rfl

/-- In a deterministic (`Relator.RightUnique`) relation, two series with the same head whose last
elements have no outgoing edges (`∉ r.dom`) are equal. -/
theorem eq_of_head_eq_of_last_notMem_dom (hr : Relator.RightUnique (· ~[r] ·))
    {p q : RelSeries r} (hhead : p.head = q.head)
    (hp : p.last ∉ r.dom) (hq : q.last ∉ r.dom) : p = q :=
  let hle {a b : RelSeries r} (hab : a.head = b.head) (ha : a.last ∉ r.dom) :
      b.length ≤ a.length :=
    Nat.le_of_not_lt fun hlt =>
      ha ⟨_, apply_eq_of_head_eq hr hab (i := Fin.last a.length)
        (j := Fin.castSucc ⟨a.length, hlt⟩) rfl ▸ b.step ⟨a.length, hlt⟩⟩
  eq_of_head_eq_of_length_eq hr hhead (Nat.le_antisymm (hle hhead.symm hq) (hle hhead hp))

end RelSeries
