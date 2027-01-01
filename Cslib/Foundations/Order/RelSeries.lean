/-
Copyright (c) 2026 Aviv Bar Natan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan
-/

module

public import Cslib.Init
public import Mathlib.Order.RelSeries

import Mathlib.Order.Iterate
import Mathlib.Order.SuccPred.Nat

/-!
# Reachability in a bounded number of steps

Given a relation `r` on `α`, this file defines what it means for `a` to reach `b` in at most `n`
steps of `r`, and what it means to do so without leaving a set `s`. Both notions are stated with
relation series (`RelSeries`).

## Main definitions

* `SetRel.Reaches r a b n`: there is a relation series of `r` from `a` to `b` of length at most
  `n`.
* `SetRel.ReachesWithin r a b n s`: the same, with every member of the series in `s`.
* `RelSeries.StaysWithin p s`: every member of the series `p` lies in `s`.

## Main statements

* `RelSeries.apply_le_iterate`, `SetRel.Reaches.apply_le_iterate`: a monotone bound on each
  step gives a bound on the final value by iteration.
* `Relation.reflTransGen_iff_exists_relSeries` characterizes the reflexive transitive closure
  by the existence of a relation series.
* `SetRel.reachesWithin_iff`: `ReachesWithin` in terms of a relation series that stays within `s`.
* `SetRel.ReachesWithin.trans`: reachability within `s` is transitive, and the step bounds add up.
* `SetRel.ReachesWithin.mapRefl`: a map `f` preserves reachability if for every step of `r` from
  `x` to `y`, either `f x` steps to `f y` in `r'` or `f x = f y`.

## Implementation notes

`ReachesWithin r a b n s` is defined as `a ∈ s ∧ (r ∩ s ×ˢ s).Reaches a b n`. Restricting `r` to
`s` says nothing about a series with no steps, so `a ∈ s` is required separately.
-/

@[expose] public section

variable {α β : Type*} {r : SetRel α α} {r' : SetRel β β}

namespace RelSeries

open scoped SetRel

/-- The endpoints of a relation series are related by the reflexive transitive closure. -/
lemma reflTransGen (p : RelSeries r) : Relation.ReflTransGen (· ~[r] ·) p.head p.last := by
  induction p using inductionOn' with
  | singleton x => rfl
  | snoc p x hx ih => simpa using ih.tail hx

/-- In a series of `SetRel.id ∪ r` a step may stay at the same element. Removing those steps gives
a series of `r` with the same head and last element that is no longer. -/
lemma exists_of_id_union (p : RelSeries (SetRel.id ∪ r)) :
    ∃ q : RelSeries r, q.head = p.head ∧ q.last = p.last ∧ q.length ≤ p.length := by
  induction p using inductionOn' with
  | singleton x => exact ⟨.singleton r x, rfl, rfl, le_rfl⟩
  | snoc p x hx ih =>
    obtain ⟨q, hh, hl, hlen⟩ := ih
    rcases (id hx : p.last = x ∨ (p.last, x) ∈ r) with rfl | hx
    · exact ⟨q, by simp [hh], by simp [hl], by simp; lia⟩
    · exact ⟨q.snoc x (hl ▸ hx), by simp [hh], by simp, by simp; lia⟩

/-- A relation series stays within a set `s` if all its members lie in `s`. -/
def StaysWithin (p : RelSeries r) (s : Set α) : Prop :=
  ∀ a ∈ p, a ∈ s

/-- If each step bounds the next value of `f` by applying a monotone function `g` to the
current value, iterating `g` along the series bounds the final value. -/
lemma apply_le_iterate [Preorder β] (p : RelSeries r) (f : α → β) {g : β → β}
    (hg : Monotone g) (hf : ∀ x y, x ~[r] y → f y ≤ g (f x)) :
    f p.last ≤ g^[p.length] (f p.head) := by
  induction p using RelSeries.inductionOn' with
  | singleton x => simp
  | snoc p x hx ih =>
    simpa [Function.iterate_succ_apply'] using (hf _ _ hx).trans (hg ih)

end RelSeries

/-- Reachability gives a relation series between the two endpoints. -/
theorem Relation.ReflTransGen.exists_relSeries {R : α → α → Prop} {a b : α}
    (h : Relation.ReflTransGen R a b) :
    ∃ p : RelSeries {(x, y) | R x y}, p.head = a ∧ p.last = b := by
  induction h with
  | refl => exact ⟨.singleton _ _, rfl, rfl⟩
  | tail _ hstep ih =>
    obtain ⟨p, hh, rfl⟩ := ih
    exact ⟨p.snoc _ hstep, by simpa using hh, by simp⟩

/-- Two elements are related by the reflexive transitive closure of `R` exactly when a
relation series of `R` connects them. -/
theorem Relation.reflTransGen_iff_exists_relSeries {R : α → α → Prop} {a b : α} :
    Relation.ReflTransGen R a b ↔
      ∃ p : RelSeries {(x, y) | R x y}, p.head = a ∧ p.last = b := by
  refine ⟨Relation.ReflTransGen.exists_relSeries, ?_⟩
  rintro ⟨p, rfl, rfl⟩
  exact p.reflTransGen

namespace SetRel

variable {s t : Set α} {u : Set β} {a b c : α} {m n : ℕ}

/-- `r.Reaches a b n` means that there is a relation series of `r` from `a` to `b` of length at
most `n`. -/
def Reaches (r : SetRel α α) (a b : α) (n : ℕ) : Prop :=
  ∃ p : RelSeries r, p.head = a ∧ p.last = b ∧ p.length ≤ n

namespace Reaches

/-- Every element reaches itself in zero steps. -/
lemma refl (a : α) : r.Reaches a a 0 :=
  ⟨.singleton r a, rfl, rfl, le_rfl⟩

/-- A series of length zero has equal endpoints. -/
lemma zero (h : r.Reaches a b 0) : a = b := by
  obtain ⟨p, rfl, rfl, hp⟩ := h
  exact RelSeries.subsingleton_of_length_eq_zero (Nat.eq_zero_of_le_zero hp) p.head_mem p.last_mem

@[simp]
lemma zero_iff : r.Reaches a b 0 ↔ a = b :=
  ⟨zero, fun h => h ▸ refl a⟩

/-- If `a` is related to `b`, then `a` reaches `b` in one step. -/
lemma single (h : a ~[r] b) : r.Reaches a b 1 :=
  ⟨(RelSeries.singleton r a).snoc b (show ((RelSeries.singleton r a).last, b) ∈ r from h),
    by simp, by simp, by simp⟩

/-- Reachability is transitive, and the step bounds add up. -/
lemma trans (h : r.Reaches a b m) (h' : r.Reaches b c n) : r.Reaches a c (m + n) :=
  let ⟨p, hh, hl, hm⟩ := h
  let ⟨q, hh', hl', hn⟩ := h'
  ⟨p.smash q (hl.trans hh'.symm), by simp [hh], by simp [hl'], by simp; lia⟩

/-- The step bound can be increased. -/
lemma mono (h : r.Reaches a b m) (hn : m ≤ n) : r.Reaches a b n :=
  let ⟨p, hh, hl, hm⟩ := h
  ⟨p, hh, hl, hm.trans hn⟩

/-- Iterate a monotone one-step bound up to the step limit. The assumption `ha` ensures that
extra iterations beyond the length of the witnessing series can only increase the bound. -/
lemma apply_le_iterate [Preorder β] (h : r.Reaches a b n) (f : α → β) {g : β → β}
    (hg : Monotone g) (ha : f a ≤ g (f a)) (hf : ∀ x y, x ~[r] y → f y ≤ g (f x)) :
    f b ≤ g^[n] (f a) := by
  obtain ⟨p, rfl, rfl, hp⟩ := h
  exact (p.apply_le_iterate f hg hf).trans (hg.monotone_iterate_of_le_map ha hp)

/-- If `f` increases by at most one per step, its total increase is bounded by the step bound. -/
lemma apply_le_apply_add (h : r.Reaches a b n) (f : α → ℕ)
    (hf : ∀ x y, x ~[r] y → f y ≤ f x + 1) : f b ≤ f a + n := by
  rw [← Nat.succ_iterate]
  exact h.apply_le_iterate f (fun _ _ h => Nat.succ_le_succ h) (Nat.le_succ _) hf

/-- Relation homomorphisms preserve reachability with the same step bound. -/
lemma map (f : r.Hom r') (h : r.Reaches a b n) : r'.Reaches (f a) (f b) n :=
  let ⟨p, hh, hl, hn⟩ := h
  ⟨p.map f, by simp [hh], by simp [hl], hn⟩

/-- Let `f` be a map such that for every step of `r` from `x` to `y`, either `f x` steps to `f y`
in `r'` or `f x = f y`. Then `f` preserves reachability, with the same step bound. -/
lemma mapRefl (f : r.Hom (SetRel.id ∪ r')) (h : r.Reaches a b n) : r'.Reaches (f a) (f b) n :=
  let ⟨p, hh, hl, hn⟩ := h
  let ⟨q, hqh, hql, hqn⟩ := (p.map f).exists_of_id_union
  ⟨q, by simp [hqh, hh], by simp [hql, hl], hqn.trans hn⟩

end Reaches

/-- `r.ReachesWithin a b n s` means that `a` reaches `b` in at most `n` steps of `r` without
leaving `s`. See `reachesWithin_iff` for the statement with a relation series. -/
def ReachesWithin (r : SetRel α α) (a b : α) (n : ℕ) (s : Set α) : Prop :=
  a ∈ s ∧ (r ∩ s ×ˢ s).Reaches a b n

/-- `a` reaches `b` within `s` if and only if there is a relation series of `r` from `a` to `b` of
length at most `n` that stays within `s`. -/
theorem reachesWithin_iff : r.ReachesWithin a b n s ↔
    ∃ p : RelSeries r, p.head = a ∧ p.last = b ∧ p.length ≤ n ∧ p.StaysWithin s := by
  refine ⟨fun ⟨ha, q, hh, hl, hn⟩ => ⟨q.map ⟨id, fun h => h.1⟩, hh, hl, hn, ?_⟩,
    fun ⟨p, hh, hl, hn, hp⟩ => ⟨hh ▸ hp _ p.head_mem,
      ⟨p.length, p, fun i => ⟨p.step i, hp _ ⟨_, rfl⟩, hp _ ⟨_, rfl⟩⟩⟩, hh, hl, hn⟩⟩
  rintro _ ⟨i, rfl⟩
  exact Fin.cases (show q.head ∈ s from hh ▸ ha) (fun i => (q.step i).2.2) i

namespace ReachesWithin

/-- If `a` reaches `b` within `s`, then `a` lies in `s`. -/
lemma head_mem (h : r.ReachesWithin a b n s) : a ∈ s :=
  h.1

/-- If `a` reaches `b` within `s`, then `b` lies in `s`. -/
lemma last_mem (h : r.ReachesWithin a b n s) : b ∈ s :=
  let ⟨p, _, hl, _, hp⟩ := reachesWithin_iff.mp h
  hl ▸ hp _ p.last_mem

/-- An element of `s` reaches itself within `s` in zero steps. -/
lemma refl (ha : a ∈ s) : r.ReachesWithin a a 0 s :=
  ⟨ha, .refl a⟩

/-- If `a` is related to `b` and both lie in `s`, then `a` reaches `b` within `s` in one step. -/
lemma single (h : a ~[r] b) (ha : a ∈ s) (hb : b ∈ s) : r.ReachesWithin a b 1 s :=
  ⟨ha, .single ⟨h, ha, hb⟩⟩

/-- Reachability within `s` is transitive, and the step bounds add up. -/
lemma trans (h : r.ReachesWithin a b m s) (h' : r.ReachesWithin b c n s) :
    r.ReachesWithin a c (m + n) s :=
  ⟨h.1, h.2.trans h'.2⟩

/-- If `a` lies in `s` and is related to `b`, and `b` reaches `c` within `s`, then `a` reaches `c`
within `s` in one more step. -/
lemma head (h : a ~[r] b) (ha : a ∈ s) (h' : r.ReachesWithin b c n s) :
    r.ReachesWithin a c (n + 1) s :=
  Nat.add_comm 1 n ▸ (single h ha h'.head_mem).trans h'

/-- The version of `Reaches.mapRefl` within sets: if `f` also maps `s` into `u`, then it sends
reachability within `s` to reachability within `u`. -/
lemma mapRefl (f : r.Hom (SetRel.id ∪ r')) (h : r.ReachesWithin a b n s)
    (hf : Set.MapsTo f s u) : r'.ReachesWithin (f a) (f b) n u :=
  ⟨hf h.1, Reaches.mapRefl (r := r ∩ s ×ˢ s) (r' := r' ∩ u ×ˢ u)
    ⟨f, fun h' => (f.map_rel h'.1).imp id (⟨·, hf h'.2.1, hf h'.2.2⟩)⟩ h.2⟩

/-- A relation homomorphism that maps `s` into `u` sends reachability within `s` to reachability
within `u`. -/
lemma map (f : r.Hom r') (h : r.ReachesWithin a b n s) (hf : Set.MapsTo f s u) :
    r'.ReachesWithin (f a) (f b) n u :=
  h.mapRefl ⟨f, fun h => .inr (f.map_rel h)⟩ hf

/-- The step bound and the set can both be enlarged. -/
lemma mono (h : r.ReachesWithin a b m s) (hn : m ≤ n) (hs : s ⊆ t) : r.ReachesWithin a b n t :=
  ⟨hs h.1, (h.map ⟨id, id⟩ hs).2.mono hn⟩

end ReachesWithin

end SetRel
