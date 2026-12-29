/-
Copyright (c) 2026 Aviv Bar Natan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan
-/

module

public import Cslib.Init
public import Mathlib.Order.RelSeries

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

/-- Every member of `p.map f` is the image under `f` of a member of `p`. -/
lemma exists_of_mem_map {p : RelSeries r} {f : r.Hom r'} {b : β} (hb : b ∈ p.map f) :
    ∃ a ∈ p, f a = b :=
  let ⟨i, hi⟩ := hb
  ⟨p i, ⟨i, rfl⟩, hi⟩

/-- Every member of `p.smash q h` is a member of `p` or of `q`. -/
lemma mem_or_mem_of_mem_smash {p q : RelSeries r} {h : p.last = q.head} {a : α}
    (ha : a ∈ p.smash q h) : a ∈ p ∨ a ∈ q := by
  obtain ⟨j, rfl⟩ := ha
  refine Fin.addCases (m := p.length) (n := q.length + 1) (fun j => .inl ⟨j.castSucc, ?_⟩)
    (fun j => .inr ⟨j, ?_⟩) j <;> simp [smash]

/-- Construct a path from segments where every element satisfies a property `Q`, by induction on
the number of segments. The boundary invariant `Boundary i b t` holds after `i` segments, when the
path ends at `b` and has total length `t`. Each new segment must preserve `Q` throughout and
establish the next boundary invariant with its length added to `t`. -/
lemma exists_of_segments {n : ℕ} {start : α}
    {Boundary : Fin (n + 1) → α → ℕ → Prop} {Q : α → Prop}
    (hstart : Boundary 0 start 0) (hQ : Q start)
    (step : ∀ i : Fin n, ∀ b t, Boundary i.castSucc b t → ∃ q : RelSeries r, q.head = b ∧
      Boundary i.succ q.last (t + q.length) ∧ ∀ x ∈ q, Q x) :
    ∃ p : RelSeries r, p.head = start ∧ Boundary (Fin.last n) p.last p.length ∧
      ∀ x ∈ p, Q x := by
  suffices ∀ i, ∃ p : RelSeries r, p.head = start ∧ Boundary i p.last p.length ∧
      ∀ x ∈ p, Q x from
    this (Fin.last n)
  intro i
  induction i using Fin.induction with
  | zero =>
    exact ⟨.singleton _ start, rfl, hstart, fun _ ⟨_, h⟩ => h ▸ hQ⟩
  | succ i ih =>
    obtain ⟨p, hh, hp, hm⟩ := ih
    obtain ⟨q, hq, hpq, hmq⟩ := step i _ _ hp
    exact ⟨p.smash q hq.symm, by simpa using hh, by simpa using hpq,
      fun x hx => (mem_or_mem_of_mem_smash hx).elim (hm x) (hmq x)⟩

/-- In a series of `SetRel.id ∪ r` a step may stay at the same element. Removing those steps gives
a series of `r` with the same head and last element, which is no longer and has no new members. -/
lemma exists_of_id_union (p : RelSeries (SetRel.id ∪ r)) :
    ∃ q : RelSeries r, q.head = p.head ∧ q.last = p.last ∧ q.length ≤ p.length ∧
      ∀ a ∈ q, a ∈ p := by
  induction p using inductionOn' with
  | singleton x => exact ⟨.singleton r x, rfl, rfl, le_rfl, fun _ h => h⟩
  | snoc p x hx ih =>
    obtain ⟨q, hh, hl, hlen, hq⟩ := ih
    rcases (id hx : p.last = x ∨ (p.last, x) ∈ r) with rfl | hx
    · exact ⟨q, by simp [hh], by simp [hl], by simp; lia, fun a ha => mem_snoc.mpr (.inl (hq a ha))⟩
    · exact ⟨q.snoc x (hl ▸ hx), by simp [hh], by simp, by simp; lia, fun a ha =>
        (mem_snoc.mp ha).imp (hq a) id |> mem_snoc.mpr⟩

/-- A relation series stays within a set `s` if all its members lie in `s`. -/
def StaysWithin (p : RelSeries r) (s : Set α) : Prop :=
  ∀ a ∈ p, a ∈ s

end RelSeries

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

/-- Let `f` be a map such that for every step of `r` from `x` to `y`, either `f x` steps to `f y`
in `r'` or `f x = f y`. Then `f` preserves reachability, with the same step bound. -/
lemma mapRefl (f : r.Hom (SetRel.id ∪ r')) (h : r.Reaches a b n) : r'.Reaches (f a) (f b) n :=
  let ⟨p, hh, hl, hn⟩ := h
  let ⟨q, hqh, hql, hqn, _⟩ := (p.map f).exists_of_id_union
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
