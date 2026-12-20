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

`SetRel.Reaches r a b n` says that `a` reaches `b` in at most `n` steps of `r`: there is a relation
series of `r` from `a` to `b` of length at most `n`. `SetRel.ReachesWithin r a b n s` says that it
does so without leaving `s`: `a` lies in `s` and reaches `b` by steps of `r` between members of
`s`. By `reachesWithin_iff` this is a relation series of `r` that stays within `s`. Both compose by
`refl`, `single`, `trans` and `mono`, and by `mapRefl` along maps into the reflexive closure
`SetRel.id ∪ r'`, whose repeated members `exists_of_id_union` drops.

## Main definitions

* `SetRel.Reaches`: reachability in at most `n` steps.
* `SetRel.ReachesWithin`: reachability in at most `n` steps within a set.
* `RelSeries.StaysWithin`: every member of a relation series lies in a set.
-/

@[expose] public section

variable {α β : Type*} {r : SetRel α α} {r' : SetRel β β}

namespace RelSeries

/-- A member of a mapped series is the image of a member. -/
lemma exists_of_mem_map {p : RelSeries r} {f : r.Hom r'} {b : β} (hb : b ∈ p.map f) :
    ∃ a ∈ p, f a = b :=
  let ⟨i, hi⟩ := hb
  ⟨p i, ⟨i, rfl⟩, hi⟩

/-- A member of two joined series lies on one of them. -/
lemma mem_or_mem_of_mem_smash {p q : RelSeries r} {h : p.last = q.head} {a : α}
    (ha : a ∈ p.smash q h) : a ∈ p ∨ a ∈ q := by
  obtain ⟨j, rfl⟩ := ha
  refine Fin.addCases (m := p.length) (n := q.length + 1) (fun j => .inl ⟨j.castSucc, ?_⟩)
    (fun j => .inr ⟨j, ?_⟩) j <;> simp [smash]

/-- **Dropping stutters.** A series of the reflexive closure of `r` contains a series of `r` with
the same ends that is at most as long: the repeated members are dropped. -/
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

/-- Every member of the series `p` lies in `s`. -/
def StaysWithin (p : RelSeries r) (s : Set α) : Prop :=
  ∀ a ∈ p, a ∈ s

end RelSeries

namespace SetRel

variable {s t : Set α} {u : Set β} {a b c : α} {m n : ℕ}

/-- `a` reaches `b` in at most `n` steps of `r`. -/
def Reaches (r : SetRel α α) (a b : α) (n : ℕ) : Prop :=
  ∃ p : RelSeries r, p.head = a ∧ p.last = b ∧ p.length ≤ n

namespace Reaches

/-- Every point reaches itself in no steps. -/
lemma refl (a : α) : r.Reaches a a 0 :=
  ⟨.singleton r a, rfl, rfl, le_rfl⟩

/-- A step reaches in one step. -/
lemma single (h : a ~[r] b) : r.Reaches a b 1 :=
  ⟨(RelSeries.singleton r a).snoc b (show ((RelSeries.singleton r a).last, b) ∈ r from h),
    by simp, by simp, by simp⟩

/-- Reachability is transitive, the step bounds adding. -/
lemma trans (h : r.Reaches a b m) (h' : r.Reaches b c n) : r.Reaches a c (m + n) :=
  let ⟨p, hh, hl, hm⟩ := h
  let ⟨q, hh', hl', hn⟩ := h'
  ⟨p.smash q (hl.trans hh'.symm), by simp [hh], by simp [hl'], by simp; lia⟩

/-- The step bound can be enlarged. -/
lemma mono (h : r.Reaches a b m) (hn : m ≤ n) : r.Reaches a b n :=
  let ⟨p, hh, hl, hm⟩ := h
  ⟨p, hh, hl, hm.trans hn⟩

/-- **A map that may contract steps.** A map that sends every step of `r` to a step of `r'` or
to a single point maps reachability to reachability, in at most as many steps. -/
lemma mapRefl (f : r.Hom (SetRel.id ∪ r')) (h : r.Reaches a b n) : r'.Reaches (f a) (f b) n :=
  let ⟨p, hh, hl, hn⟩ := h
  let ⟨q, hqh, hql, hqn, _⟩ := (p.map f).exists_of_id_union
  ⟨q, by simp [hqh, hh], by simp [hql, hl], hqn.trans hn⟩

end Reaches

/-- `a` reaches `b` in at most `n` steps of `r` within `s`: `a` lies in `s` and reaches `b` by
steps of `r` between members of `s`. -/
def ReachesWithin (r : SetRel α α) (a b : α) (n : ℕ) (s : Set α) : Prop :=
  a ∈ s ∧ (r ∩ s ×ˢ s).Reaches a b n

/-- Reachability within `s` is a relation series of `r` that stays within `s`. -/
theorem reachesWithin_iff : r.ReachesWithin a b n s ↔
    ∃ p : RelSeries r, p.head = a ∧ p.last = b ∧ p.length ≤ n ∧ p.StaysWithin s := by
  refine ⟨fun ⟨ha, q, hh, hl, hn⟩ => ⟨q.map ⟨id, fun h => h.1⟩, hh, hl, hn, ?_⟩,
    fun ⟨p, hh, hl, hn, hp⟩ => ⟨hh ▸ hp _ p.head_mem,
      ⟨p.length, p, fun i => ⟨p.step i, hp _ ⟨_, rfl⟩, hp _ ⟨_, rfl⟩⟩⟩, hh, hl, hn⟩⟩
  rintro _ ⟨i, rfl⟩
  exact Fin.cases (show q.head ∈ s from hh ▸ ha) (fun i => (q.step i).2.2) i

namespace ReachesWithin

/-- The start lies in the set. -/
lemma head_mem (h : r.ReachesWithin a b n s) : a ∈ s :=
  h.1

/-- The end lies in the set. -/
lemma last_mem (h : r.ReachesWithin a b n s) : b ∈ s :=
  let ⟨p, _, hl, _, hp⟩ := reachesWithin_iff.mp h
  hl ▸ hp _ p.last_mem

/-- A member of `s` reaches itself in no steps. -/
lemma refl (ha : a ∈ s) : r.ReachesWithin a a 0 s :=
  ⟨ha, .refl a⟩

/-- A step between members of `s` reaches within `s` in one step. -/
lemma single (h : a ~[r] b) (ha : a ∈ s) (hb : b ∈ s) : r.ReachesWithin a b 1 s :=
  ⟨ha, .single ⟨h, ha, hb⟩⟩

/-- Reachability within `s` is transitive, the step bounds adding. -/
lemma trans (h : r.ReachesWithin a b m s) (h' : r.ReachesWithin b c n s) :
    r.ReachesWithin a c (m + n) s :=
  ⟨h.1, h.2.trans h'.2⟩

/-- A step from a member of `s`, followed by reachability within `s`. -/
lemma head (h : a ~[r] b) (ha : a ∈ s) (h' : r.ReachesWithin b c n s) :
    r.ReachesWithin a c (n + 1) s :=
  Nat.add_comm 1 n ▸ (single h ha h'.head_mem).trans h'

/-- **A map that may contract steps.** A map that sends every step of `r` to a step of `r'` or
to a single point maps reachability within `s` to reachability within `u`, in at most as many
steps. -/
lemma mapRefl (f : r.Hom (SetRel.id ∪ r')) (h : r.ReachesWithin a b n s)
    (hf : Set.MapsTo f s u) : r'.ReachesWithin (f a) (f b) n u :=
  ⟨hf h.1, Reaches.mapRefl (r := r ∩ s ×ˢ s) (r' := r' ∩ u ×ˢ u)
    ⟨f, fun h' => (f.map_rel h'.1).imp id (⟨·, hf h'.2.1, hf h'.2.2⟩)⟩ h.2⟩

/-- A homomorphism of relations that maps `s` to `u` preserves reachability within them. -/
lemma map (f : r.Hom r') (h : r.ReachesWithin a b n s) (hf : Set.MapsTo f s u) :
    r'.ReachesWithin (f a) (f b) n u :=
  h.mapRefl ⟨f, fun h => .inr (f.map_rel h)⟩ hf

/-- The step bound and the set can be enlarged. -/
lemma mono (h : r.ReachesWithin a b m s) (hn : m ≤ n) (hs : s ⊆ t) : r.ReachesWithin a b n t :=
  ⟨hs h.1, (h.map ⟨id, id⟩ hs).2.mono hn⟩

end ReachesWithin

end SetRel
