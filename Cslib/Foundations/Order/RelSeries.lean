/-
Copyright (c) 2026 Aviv Bar Natan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan
-/

module

public import Cslib.Init
public import Mathlib.Order.RelSeries

/-!
# Relation series within a set

`RelSeries.StaysWithin p s` says that every member of the relation series `p` lies in `s`.
`SetRel.ReachesWithin r a b n s` says that `a` reaches `b` in at most `n` steps of `r` without
leaving `s`: there is a relation series of `r` from `a` to `b` of length at most `n` that stays
within `s`. It composes by `refl`, `single`, `head`, `trans` and `map`, and by `mapRefl` along maps
into the reflexive closure `SetRel.id ∪ r'`, whose repeated members `exists_of_id_union` drops.

## Main definitions

* `RelSeries.StaysWithin`: every member of a relation series lies in a set.
* `SetRel.ReachesWithin`: reachability in at most `n` steps within a set.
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

/-- `a` reaches `b` in at most `n` steps of `r` within `s`: there is a relation series of `r` from
`a` to `b` of length at most `n` that stays within `s`. -/
def ReachesWithin (r : SetRel α α) (a b : α) (n : ℕ) (s : Set α) : Prop :=
  ∃ p : RelSeries r, p.head = a ∧ p.last = b ∧ p.length ≤ n ∧ p.StaysWithin s

namespace ReachesWithin

variable {s t : Set α} {u : Set β} {a b c : α} {m n : ℕ}

/-- The start lies in the set. -/
lemma head_mem (h : r.ReachesWithin a b n s) : a ∈ s :=
  let ⟨p, hh, _, _, hp⟩ := h
  hh ▸ hp _ p.head_mem

/-- The end lies in the set. -/
lemma last_mem (h : r.ReachesWithin a b n s) : b ∈ s :=
  let ⟨p, _, hl, _, hp⟩ := h
  hl ▸ hp _ p.last_mem

/-- A member of `s` reaches itself in no steps. -/
lemma refl (ha : a ∈ s) : r.ReachesWithin a a 0 s :=
  ⟨.singleton r a, rfl, rfl, le_rfl, fun _ ⟨_, hx⟩ => hx ▸ ha⟩

/-- A step between members of `s` reaches within `s` in one step. -/
lemma single (h : a ~[r] b) (ha : a ∈ s) (hb : b ∈ s) : r.ReachesWithin a b 1 s :=
  ⟨(RelSeries.singleton r a).snoc b (show ((RelSeries.singleton r a).last, b) ∈ r from h),
    by simp, by simp, by simp, fun _ hx => by
    rcases RelSeries.mem_snoc.mp hx with ⟨_, rfl⟩ | rfl <;> assumption⟩

/-- Reachability within `s` is transitive, the step bounds adding. -/
lemma trans (h : r.ReachesWithin a b m s) (h' : r.ReachesWithin b c n s) :
    r.ReachesWithin a c (m + n) s :=
  let ⟨p, hh, hl, hm, hp⟩ := h
  let ⟨q, hh', hl', hn, hq⟩ := h'
  ⟨p.smash q (hl.trans hh'.symm), by simp [hh], by simp [hl'], by simp; lia,
    fun _ hx => (RelSeries.mem_or_mem_of_mem_smash hx).elim (hp _) (hq _)⟩

/-- A step from a member of `s`, followed by reachability within `s`. -/
lemma head (h : a ~[r] b) (ha : a ∈ s) (h' : r.ReachesWithin b c n s) :
    r.ReachesWithin a c (n + 1) s :=
  Nat.add_comm 1 n ▸ (single h ha h'.head_mem).trans h'

/-- The step bound and the set can be enlarged. -/
lemma mono (h : r.ReachesWithin a b m s) (hn : m ≤ n) (hs : s ⊆ t) : r.ReachesWithin a b n t :=
  let ⟨p, hh, hl, hm, hp⟩ := h
  ⟨p, hh, hl, hm.trans hn, fun x hx => hs (hp x hx)⟩

/-- **A map that may contract steps.** A map that sends every step of `r` to a step of `r'` or
to a single point maps reachability within `s` to reachability within `u`, in at most as many
steps. -/
lemma mapRefl (f : r.Hom (SetRel.id ∪ r')) (h : r.ReachesWithin a b n s)
    (hf : Set.MapsTo f s u) : r'.ReachesWithin (f a) (f b) n u :=
  let ⟨p, hh, hl, hn, hp⟩ := h
  let ⟨q, hqh, hql, hqn, hq⟩ := (p.map f).exists_of_id_union
  ⟨q, by simp [hqh, hh], by simp [hql, hl], hqn.trans hn, fun _ hy =>
    let ⟨x, hx, e⟩ := RelSeries.exists_of_mem_map (hq _ hy)
    e ▸ hf (hp x hx)⟩

/-- A homomorphism of relations that maps `s` to `u` preserves reachability within them. -/
lemma map (f : r.Hom r') (h : r.ReachesWithin a b n s) (hf : Set.MapsTo f s u) :
    r'.ReachesWithin (f a) (f b) n u :=
  h.mapRefl ⟨f, fun h => .inr (f.map_rel h)⟩ hf

end ReachesWithin

end SetRel
