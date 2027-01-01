/-
Copyright (c) 2025 Bolton Bailey, 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey, Christian Reitwiessner
-/

module

public import Cslib.Foundations.Order.RelSeries
public import Mathlib.Data.Set.Card

/-!
# Shortening relation series

`RelSeries.exists_injective` gives a series with the same endpoints and no repeated elements.
Counting its elements bounds its length by the size of the reachable set
(`Relation.ReflTransGen.exists_relSeries_lt_encard`).
-/

@[expose] public section

variable {α : Type*} {r : SetRel α α} {R : α → α → Prop} {a b : α}

/-- Every series admits a series of at most the same length between its endpoints
that visits each element at most once. -/
theorem RelSeries.exists_injective (p : RelSeries r) :
    ∃ q : RelSeries r, q.head = p.head ∧ q.last = p.last ∧ q.length ≤ p.length ∧
      Function.Injective q := by
  let paths := {q : RelSeries r | q.head = p.head ∧ q.last = p.last}
  obtain ⟨q, ⟨hh, hl⟩, hmin⟩ := (measure RelSeries.length).wf.has_min paths ⟨p, rfl, rfl⟩
  refine ⟨q, hh, hl, le_of_not_gt (hmin p ⟨rfl, rfl⟩), Function.Injective.of_lt_imp_ne ?_⟩
  intro i j hij heq
  -- Cutting out the segment between two equal entries would contradict minimality.
  have join : (q.take i).last = (q.drop j).head := by simpa using heq
  apply hmin ((q.take i).smash (q.drop j) join) ⟨by simpa using hh, by simpa using hl⟩
  change ((q.take i).smash (q.drop j) join).length < q.length
  simp only [smash_length, take_length, drop_length]
  omega

/-- A reachable element can be reached in fewer steps than the number of reachable elements.
The bound is automatic when the reachable set is infinite. -/
theorem Relation.ReflTransGen.exists_relSeries_lt_encard
    (h : Relation.ReflTransGen R a b) :
    ∃ p : RelSeries {(x, y) | R x y}, p.head = a ∧ p.last = b ∧
      (p.length : ℕ∞) < {x | Relation.ReflTransGen R a x}.encard := by
  obtain ⟨p, rfl, rfl⟩ := h.exists_relSeries
  obtain ⟨q, hh, hl, _, hinj⟩ := p.exists_injective
  refine ⟨q, hh, hl, lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self q.length)) ?_⟩
  refine (Set.le_encard_iff_exists_fin_injective _ _).mpr ⟨q, ?_, hinj⟩
  intro i
  simpa [hh] using (q.take i).reflTransGen
