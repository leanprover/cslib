/-
Copyright (c) 2026 Aviv Bar Natan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan
-/

module

public import Cslib.Init
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Order.Interval.Finset.Basic

/-!
# Counting the elements of a nonempty interval

Mathlib's `NonemptyInterval α` is an interval `[fst, snd]` with `fst ≤ snd`, ordered by inclusion.
In a locally finite order such an interval has finitely many elements. This file makes it a
`Fintype`, so that `Fintype.card s` is the number of elements of `s`, and shows that a strictly
larger interval has more elements.
-/

@[expose] public section

namespace NonemptyInterval

variable {α : Type*} [PartialOrder α]

@[simp]
lemma mem_zero [Zero α] {a : α} : a ∈ (0 : NonemptyInterval α) ↔ a = 0 :=
  mem_pure

variable [LocallyFiniteOrder α]

instance instFintype (s : NonemptyInterval α) : Fintype s :=
  .ofFinset (p := (s : Set α)) (Finset.Icc s.fst s.snd) fun _ ↦ Finset.mem_Icc

lemma card_coe (s : NonemptyInterval α) : Fintype.card s = (Finset.Icc s.fst s.snd).card :=
  Fintype.card_ofFinset ..

/-- A strictly larger interval has more elements. -/
lemma card_strictMono : StrictMono fun s : NonemptyInterval α ↦ Fintype.card s := fun s t h ↦ by
  simp only [card_coe]
  refine Finset.card_lt_card (Finset.coe_ssubset.mp ?_)
  rw [Finset.coe_Icc, Finset.coe_Icc]
  exact coe_ssubset_coe.mpr h

lemma card_mono : Monotone fun s : NonemptyInterval α ↦ Fintype.card s :=
  card_strictMono.monotone

end NonemptyInterval
