/-
Copyright (c) 2026 Ching-Tsun Chou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ching-Tsun Chou
-/

module

public import Cslib.Init

/-! # Some miscellaneous results about lists
-/

@[expose] public section

namespace List

variable {α : Type*} {x y : List α} {q : List α → Bool}

theorem take_eq_of_prefix {l : ℕ} (hp : x <+: y) (hl : l ≤ x.length) :
    y.take l = x.take l := by
  obtain ⟨t, rfl⟩ := hp
  exact take_append_of_le_length hl

theorem find?_inits_eq_none (h : x.inits.find? q = none) :
    ∀ z, z <+: x → q z = false := by
  intro z hz
  simpa using find?_eq_none.1 h z (mem_inits _ _ |>.2 hz)

theorem find?_inits_eq_some (h : x.inits.find? q = some y) :
    y <+: x ∧ q y = true ∧ ∀ z, z <+: y → z ≠ y → q z = false := by
  obtain ⟨hy, i, hi, hxi, hmin⟩ := find?_eq_some_iff_getElem.1 h
  rw [getElem_inits] at hxi
  subst hxi
  split_ands
  · exact take_prefix _ _
  · assumption
  · intro z hz hne
    have _ : z.length < i := by grind [hz.length_le, hz.eq_of_length]
    grind [getElem_inits, prefix_iff_eq_take]

end List
