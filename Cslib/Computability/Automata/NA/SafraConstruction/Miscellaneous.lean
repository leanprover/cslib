/-
Copyright (c) 2026 Ching-Tsun Chou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ching-Tsun Chou
-/

module

public import Cslib.Init
public import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.List

/-! # Miscellaneous results used in the Safra construction
-/

@[expose] public section

namespace Cslib.SafraConstruction

open List Set

/-- `boundedLists n b` is the set of lists of length `< n` whose entries are `< b`. -/
def boundedLists (n b : ℕ) : Set (List ℕ) :=
  {x | x.length < n ∧ ∀ i ∈ x, i < b}

/-- `boundedLists n b` is finite. -/
theorem boundedLists_finite (n b : ℕ) : (boundedLists n b).Finite := by
  refine ((List.finite_length_lt (Fin b) n).image (List.map Fin.val)).subset ?_
  rintro x ⟨hlen, hlt⟩
  exact ⟨x.pmap Fin.mk hlt, by simpa using hlen, by simp [map_pmap]⟩

/-- A finite set of naturals cannot contain all numbers up to its cardinality. -/
lemma not_forall_le_ncard_mem (s : Set ℕ) (hf : s.Finite) :
    ¬ ∀ j ≤ s.ncard, j ∈ s := by
  intro h
  have := Set.ncard_le_ncard (s := ↑(Finset.range (s.ncard + 1)))
    (fun j hj ↦ h j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) hf
  rw [Set.ncard_coe_finset, Finset.card_range] at this
  lia

end Cslib.SafraConstruction
