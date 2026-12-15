/-
Copyright (c) 2026 Ching-Tsun Chou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ching-Tsun Chou
-/

module

public import Cslib.Computability.Automata.NA.SafraConstruction.Tree
public import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.List
import Mathlib.SetTheory.Cardinal.NatCard

/-! # Results about lower bounded tree over `ℕ`
-/

@[expose] public section

namespace List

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

end List

namespace Descriptive.Tree

open List

/-- `IsLowerBounded T b` means that `T` is a finite lower tree whose size is `< b`. -/
structure IsLowerBounded (T : tree ℕ) (b : ℕ) where
  isLower : IsLower T
  finite : Finite T
  bounded : T.val.ncard < b

variable {T : tree ℕ} {b : ℕ}

/-- If `IsLowerBounded T b`, then the length of every path in `T` is `< b` and
every element in that path is `< b`. -/
theorem IsLowerBounded.mem_boundedLists (hb : IsLowerBounded T b)
    {x : List ℕ} (hx : x ∈ T) : x ∈ boundedLists b b := by
  refine ⟨?_, fun i hi ↦ ?_⟩
  · have hL : ((range (x.length + 1)).map (x.take ·)).Nodup := by
      refine Nodup.map_on (fun i hi j hj hij ↦ ?_) nodup_range
      lia [length_take, List.mem_range]
    have := Nodup.length_le_ncard hL hb.finite (by
      simp only [mem_map]
      rintro _ ⟨i, -, rfl⟩
      exact mem_of_prefix (take_prefix i x) hx)
    simp only [length_map, length_range] at this
    exact (Nat.lt_of_succ_le this).trans hb.bounded
  · obtain ⟨y, z, rfl⟩ := append_of_mem hi
    have hyi : y ++ [i] ∈ T := mem_of_prefix ⟨z, by simp⟩ hx
    have hL : ((range (i + 1)).map (y ++ [·])).Nodup :=
      nodup_range.map fun j k hjk ↦ by simpa using hjk
    have := Nodup.length_le_ncard hL hb.finite (by
      simp only [mem_map, List.mem_range]
      rintro _ ⟨j, hj, rfl⟩
      exact hb.isLower.concat_mem_of_le hyi (by lia))
    simp only [length_map, length_range] at this
    exact (Nat.lt_of_succ_le this).trans hb.bounded

/-- If `IsLowerBounded T b`, then every path in `T` is in `boundedLists b b`. -/
theorem IsLowerBounded.subset_boundedLists (hb : IsLowerBounded T b) :
    (T : Set (List ℕ)) ⊆ boundedLists b b :=
  fun _ hx ↦ hb.mem_boundedLists hx

end Descriptive.Tree
