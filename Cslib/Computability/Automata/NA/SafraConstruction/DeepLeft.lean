/-
Copyright (c) 2026 Ching-Tsun Chou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ching-Tsun Chou
-/

module

public import Cslib.Foundations.Data.List.Miscellaneous
public import Mathlib.Data.List.Lex
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Lattice

/-! # The deep-left order

The main goal of this file is to define the `DeepLeft` order on `List α` (where `α` is
linearly ordered) and prove some results about it.  Think of the lists in `List α` as
arranged in an infinite tree where the branches are ordered lexicographically from left
to right.  `DeepLeft x y` means that either `x` is deeper than `y` (namely, `y <+: x`),
or `x` is to the left of `y` (namely, `x < y ∧ ¬ x <+: y`).  The `DeepLeft` order plays
a key role in the Safra construction, though that fact is not immediately obvious from
[Safra1988] and [Schewe2009].
-/

@[expose] public section

namespace List

variable {α : Type*}

variable [LinearOrder α] {x y z w : List α}

/-- If `x ≤ y` lexicographically, then any same-length prefixes of `x` and `y`
are lexicographically ordered by `≤`. -/
lemma take_le_take_of_le (h : x ≤ y) (n : ℕ) : x.take n ≤ y.take n := by
  obtain (rfl | h') := h.eq_or_lt <;> clear h
  · rfl
  · induction h' generalizing n
    all_goals cases n; exact le_refl []
    case inr.nil => simpa using le_of_lt Lex.nil
    case inr.rel h _ => simpa using le_of_lt <| Lex.rel h
    case inr.cons ih _  => simpa using cons_le_cons _ (ih _)

/-- Two lists that agree up to a position where the first has a smaller element are strictly
ordered lexicographically. -/
theorem append_cons_lt {a b : α} (x y z : List α) (hab : a < b) :
    x ++ a :: y < x ++ b :: z :=
  Lex.append_left _ (Lex.rel hab) x

/-- Two lists that agree up to a position where the first has a smaller element are not in the
prefix relation. -/
theorem append_cons_not_prefix {a b : α} (x y z : List α) (hab : a < b) :
    ¬ x ++ a :: y <+: x ++ b :: z := by
  grind [prefix_append_right_inj]

/-- When `x < y` but `x` is not a prefix of `y`, the two lists share a common prefix `z` and
then their respective next elements `a` and `b` satisfy `a < b`. -/
theorem proper_prefix_of_lt_not_prefix (hlt : x < y) (hnp : ¬ x <+: y) :
    ∃ z a b x' y', a < b ∧ x = z ++ a :: x' ∧ y = z ++ b :: y' := by
  induction hlt with
  | nil => exact absurd nil_prefix hnp
  | rel h => exact ⟨[], _, _, _, _, h, rfl, rfl⟩
  | @cons c _ _ _ ih =>
    obtain ⟨z, a, b, x', y', hab, rfl, rfl⟩ :=
      ih fun hc => hnp (cons_prefix_cons.mpr ⟨rfl, hc⟩)
    exact ⟨c :: z, a, b, x', y', hab, rfl, rfl⟩

/-- When `x < y` but `x` is not a prefix of `y`, the two lists differ at a position inside `x`,
which is therefore also a position at which any extension `z` of `x` is less than `y`. -/
theorem lt_not_prefix_left_is_prefix_lt (hlt : x < y) (hnp : ¬ x <+: y) (hp : x <+: z) :
    z < y := by
  obtain ⟨t, rfl⟩ := hp
  obtain ⟨u, a, b, x', y', hab, rfl, rfl⟩ := proper_prefix_of_lt_not_prefix hlt hnp
  simp only [append_assoc, cons_append]
  exact append_cons_lt u (x' ++ t) y' hab

/-- When `x < y` but `x` is not a prefix of `y`, any prefix `z` of `y` is either a prefix of `x`
(if it ends before the position where `x` and `y` differ) or else `x` differs from `z` at that
position. -/
theorem lt_not_prefix_right_has_prefix (hlt : x < y) (hnp : ¬ x <+: y) (hp : z <+: y) :
    z <+: x ∨ (x < z ∧ ¬ x <+: z) := by
  obtain ⟨r, hr⟩ := hp
  obtain ⟨u, a, b, x', y', hab, rfl, rfl⟩ := proper_prefix_of_lt_not_prefix hlt hnp
  rcases append_eq_append_iff.mp hr with ⟨v, rfl, -⟩ | ⟨v, rfl, hv⟩
  · exact Or.inl ((prefix_append z v).trans (prefix_append _ _))
  · rcases v with _ | ⟨c, v⟩
    · exact Or.inl (by simp)
    · obtain ⟨rfl, -⟩ := cons_eq_cons.mp hv
      exact Or.inr ⟨append_cons_lt u x' v hab, append_cons_not_prefix u x' v hab⟩

/-- Strict lexicographic order is preserved by extending the larger. -/
theorem lt_not_prefix_right_is_prefix_lt (hlt : x < y) (hp : y <+: z) : x < z := by
  obtain ⟨r, rfl⟩ := hp
  exact Lex.append_right _ r hlt

/-- Strict lexicographic order without the prefix relation is preserved by extending the larger:
the smaller is not a prefix of the extension. -/
theorem lt_not_prefix_right_is_prefix_not_prefix (hlt : x < y) (hnp : ¬ x <+: y)
    (hp : y <+: z) : ¬ x <+: z := by
  obtain ⟨r, rfl⟩ := hp
  obtain ⟨u, a, b, x', y', hab, rfl, rfl⟩ := proper_prefix_of_lt_not_prefix hlt hnp
  simp only [append_assoc, cons_append]
  exact append_cons_not_prefix u x' (y' ++ r) hab

/-- Strict lexicographic order without the prefix relation is transitive: the prefix part. (The
`<` part is just `lt_trans`.) -/
theorem lt_not_prefix_right_lt_not_prefix_not_prefix (hltxy : x < y) (hnpxy : ¬ x <+: y)
    (hltyz : y < z) (hnpyz : ¬ y <+: z) : ¬ x <+: z := by
  obtain ⟨v, c, d, y', z', hcd, rfl, rfl⟩ := proper_prefix_of_lt_not_prefix hltyz hnpyz
  rcases lt_not_prefix_right_has_prefix hltxy hnpxy (prefix_append v _) with ⟨w, rfl⟩ | h
  · have hlt : w < c :: y' := (append_left_lt_iff v).mp hltxy
    rcases w with _ | ⟨e, w⟩
    · exact absurd (by simp) hnpxy
    · have hed : e < d := by
        cases hlt with
        | rel h => exact lt_trans h hcd
        | cons _ => exact hcd
      exact append_cons_not_prefix v w z' hed
  · exact lt_not_prefix_right_is_prefix_not_prefix h.left h.right (prefix_append v _)

/-- When `y < z` but `y` is not a prefix of `z`, any prefix `x` of `y` is either a prefix of `z`
or else differs from `z` at the same position as `y`. -/
theorem prefix_right_lt_not_prefix (hp : x <+: y) (hlt : y < z) (hnp : ¬ y <+: z) :
    x <+: z ∨ (x < z ∧ ¬ x <+: z) := by
  obtain ⟨r, hr⟩ := hp
  obtain ⟨u, a, b, y', z', hab, rfl, rfl⟩ := proper_prefix_of_lt_not_prefix hlt hnp
  rcases append_eq_append_iff.mp hr with ⟨v, rfl, -⟩ | ⟨v, rfl, hv⟩
  · exact Or.inl ((prefix_append x v).trans (prefix_append _ _))
  · rcases v with _ | ⟨c, v⟩
    · exact Or.inl (by simp)
    · obtain ⟨rfl, -⟩ := cons_eq_cons.mp hv
      exact Or.inr ⟨append_cons_lt u v z' hab, append_cons_not_prefix u v z' hab⟩

/-- `DeepLeft x y` iff either `y` is a prefix of `x` (corresponding to `Deep`),
or `x < y` lexicographically and `x` is not a prefix of `y` (corresponding to `Left`). -/
def DeepLeft (x y : List α) : Prop :=
  y <+: x ∨ (x < y ∧ ¬ x <+: y)

/-- `DeepLeft` is a total order. -/
theorem deepLeft_total (x y : List α) :
    DeepLeft x y ∨ DeepLeft y x := by
  grind [DeepLeft]

/-- `DeepLeft` is reflexive. -/
theorem deepLeft_refl (p : List α) : DeepLeft p p := by
  grind [DeepLeft]

/-- `DeepLeft` is antisymmetric. -/
theorem deepLeft_antisymm :
    DeepLeft x y → DeepLeft y x → x = y := by
  grind [DeepLeft, IsPrefix.eq_of_length_le]

/-- `DeepLeft` is transitive. -/
theorem deepLeft_trans :
    DeepLeft x y → DeepLeft y z → DeepLeft x z := by
  rintro (hpf1 | hlt1) (hpf2 | hlt2)
  · grind [DeepLeft]
  · exact Or.inr ⟨lt_not_prefix_left_is_prefix_lt hlt2.left hlt2.right hpf1,
      fun h ↦ hlt2.right (hpf1.trans h)⟩
  · exact lt_not_prefix_right_has_prefix hlt1.left hlt1.right hpf2
  · exact Or.inr ⟨lt_trans hlt1.left hlt2.left,
      lt_not_prefix_right_lt_not_prefix_not_prefix hlt1.left hlt1.right hlt2.left hlt2.right⟩

/-- `DeepLeft` is a linear order. -/
instance : IsLinearOrder (List α) DeepLeft where
  refl := deepLeft_refl
  trans _ _ _ := deepLeft_trans
  antisymm _ _ := deepLeft_antisymm
  total := deepLeft_total

/-- Every finite nonempty set of lists has a least element with respect to `DeepLeft`. -/
theorem deepLeft_min_exists (s : Set (List α)) (hf : s.Finite) (hne : s.Nonempty) :
    ∃ m ∈ s, ∀ y ∈ s, DeepLeft m y := by
  obtain ⟨s, rfl⟩ := hf.exists_finset_coe
  simp only [Finset.coe_nonempty, Finset.mem_coe] at hne ⊢
  clear hf
  induction s using Finset.induction_on with
  | empty => simp at hne
  | insert x s _ ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨x, by simp, by simp [deepLeft_refl]⟩
    · obtain ⟨m, hm, hmin⟩ := ih hs
      rcases deepLeft_total x m with h | h
      · refine ⟨x, by simp, ?_⟩
        simpa using ⟨deepLeft_refl x, fun y hy => deepLeft_trans h (hmin y hy)⟩
      · exact ⟨m, by simp [hm], by simpa using ⟨h, hmin⟩⟩

/-- The `DeepLeft` minimum of a finite nonempty set of lists.
NOTE: What we really would like to have is a version of `Finset.min'` for unbundled linear orders.
-/
noncomputable def deepLeftMin (s : Set (List α)) (hf : s.Finite) (hne : s.Nonempty) : List α :=
  Classical.choose (deepLeft_min_exists s hf hne)

-- theorem deepLeftMin_spec (s : Set (List α)) (hf : s.Finite) (hne : s.Nonempty) :
--     deepLeftMin s hf hne ∈ s ∧ ∀ y ∈ s, DeepLeft (deepLeftMin s hf hne) y :=
--   Classical.choose_spec (deepLeft_min_exists s hf hne)

theorem deepLeftMin_mem (s : Set (List α)) (hf : s.Finite) (hne : s.Nonempty) :
    deepLeftMin s hf hne ∈ s :=
  Classical.choose_spec (deepLeft_min_exists s hf hne) |>.left

theorem le_deepLeftMin (s : Set (List α)) (hf : s.Finite) {y : List α}
    (hy : y ∈ s) : DeepLeft (deepLeftMin s hf ⟨y, hy⟩) y :=
  Classical.choose_spec (deepLeft_min_exists s hf ⟨y, hy⟩) |>.right y hy

/-- If `DeepLeft x y`, then any same-length prefixes of `x` and `y` up to `y.length`
are lexicographically ordered by `≤`. -/
theorem take_le_take_of_deepLeft {n : ℕ} (hl : n ≤ y.length)
    (h : DeepLeft x y) : x.take n ≤ y.take n := by
  rcases h with hp | ⟨hlt, -⟩
  · exact (take_eq_of_prefix hp hl).le
  · exact take_le_take_of_le hlt.le n

/-- A prefix of a list that is `DeepLeft` of `z` is either a prefix of `z` or `DeepLeft` of `z`. -/
theorem prefix_deepLeft (ht : x <+: y) (h : DeepLeft y z) :
    x <+: z ∨ DeepLeft x z := by
  rcases h with hp | ⟨hlt, hnp⟩
  · rcases prefix_or_prefix_of_prefix ht hp with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rcases prefix_right_lt_not_prefix ht hlt hnp with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

/-- If `y` is `DeepLeft` of `z`, then any prefix of `y` is `DeepLeft` of the prefix of `z` of the
same length. -/
theorem prefix_deepLeft_has_prefix (hz : x <+: y) (h : DeepLeft y z)
    (hy : w <+: z) (hl : x.length = w.length) : DeepLeft x w := by
  rcases prefix_deepLeft hz h with h | h | ⟨hlt, hnp⟩
  · rw [(prefix_of_prefix_length_le h hy hl.le).eq_of_length hl]
    exact deepLeft_refl w
  · rw [(hy.trans h).eq_of_length hl.symm]
    exact deepLeft_refl x
  · rcases lt_not_prefix_right_has_prefix hlt hnp hy with h | h
    · rw [h.eq_of_length hl.symm]
      exact deepLeft_refl x
    · exact Or.inr h

end List
