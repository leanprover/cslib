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

/-- `LeftOf x y` means that `x` is to the left of `y` in the tree of lists, namely,
`x < y` lexicographically and `x` is not a prefix of `y`. -/
structure LeftOf (x y : List α) : Prop where
  protected lt : x < y
  left_not_prefix : ¬ x <+: y

/-- Two lists that agree up to a position where the first has a smaller element are in the
`LeftOf` relation. -/
theorem LeftOf.of_append_cons {a b : α} (x y z : List α) (hab : a < b) :
    LeftOf (x ++ a :: y) (x ++ b :: z) :=
  ⟨Lex.append_left _ (Lex.rel hab) x, by grind [prefix_append_right_inj]⟩

/-- If `x` is to the left of `y`, then `y` is not a prefix of `x`. -/
theorem LeftOf.not_prefix (hlo : LeftOf x y) : ¬ y <+: x := by
  rintro ⟨r, rfl⟩
  exact lt_irrefl (y ++ r) (Lex.append_right _ r hlo.lt)

/-- When `x` is to the left of `y`, the two lists share a common prefix `z` and then their
respective next elements `a` and `b` satisfy `a < b`. -/
theorem LeftOf.proper_prefix (hlo : LeftOf x y) :
    ∃ z a b x' y', a < b ∧ x = z ++ a :: x' ∧ y = z ++ b :: y' := by
  obtain ⟨hlt, hnp⟩ := hlo
  induction hlt with
  | nil => exact absurd nil_prefix hnp
  | rel h => exact ⟨[], _, _, _, _, h, rfl, rfl⟩
  | @cons c _ _ _ ih =>
    obtain ⟨z, a, b, x', y', hab, rfl, rfl⟩ :=
      ih fun hc => hnp (cons_prefix_cons.mpr ⟨rfl, hc⟩)
    exact ⟨c :: z, a, b, x', y', hab, rfl, rfl⟩

/-- When `x` is to the left of `y`, the two lists differ at a position inside `x`, which is
therefore also a position at which any extension `z` of `x` is less than `y`. -/
theorem LeftOf.left_is_prefix_lt (hlo : LeftOf x y) (hp : x <+: z) : z < y := by
  obtain ⟨t, rfl⟩ := hp
  obtain ⟨u, a, b, x', y', hab, rfl, rfl⟩ := hlo.proper_prefix
  simp only [append_assoc, cons_append]
  exact (LeftOf.of_append_cons u (x' ++ t) y' hab).lt

/-- When `x` is to the left of `y`, any prefix `z` of `y` is either a prefix of `x` (if it ends
before the position where `x` and `y` differ) or else `x` is to the left of `z`. -/
theorem LeftOf.right_has_prefix (hlo : LeftOf x y) (hp : z <+: y) :
    z <+: x ∨ LeftOf x z := by
  obtain ⟨r, hr⟩ := hp
  obtain ⟨u, a, b, x', y', hab, rfl, rfl⟩ := hlo.proper_prefix
  rcases append_eq_append_iff.mp hr with ⟨v, rfl, -⟩ | ⟨v, rfl, hv⟩
  · exact Or.inl ((prefix_append z v).trans (prefix_append _ _))
  · rcases v with _ | ⟨c, v⟩
    · exact Or.inl (by simp)
    · obtain ⟨rfl, -⟩ := cons_eq_cons.mp hv
      exact Or.inr (LeftOf.of_append_cons u x' v hab)

/-- When `x` is to the left of `y`, `x` is also to the left of any extension `z` of `y`. -/
theorem LeftOf.right_is_prefix_leftOf (hlo : LeftOf x y) (hp : y <+: z) : LeftOf x z := by
  obtain ⟨r, rfl⟩ := hp
  refine ⟨Lex.append_right _ r hlo.lt, ?_⟩
  obtain ⟨u, a, b, x', y', hab, rfl, rfl⟩ := hlo.proper_prefix
  simp only [append_assoc, cons_append]
  exact (LeftOf.of_append_cons u x' (y' ++ r) hab).left_not_prefix

/-- `LeftOf` is transitive: the prefix part. (The `<` part is just `lt_trans`.) -/
theorem LeftOf.right_leftOf_not_prefix (hloxy : LeftOf x y) (hloyz : LeftOf y z) :
    ¬ x <+: z := by
  obtain ⟨v, c, d, y', z', hcd, rfl, rfl⟩ := hloyz.proper_prefix
  rcases hloxy.right_has_prefix (prefix_append v _) with ⟨w, rfl⟩ | h
  · have hlt : w < c :: y' := (append_left_lt_iff v).mp hloxy.lt
    rcases w with _ | ⟨e, w⟩
    · exact absurd (by simp) hloxy.left_not_prefix
    · have hed : e < d := by
        cases hlt with
        | rel h => exact lt_trans h hcd
        | cons _ => exact hcd
      exact (LeftOf.of_append_cons v w z' hed).left_not_prefix
  · exact (h.right_is_prefix_leftOf (prefix_append v _)).left_not_prefix

/-- When `y` is to the left of `z`, any prefix `x` of `y` is either a prefix of `z` or else
`x` is to the left of `z`. -/
theorem LeftOf.prefix_right_leftOf (hp : x <+: y) (hlo : LeftOf y z) :
    x <+: z ∨ LeftOf x z := by
  obtain ⟨r, hr⟩ := hp
  obtain ⟨u, a, b, y', z', hab, rfl, rfl⟩ := hlo.proper_prefix
  rcases append_eq_append_iff.mp hr with ⟨v, rfl, -⟩ | ⟨v, rfl, hv⟩
  · exact Or.inl ((prefix_append x v).trans (prefix_append _ _))
  · rcases v with _ | ⟨c, v⟩
    · exact Or.inl (by simp)
    · obtain ⟨rfl, -⟩ := cons_eq_cons.mp hv
      exact Or.inr (LeftOf.of_append_cons u v z' hab)

/-- `DeepLeft x y` iff either `x` is an extension of `y` (corresponding to `Deep`),
or `x` is to the left of `y` (corresponding to `Left`). -/
def DeepLeft (x y : List α) : Prop :=
  y <+: x ∨ LeftOf x y

/-- `DeepLeft` is a total order. -/
theorem deepLeft_total (x y : List α) :
    DeepLeft x y ∨ DeepLeft y x := by
  grind [DeepLeft, LeftOf]

/-- `DeepLeft` is reflexive. -/
theorem deepLeft_refl (p : List α) : DeepLeft p p := by
  grind [DeepLeft, LeftOf]

/-- `DeepLeft` is antisymmetric. -/
theorem deepLeft_antisymm (hxy : DeepLeft x y) (hyx : DeepLeft y x) : x = y := by
  grind [DeepLeft, LeftOf, IsPrefix.eq_of_length_le]

/-- `DeepLeft` is transitive. -/
theorem deepLeft_trans (hxy : DeepLeft x y) (hyz : DeepLeft y z) : DeepLeft x z := by
  rcases hxy with (hpf1 | hlt1) <;> rcases hyz with (hpf2 | hlt2)
  · grind [DeepLeft, LeftOf]
  · exact Or.inr ⟨hlt2.left_is_prefix_lt hpf1, fun h ↦ hlt2.left_not_prefix (hpf1.trans h)⟩
  · exact hlt1.right_has_prefix hpf2
  · exact Or.inr ⟨lt_trans hlt1.lt hlt2.lt, hlt1.right_leftOf_not_prefix hlt2⟩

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
  · rcases LeftOf.prefix_right_leftOf ht ⟨hlt, hnp⟩ with h | h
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
  · rcases LeftOf.right_has_prefix ⟨hlt, hnp⟩ hy with h | h
    · rw [h.eq_of_length hl.symm]
      exact deepLeft_refl x
    · exact Or.inr h

end List
