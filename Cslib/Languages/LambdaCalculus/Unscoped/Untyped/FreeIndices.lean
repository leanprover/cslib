/-
Copyright (c) 2026 Chris Anto Fröschl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Anto Fröschl
-/

module

public import Cslib.Languages.LambdaCalculus.Unscoped.Untyped.Basic

/-! # Free indices of de Bruijn terms

De Bruijn terms have no variable names. Their free indices take the place of free variables:
an index is free if it points past all binders of the term. For example, in
`abs (app (var 0) (var 3))` the index `0` is bound, and `var 3` is the free index `2`, counted
from outside the binder.

This file describes how `incre` (increment) and `subst` (substitution) change the set `fv t` of
free indices.

## Main statements

* `Term.mem_fv_incre`, `Term.mem_fv_subst`: the free indices after incrementing and after
  substitution.
* `Term.subst_of_notMem_fv`: substituting for an index that is not free changes nothing.
* `Term.incre_subst`: incrementing commutes with substitution.
* `Term.subst_subst`: the substitution lemma, which exchanges two substitutions.
-/

@[expose] public section

namespace Cslib.LambdaCalculus.Unscoped.Untyped

namespace Term

/-- The free index of `var i` is `i`. -/
lemma mem_fv_var {i j : ℕ} : j ∈ (var i).fv ↔ j = i := by
  grind [fv]

/-- The index `j` is free in `abs t` iff `j + 1` is free in `t`. -/
lemma mem_fv_abs {t : Term} {j : ℕ} : j ∈ (abs t).fv ↔ j + 1 ∈ t.fv := by
  simp only [fv, Finset.mem_image, Finset.mem_erase]
  grind

/-- The free indices of `app t u` are those of `t` and those of `u`. -/
lemma mem_fv_app {t u : Term} {j : ℕ} : j ∈ (app t u).fv ↔ j ∈ t.fv ∨ j ∈ u.fv := by
  grind [fv]

/-- The free indices of `incre i n t`.

Free indices below `n` stay as they are, and those from `n` on move up by `i`. -/
lemma mem_fv_incre {t : Term} {i n j : ℕ} :
    j ∈ (incre i n t).fv ↔ j < n ∧ j ∈ t.fv ∨ n + i ≤ j ∧ j - i ∈ t.fv := by
  induction t generalizing n j with
  | var k => grind [incre, mem_fv_var]
  | abs t ih => grind [incre, mem_fv_abs]
  | app t u iht ihu => grind [incre, mem_fv_app]

/-- The free indices of `subst k z t`.

They are the free indices of `t` other than `k`, together with those of `z` if `k` is free
in `t`. -/
lemma mem_fv_subst {z t : Term} {k j : ℕ} :
    j ∈ (subst k z t).fv ↔ j ∈ t.fv ∧ j ≠ k ∨ k ∈ t.fv ∧ j ∈ z.fv := by
  induction t generalizing z k j with
  | var i => grind [subst, mem_fv_var]
  | abs t ih => grind [subst, mem_fv_abs, mem_fv_incre]
  | app t u iht ihu => grind [subst, mem_fv_app]

/-- Substituting for an index that is not free changes nothing. -/
lemma subst_of_notMem_fv {z t : Term} {k : ℕ} (h : k ∉ t.fv) : subst k z t = t := by
  induction t generalizing z k with
  | var i => grind [subst, mem_fv_var]
  | abs t ih => grind [subst, mem_fv_abs]
  | app t u iht ihu => grind [subst, mem_fv_app]

/-- Incrementing commutes with substitution.

The substituted term is incremented along, and so is the index `j` unless it is below `n`. -/
lemma incre_subst {z t : Term} {i n j : ℕ} :
    incre i n (subst j z t) = subst (if j < n then j else j + i) (incre i n z) (incre i n t) := by
  induction t generalizing z n j with
  | var m => grind [incre, subst]
  | abs t ih =>
    have hz : incre i (n + 1) (incre 1 0 z) = incre 1 0 (incre i n z) := incre_comm (l := 0)
    grind [subst, incre]
  | app t u iht ihu => grind [subst, incre]

/-- The substitution lemma: substitutions for distinct indices `k` and `l` can be exchanged if `l`
is not free in `a`. The term `a` is then also substituted into `b`. -/
lemma subst_subst {a b t : Term} {k l : ℕ} (hkl : k ≠ l) (ha : l ∉ a.fv) :
    subst k a (subst l b t) = subst l (subst k a b) (subst k a t) := by
  induction t generalizing a b k l with
  | var m => grind [subst, subst_of_notMem_fv]
  | abs t ih => grind [subst, mem_fv_incre, incre_subst]
  | app t u iht ihu => grind [subst]

end Term

end Cslib.LambdaCalculus.Unscoped.Untyped
