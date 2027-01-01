/-
Copyright (c) 2026 Chris Anto Fröschl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Anto Fröschl
-/

module

public import Cslib.Foundations.Relation.Attr
public import Cslib.Languages.LambdaCalculus.Unscoped.Untyped.FreeIndices

/-! # Abstraction over a free index

The constructor `abs` always binds the index `0`. The abstraction `dLAM i t` instead binds the
free index `i` of `t`, the way `λx. t` binds the name `x`. With it, de Bruijn terms can be
built and reasoned about like named terms.

Every abstraction is a `dLAM` over any index that is not free in it (Lemma 6 of
[Norrish2007a]). The file ends with β-reduction `DBeta'`, stated with `dLAM` in place of `abs`.

## Main definitions

* `Term.dLAM`: abstraction over a free index.
* `DBeta'`: β-reduction stated with `dLAM`.

## Main statements

* `Term.fv_dLAM`: `dLAM i` removes `i` from the free indices.
* `Term.exists_abs_eq_dLAM`: every abstraction is a `dLAM` over any index not free in it.
* `Term.subst_dLAM_of_ne`: substitution for another index commutes with `dLAM`.

## References

* [M. Norrish and R. Vestergaard, *Proof Pearl: de Bruijn Terms Really Do Work*][Norrish2007a]
-/

@[expose] public section

namespace Cslib.LambdaCalculus.Unscoped.Untyped

namespace Term

/-- Definition 5 [Norrish2007a]: `dLAM i t` binds the free index `i` of `t`.

It works in two steps:
1. `incre 1 0 t` makes room for a new binder, so the free index `i` becomes `i + 1`.
2. Substituting `var 0` for `i + 1` points that index at the new binder.

For example, `dLAM 2 (app (var 2) (var 5)) = abs (app (var 0) (var 6))`. Different indices can
give the same term, as for α-equivalent abstractions: `dLAM 0 (var 0) = dLAM 1 (var 1)`. -/
def dLAM (i : ℕ) (t : Term) : Term := abs (subst (i + 1) (var 0) (incre 1 0 t))

/-- The free indices of `dLAM i t` are those of `t` except `i`. -/
lemma fv_dLAM {i : ℕ} {t : Term} : (dLAM i t).fv = t.fv.erase i := by
  ext j
  grind [dLAM, mem_fv_abs, mem_fv_subst, mem_fv_incre, mem_fv_var]

/-- If `i` is not free in `t`, then `t = subst i (var n) (incre 1 n t₀)` for some `t₀`.

This generalizes `exists_abs_eq_dLAM` so that it can be proved by induction. -/
private lemma exists_eq_subst_incre {t : Term} {i : ℕ} (n : ℕ) (h : i ∉ t.fv) :
    ∃ t₀, t = subst i (var n) (incre 1 n t₀) := by
  induction t generalizing i n with
  | var m =>
    rw [mem_fv_var] at h
    obtain rfl | hmn := eq_or_ne m n
    · obtain hi | hi := lt_or_ge i m
      · exact ⟨var i, by grind [incre, subst]⟩
      · exact ⟨var (i - 1), by grind [incre, subst]⟩
    · obtain hm | hm := lt_or_ge m n
      · exact ⟨var m, by grind [incre, subst]⟩
      · exact ⟨var (m - 1), by grind [incre, subst]⟩
  | abs t ih =>
    obtain ⟨t₀, ht⟩ := ih (n + 1) (mem_fv_abs.not.mp h)
    exact ⟨abs t₀, by grind [incre, subst]⟩
  | app t u iht ihu =>
    rw [mem_fv_app, not_or] at h
    obtain ⟨t₀, ht⟩ := iht n h.1
    obtain ⟨u₀, hu⟩ := ihu n h.2
    exact ⟨app t₀ u₀, by rw [incre, subst, ← ht, ← hu]⟩

/-- Lemma 6 [Norrish2007a]: if `i` is not free in `abs t`, then `abs t = dLAM i t₀` for some
`t₀`.

So any index that is not free can serve as the bound index of an abstraction, as any fresh
name can in `λx. t`. -/
lemma exists_abs_eq_dLAM {t : Term} {i : ℕ} (h : i ∉ (abs t).fv) : ∃ t₀, abs t = dLAM i t₀ := by
  obtain ⟨t₀, ht⟩ := exists_eq_subst_incre 0 (mem_fv_abs.not.mp h)
  exact ⟨t₀, by rw [dLAM, ← ht]⟩

/-- Substitution for `j` commutes with `dLAM i`.

As for `λx` on named terms, this needs `i ≠ j` and that `i` is not free in the substituted
term. -/
lemma subst_dLAM_of_ne {z t : Term} {i j : ℕ} (hij : i ≠ j) (hi : i ∉ z.fv) :
    subst j z (dLAM i t) = dLAM i (subst j z t) := by
  rw [dLAM, dLAM, subst, subst_comm_of_ne (by omega) (by simp [mem_fv_var])
    (by grind [mem_fv_incre]), incre_subst]
  simp

end Term

open Term in
/-- Definition 7 [Norrish2007a]: β-reduction on de Bruijn terms, stated with `dLAM`.

The rules read like β-reduction on named terms: `dLAM i` takes the place of `λx`, and `subst i`
of substitution for `x`.

Here `subst` is the substitution of Definition 4 [Norrish2007a]. Unlike `sub`, it does not lower
the other free indices. -/
@[reduction_sys "d'"]
inductive DBeta' : Term → Term → Prop where
  /-- Contraction of a redex: `app (dLAM i t) u` reduces to `subst i u t`. -/
  | red (i : ℕ) (t u : Term) : DBeta' (app (dLAM i t) u) (subst i u t)
  /-- Congruence in the left argument of an application. -/
  | appL {t u : Term} (z : Term) : DBeta' t u → DBeta' (app t z) (app u z)
  /-- Congruence in the right argument of an application. -/
  | appR {t u : Term} (z : Term) : DBeta' t u → DBeta' (app z t) (app z u)
  /-- Congruence under `dLAM`. -/
  | lam {t u : Term} (i : ℕ) : DBeta' t u → DBeta' (dLAM i t) (dLAM i u)

end Cslib.LambdaCalculus.Unscoped.Untyped
