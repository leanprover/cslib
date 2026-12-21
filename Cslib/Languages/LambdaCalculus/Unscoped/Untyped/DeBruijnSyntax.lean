/-
Copyright (c) 2026 zayn7lie. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Wang, Maksym Radziwill
-/
module

public import Mathlib.Data.Nat.Basic
public import Cslib.Foundations.Syntax.HasSubstitution

/-!
# Untyped lambda calculus with de Bruijn indices

This file defines the syntax of untyped lambda terms using de Bruijn indices, together
with the basic operations on terms needed for β-reduction.  Using de Bruijn indices avoids
explicit reasoning about α-conversion and variable names.

## Main definitions

* `Lambda.Term`: the type of lambda terms.
* `Term.incre`: lifting (shifting) of free variables above a cutoff.
* `Term.subst`: raw substitution at a de Bruijn index.
* `Term.decre`: lowering of free variables above a cutoff.
* `Term.sub`: the substitution operation implementing β-contraction.

## Main lemmas

* `Term.incre_zero`: shifting by `0` is the identity.
* `Term.decre_incre`: lowering cancels a corresponding shift.
* `Term.var_sub_self`, `Term.var_sub_of_lt`, `Term.var_sub_of_gt`: basic computations for
  substitution on variables.

## Notes

The definitions in this file are tailored to the later development of one-step β-reduction,
parallel reduction, and the Church–Rosser theorem.

## References

* [T. Nipkow, More Church-Rosser Proofs (in Isabelle/HOL)][Nipkow2001]
-/

@[expose] public section

namespace Cslib.LambdaCalculus.Unscoped.Untyped

/--
Terms of the untyped lambda calculus, represented with de Bruijn indices
(using de Bruijn syntax avoiding α-conversion).

Constructors:
* `var n`: variable with index `n`
* `abs t`: abstraction
* `app t u`: application (apply `u` to `t`)
-/
inductive Term : Type where
  /-- Term variables bounded by n-th λ, if n exceed the number of λ-s, then considered as free. -/
  | var : Nat → Term
  /-- Lambda abstraction, the first var with Nat 1 will be bounded. -/
  | abs : Term → Term
  /-- Term application. -/
  | app : Term → Term → Term
deriving DecidableEq, Repr

namespace Term

/-- `incre i l t` increments `i` for all free vars `≥ l`. -/
def incre (i : Nat) (l : Nat) : Term → Term
  | var k   => if l ≤ k then var (k + i) else var k
  | abs t   => abs (incre i (l + 1) t)
  | app t u => app (incre i l t) (incre i l u)

/-- `subst j s t` substitutes `j` with term `s` in `t`. -/
def subst (j : Nat) (s : Term) : Term → Term
  | var k   => if k = j then s else var k
  | abs t   => abs (subst (j + 1) (incre 1 0 s) t)
  | app t u => app (subst j s t) (subst j s u)

/-- `decre i l t` decrements `i` for all free vars `≥ l + i`.
    the reason using `l + i` is that it is more explicit for
    free variable elimination. For example, after eliminating
    `var k` for Term `t` from the most outside, `decre 1 k t`
    will close the gap caused by `k` elimination. -/
def decre (i : Nat) (l : Nat) : Term → Term
  | var k   => if l + i ≤ k then var (k - i) else var k
  | abs t   => abs (decre i (l + 1) t)
  | app t u => app (decre i l t) (decre i l u)

/-- Substitute `s` for index `n` in `t` and close the gap left by the removed variable. -/
def sub (t : Term) (n : Nat) (s : Term) : Term :=
  decre 1 n (subst n (incre 1 n s) t)

/-- Write `t[n := s]` for capture-avoiding substitution at index `n`. -/
instance : Cslib.HasSubstitution Term Nat Term where
  subst := sub

private lemma sub_def {t s : Term} {n : Nat} :
    t[n := s] = decre 1 n (subst n (incre 1 n s) t) := rfl

/-- Increment of 0 is identity -/
@[simp] theorem incre_zero {l t} : incre 0 l t = t := by
  induction t generalizing l with
  | var k => simp_all only [incre, Nat.add_zero, ite_self]
  | abs t ih => simp_all only [incre]
  | app t u iht ihu => simp_all only [incre]

/-- Decrement of increment with same bound is the same.
Lemma for `var_sub_self` -/
@[simp] theorem decre_incre {l t} :
    decre 1 l (incre 1 l t) = t := by
  induction t generalizing l with
  | var k =>
      unfold decre incre
      cases em (l ≤ k) with
      | inl h => simp_all only [↓reduceIte,
          Nat.add_le_add_iff_right, Nat.add_one_sub_one]
      | inr h =>
          have : ¬(l + 1 ≤ k) := by omega
          simp only [ite_eq_right h, ite_eq_right this]
  | abs t ih => simp_all only [incre, decre]
  | app t u iht ihu => simp_all only [incre, decre]

/-- Substitution replaces the variable at the given index. -/
@[simp] theorem var_sub_self {n : Nat} {s : Term} : (var n)[n := s] = s := by
  simp_all only [sub_def, subst, ↓reduceIte, decre_incre]

/-- Variables below the substitution index are unchanged. -/
@[simp] theorem var_sub_of_lt {k n : Nat} {s : Term} (hk : k < n) :
    (var k)[n := s] = var k := by
  have : ¬(n + 1 ≤ k) := by omega
  simp_all only [sub_def, subst, Nat.ne_of_lt hk,
    ↓reduceIte, decre]

/-- Variables above the substitution index shift down by one. -/
@[simp] theorem var_sub_of_gt {k n : Nat} {s : Term} (hk : k > n) :
    (var k)[n := s] = var (k - 1) := by
  have : n + 1 ≤ k := by omega
  simp_all only [gt_iff_lt, sub_def, subst,
    Nat.ne_of_gt hk, ↓reduceIte, decre]

/-- Increments elimination for same lower bound. -/
@[simp] theorem incre_same_bound_elim {i j n t} :
    (incre i n (incre j n t)) = (incre (i + j) n t) := by
  induction t generalizing i n with
  | var k =>
      cases em (n ≤ k) with
      | inl h =>
          simp_all only [incre, ↓reduceIte,
            le_trans h (Nat.le_add_right k j), var.injEq]
          simp_all only [Nat.add_comm, Nat.add_left_comm]
      | inr h => simp_all only [not_le, incre, ite_eq_right h]
  | abs t' ih => simp_all only [incre]
  | app t₁ t₂ ih₁ ih₂ => simp_all only [incre]

/-- Commutativity of incre. -/
theorem incre_comm {i j k l t} :
    (incre j (k + l + i) (incre i l t))=
      (incre i l (incre j (k + l) t)) := by
  induction t generalizing l with
  | var n =>
      cases em (k + l ≤ n) with
      | inl h =>
          have : l ≤ n := le_trans (Nat.le_add_left _ _) h
          simp_all only [incre, ↓reduceIte,
            Nat.add_le_add_iff_right,
            le_trans this (Nat.le_add_right _ _), var.injEq]
          simp only [Nat.add_comm, Nat.add_left_comm]
      | inr h =>
          simp only [incre, ite_eq_right h]
          cases em (l ≤ n) with
          | inl h' =>
              simp_all only [not_le, ↓reduceIte, incre,
                Nat.add_le_add_iff_right, ite_eq_right_iff]
              intro hk
              have : n < n := Nat.lt_of_lt_of_le h hk
              exact (Nat.lt_irrefl n this).elim
          | inr h' =>
              simp_all only [not_le, ite_eq_right h', incre,
                ite_eq_right_iff, var.injEq, Nat.add_eq_left]
              intro hk
              have hl : l ≤ n := by omega
              exact (Nat.lt_irrefl n
                (Nat.lt_of_lt_of_le h' hl)).elim
  | abs t' ih =>
      simp_all only [Nat.add_comm, incre, Nat.add_assoc]
  | app t₁ t₂ ih₁ ih₂ => simp_all only [incre]

/-- Shifting by one at cutoff `0` commutes with shifting by one at
cutoff `n`, provided the latter cutoff is adjusted to `n + 1`. -/
theorem incre_comm_zero {n s} :
    incre 1 (n + 1) (incre 1 0 s) =
      incre 1 0 (incre 1 n s) := by
  simpa only [Nat.add_zero]
    using (incre_comm (i := 1) (l := 0) (j := 1) (k := n) (t := s))

/-- Substitution under a lambda abstraction increments the substitution
index and lifts the substituting term to avoid variable capture. -/
@[simp] theorem abs_sub_zero {t : Term} {n : Nat} {s : Term} :
    (abs t)[n := s] = abs (t[n + 1 := incre 1 0 s]) := by
  simp_all only [sub_def, subst, decre, incre_comm_zero]

/-- Substitution distributes over application. -/
@[simp] theorem app_sub {t u s : Term} {n : Nat} :
    (app t u)[n := s] = app (t[n := s]) (u[n := s]) := rfl

private lemma incre_sub_var {i l n k : Nat} {s : Term} :
    (incre i (l + n + 1) (var k))[n := incre i (l + n) s] =
      incre i (l + n) ((var k)[n := s]) := by
  cases em (k = n) with
  | inl h =>
      have : ¬ (l + n + 1 ≤ n) := by omega
      simp_all only [not_le, sub_def, incre, ite_eq_right this, subst,
        ↓reduceIte, decre_incre]
  | inr h =>
      cases em (l + n + 1 ≤ k) with
      | inl h' =>
          have : ¬(k + i = n) := by omega
          have : n + 1 ≤ k + i := by omega
          have : n + 1 ≤ k := by omega
          have : l + n ≤ k - 1 := by omega
          have : k + i - 1 = k - 1 + i := by omega
          simp_all only [sub_def, incre, ↓reduceIte,
            subst, decre]
      | inr h' =>
          simp_all only [not_le, sub_def, incre, ite_eq_right h',
            subst, ↓reduceIte, decre]
          cases em (n < k) with
          | inl h'' =>
              have : (n + 1 ≤ k) := by omega
              simp_all only [↓reduceIte, incre,
                right_eq_ite_iff, var.injEq, Nat.left_eq_add]
              intro h
              have : ¬(l + n ≤ k - 1) := by omega
              exact (this h).elim
          | inr h'' =>
              have : ¬(n + 1 ≤ k) := by omega
              simp_all only [not_lt, not_le, ite_eq_right, incre,
                right_eq_ite_iff, var.injEq, Nat.left_eq_add]
              intro h
              have : ¬(l + n ≤ k) := by omega
              exact (this h).elim

/-- Shifting commutes with substitution when the cutoff accounts for the removed variable. -/
@[simp] theorem incre_sub {i l n : Nat} {t s : Term} :
    (incre i (l + n + 1) t)[n := incre i (l + n) s] =
      incre i (l + n) (t[n := s]) := by
  induction t generalizing n s with
  | var k => exact incre_sub_var
  | abs t' ih =>
      simp_all only [sub_def, ← incre_comm, incre, subst,
        ← incre_comm_zero, decre, abs.injEq]
      simpa only [Nat.add_assoc]
        using (ih (n := n + 1) (s := incre 1 0 s))
  | app t₁ t₂ ih₁ ih₂ => simp only [incre, app_sub, ih₁, ih₂]

private lemma subst_zero_incre {n t u} :
    subst n t (incre 1 n u) = incre 1 n u := by
  induction u generalizing n t with
  | var k =>
      cases em (n ≤ k) with
      | inl h =>
          simp_all only [incre, ↓reduceIte, subst, ite_eq_right_iff]
          intro; omega
      | inr h =>
          simp_all only [not_le, incre, ite_eq_right h,
            subst, ite_eq_right_iff]
          intro; omega
  | abs t ih => simp_all only [incre, subst]
  | app t v iht ihv => simp_all only [incre, subst]

private lemma sub_incre_same {u r : Term} {m : Nat} :
    (incre 1 m u)[m := r] = u := by
  simp_all only [sub_def, subst_zero_incre, decre_incre]

@[simp] theorem sub_lift_zero {i : Nat} {t : Term} {n : Nat} {u : Term} :
    (incre 1 i t)[n + i + 1 := incre 1 i u] =
      incre 1 i (t[n + i := u]) := by
  induction t generalizing n u i with
  | var k =>
      cases em (k = n + i) with
      | inl hk =>
          simp_all only [sub_def, incre, Nat.le_add_left,
            ↓reduceIte, subst, decre_incre]
      | inr hk =>
        cases em (k < n + i) with
          | inl hlt =>
              have hlt' : k + 1 < n + i + 1 := by omega
              have hnlt : ¬(n + i + 1 ≤ k) := by omega
              simp only [sub_def, incre, subst]
              cases em (i ≤ k) with
              | inl hlt' =>
                  simp_all only [Nat.add_lt_add_iff_right,
                    not_le, ↓reduceIte, subst,
                    Nat.add_right_cancel_iff, decre,
                    Nat.add_le_add_iff_right,
                    Nat.add_one_sub_one, ite_eq_right, incre]
              | inr hlt' =>
                  have h' : ¬(k = n + i + 1) := by omega
                  simp_all only [Nat.add_lt_add_iff_right,
                    not_le, ite_eq_right, subst, ↓reduceIte,
                    decre, incre, ite_eq_right_iff,
                    var.injEq]
                  intro h
                  have : ¬(n + i + 1 + 1 ≤ k) := by omega
                  exact (this h).elim
          | inr hlt =>
              have hle : i ≤ k := by omega
              have hgt : n + i + 1 ≤ k := by omega
              have hlt : i ≤ k - 1 := by omega
              simp_all only [not_lt, sub_def, incre, ↓reduceIte,
                subst, Nat.add_right_cancel_iff, decre,
                Nat.add_le_add_iff_right,
                Nat.add_one_sub_one, var.injEq]
              exact by omega
  | abs t ih =>
      simp_all only [sub_def, incre, subst,
        ← incre_comm_zero, decre, abs.injEq]
      simpa only [Nat.add_assoc]
        using (ih (i := i + 1) (n := n) (u := incre 1 0 u))
  | app t₁ t₂ ih₁ ih₂ => simp only [incre, app_sub, ih₁, ih₂]

private lemma sub_comm_var {k n m : Nat} {u s : Term} :
    (var k)[n + m + 1 := incre 1 m u][m := s[n + m := u]] =
      (var k)[m := s][n + m := u] := by
  cases em (k = n + m + 1) with
  | inl hk =>
      have : ¬(n + m + 1 = m) := by omega
      have : m + 1 ≤ n + m + 1 := by omega
      simp_all only [sub_def, subst, ↓reduceIte,
        decre_incre, subst_zero_incre, decre,
        Nat.add_one_sub_one]
  | inr hk =>
      cases em (k = m) with
      | inl hkm =>
          have : ¬(n + m + 1 + 1 ≤ m) := by omega
          simp_all only [sub_def, subst, ↓reduceIte,
            decre, decre_incre]
      | inr hkm =>
          have : ¬(k - 1 = n + m) := by omega
          cases em (n + m + 1 + 1 ≤ k) with
          | inl hlt =>
              have : ¬(k - 1 = m) := by omega
              have : m + 1 ≤ k := by omega
              have : m + 1 ≤ k - 1 := by omega
              simp_all only [sub_def, subst, ↓reduceIte, decre,
                left_eq_ite_iff, var.injEq]
              exact by omega
          | inr hlt =>
              cases em (m + 1 ≤ k) with
              | inl hlt =>
                  simp_all only [not_le, sub_def, subst,
                    ↓reduceIte, decre, ite_eq_right,
                    right_eq_ite_iff, var.injEq]
                  intro h
                  have nh : ¬(n + m < k - 1) := by omega
                  exact (nh h).elim
              | inr hlt =>
                  have hneq : ¬(k = n + m) := by omega
                  have hnlt : ¬(m < k) := by omega
                  simp_all only [sub_def, subst, not_lt, subst,
                    ↓reduceIte, decre, right_eq_ite_iff,
                    var.injEq]
                  intro h
                  have nh : ¬(n + m < k) := by omega
                  exact (nh h).elim

theorem sub_comm {t : Term} {n m : Nat} {s u : Term} :
    t[n + m + 1 := incre 1 m u][m := s[n + m := u]] =
      t[m := s][n + m := u] := by
  induction t generalizing n m s u with
  | var k => exact sub_comm_var
  | abs t' ih =>
      have lift (k : Nat) :
          incre 1 0 (s[k := u]) = (incre 1 0 s)[k + 1 := incre 1 0 u] := by
        simpa only [Nat.add_zero] using
          (sub_lift_zero (t := s) (n := k) (u := u) (i := 0)).symm
      simpa only [abs_sub_zero, lift, ← incre_comm_zero, Nat.add_assoc, abs.injEq] using
        (ih (n := n) (m := m + 1) (u := incre 1 0 u) (s := incre 1 0 s))
  | app t₁ t₂ ih₁ ih₂ => simp only [app_sub, ih₁, ih₂]

theorem sub_sub_incre {t : Term} {n k : Nat} {u s : Term} :
    t[n + 1 := incre (1 + k) 0 u][0 := s[n := incre k 0 u]] =
      t[0 := s][n := incre k 0 u] := by
  simpa only [incre_same_bound_elim, Nat.add_zero] using
    (sub_comm (t := t) (u := incre k 0 u) (s := s) (n := n) (m := 0))

end Term

end Cslib.LambdaCalculus.Unscoped.Untyped
