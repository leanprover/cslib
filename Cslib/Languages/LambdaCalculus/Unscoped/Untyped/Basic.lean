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

* `Term`: the type of lambda terms.
* `Term.incre`: lifting (shifting) of free variables above a cutoff.
* `Term.subst`: raw substitution at a de Bruijn index.
* `Term.decre`: lowering of free variables above a cutoff.
* `Term.sub`: the substitution operation implementing β-contraction.

## Main lemmas

* `Term.incre_zero`: incrementing by `0` is the identity.
* `Term.decre_incre`: lowering cancels a corresponding increment.
* `Term.var_sub_self`, `Term.var_sub_of_lt`, `Term.var_sub_of_gt`: basic computations for
  substitution on variables.
* `Term.sub_comm`: two substitutions commute (the substitution lemma).

## Notes

The definitions in this file are tailored to the later development of one-step β-reduction,
parallel reduction, and the Church–Rosser theorem.

The definition of `Term.sub` generalizes the substitution used in the β-reduction rule of
[Pierce2002, §6.3] from index `0` to an arbitrary index `n`. Nipkow [Nipkow2001] combines
substitution and index lowering in a single structural recursion.

## References

* [T. Nipkow, More Church-Rosser Proofs (in Isabelle/HOL)][Nipkow2001]
* [B. C. Pierce, Types and Programming Languages][Pierce2002]
-/

@[expose] public section

namespace Cslib.LambdaCalculus.Unscoped.Untyped

/-- Terms of the untyped lambda calculus, with variables as de Bruijn indices. -/
inductive Term : Type where
  /-- The variable with index `n`. Under `d` abstractions, it refers to the `n`-th enclosing
  abstraction counted from `0` for the innermost if `n < d`, and is free otherwise. -/
  | var : Nat → Term
  /-- Lambda abstraction. In its body, index `0` refers to this abstraction. -/
  | abs : Term → Term
  /-- Application of the first term to the second. -/
  | app : Term → Term → Term
deriving DecidableEq, Repr

namespace Term

/-- `incre i l t` adds `i` to every free variable `≥ l` of `t`. -/
def incre (i : Nat) (l : Nat) : Term → Term
  | var k => if l ≤ k then var (k + i) else var k
  | abs t => abs (incre i (l + 1) t)
  | app t u => app (incre i l t) (incre i l u)

/-- `subst j s t` substitutes `j` with term `s` in `t`. -/
def subst (j : Nat) (s : Term) : Term → Term
  | var k => if k = j then s else var k
  | abs t => abs (subst (j + 1) (incre 1 0 s) t)
  | app t u => app (subst j s t) (subst j s u)

/-- `decre i l t` subtracts `i` from every free variable `≥ l + i` of `t`. The bound `l + i`
fits its use in `sub`: after the variable `l` has been substituted away, `decre 1 l` closes
the gap it leaves. -/
def decre (i : Nat) (l : Nat) : Term → Term
  | var k => if l + i ≤ k then var (k - i) else var k
  | abs t => abs (decre i (l + 1) t)
  | app t u => app (decre i l t) (decre i l u)

/-- Substitute `s` for index `n` in `t` and close the gap left by the removed variable. -/
def sub (t : Term) (n : Nat) (s : Term) : Term :=
  decre 1 n (subst n (incre 1 n s) t)

instance : Cslib.HasSubstitution Term Nat Term where
  subst := sub

/-- Unfolds the substitution notation: increment `s`, substitute, then lower. -/
private lemma sub_def {t s : Term} {n : Nat} :
    t[n := s] = decre 1 n (subst n (incre 1 n s) t) := rfl

/-- Incrementing by `0` is the identity. -/
@[simp] theorem incre_zero {l t} : incre 0 l t = t := by
  induction t generalizing l with grind [incre]

/-- Lowering cancels an increment by one at the same cutoff. -/
@[simp] theorem decre_incre {l t} : decre 1 l (incre 1 l t) = t := by
  induction t generalizing l with grind [incre, decre]

/-- Substitution replaces the variable at the given index. -/
@[simp] theorem var_sub_self {n : Nat} {s : Term} : (var n)[n := s] = s := by
  grind [sub_def, subst, decre_incre]

/-- Variables below the substitution index are unchanged. -/
@[simp] theorem var_sub_of_lt {k n : Nat} {s : Term} (hk : k < n) :
    (var k)[n := s] = var k := by
  grind [sub_def, subst, decre]

/-- Variables above the substitution index decrementing by one. -/
@[simp] theorem var_sub_of_gt {k n : Nat} {s : Term} (hk : n < k) :
    (var k)[n := s] = var (k - 1) := by
  grind [sub_def, subst, decre]

/-- Two increments at the same cutoff add up. -/
@[simp] theorem incre_incre {i j n t} :
    incre i n (incre j n t) = incre (i + j) n t := by
  induction t generalizing i n with grind [incre]

/-- Increments at two cutoffs commute, with the higher cutoff adjusted by the first increment. -/
theorem incre_comm {i j k l t} :
    (incre j (k + l + i) (incre i l t)) = (incre i l (incre j (k + l) t)) := by
  induction t generalizing l with grind [incre]

/-- Incrementing by one at cutoff `0` commutes with incrementing by one at cutoff `n`, provided
the latter cutoff is adjusted to `n + 1`. -/
theorem incre_comm_zero {n s} :
    incre 1 (n + 1) (incre 1 0 s) = incre 1 0 (incre 1 n s) := by
  simpa only [Nat.add_zero] using (incre_comm (i := 1) (l := 0) (j := 1) (k := n) (t := s))

/-- Substitution under a lambda abstraction increments the substitution
index and lifts the substituting term to avoid variable capture. -/
@[simp] theorem abs_sub {t : Term} {n : Nat} {s : Term} :
    (abs t)[n := s] = abs (t[n + 1 := incre 1 0 s]) := by
  simp only [sub_def, subst, decre, incre_comm_zero]

/-- Substitution distributes over application. -/
@[simp] theorem app_sub {t u s : Term} {n : Nat} :
    (app t u)[n := s] = app (t[n := s]) (u[n := s]) := rfl

private lemma incre_sub_var {i l n k : Nat} {s : Term} :
    (incre i (l + n + 1) (var k))[n := incre i (l + n) s] =
      incre i (l + n) ((var k)[n := s]) := by
  grind [sub_def, incre, subst, decre, decre_incre]

/-- Incrementing commutes with substitution when the cutoff accounts for the removed variable. -/
theorem incre_sub {i l n : Nat} {t s : Term} :
    (incre i (l + n + 1) t)[n := incre i (l + n) s] = incre i (l + n) (t[n := s]) := by
  induction t generalizing n s with
  | var k => exact incre_sub_var
  | abs t' ih =>
      simp_all only [sub_def, ← incre_comm, incre, subst, ← incre_comm_zero, decre, abs.injEq]
      simpa only [Nat.add_assoc] using ih (n := n + 1) (s := incre 1 0 s)
  | app t₁ t₂ ih₁ ih₂ => simp only [incre, app_sub, ih₁, ih₂]

private lemma subst_incre {n t u} : subst n t (incre 1 n u) = incre 1 n u := by
  induction u generalizing n t with grind [incre, subst]

/-- Incrementing by one at cutoff `i` commutes with substitution at or above `i`,
provided the substitution index is incremented accordingly. -/
theorem sub_incre {i : Nat} {t : Term} {n : Nat} {u : Term} :
    (incre 1 i t)[n + i + 1 := incre 1 i u] = incre 1 i (t[n + i := u]) := by
  induction t generalizing n u i with
  | var k => grind [sub_def, incre, subst, decre, decre_incre]
  | abs t ih =>
      simp_all only [sub_def, incre, subst, ← incre_comm_zero, decre, abs.injEq]
      simpa only [Nat.add_assoc] using ih (i := i + 1) (n := n) (u := incre 1 0 u)
  | app t₁ t₂ ih₁ ih₂ => simp only [incre, app_sub, ih₁, ih₂]

private lemma sub_comm_var {k n m : Nat} {u s : Term} :
    (var k)[n + m + 1 := incre 1 m u][m := s[n + m := u]] = (var k)[m := s][n + m := u] := by
  grind [sub_def, subst, decre, decre_incre, subst_incre]

/-- Two substitutions commute after adjusting the indices and the substituted terms.
Substitution composition lemma for de Bruijn indices. -/
theorem sub_comm {t : Term} {n m : Nat} {s u : Term} :
    t[n + m + 1 := incre 1 m u][m := s[n + m := u]] = t[m := s][n + m := u] := by
  induction t generalizing n m s u with
  | var k => exact sub_comm_var
  | abs t' ih =>
      have incre_on_incre (k : Nat) :
          incre 1 0 (s[k := u]) = (incre 1 0 s)[k + 1 := incre 1 0 u] := by
        simpa only [Nat.add_zero] using (sub_incre (t := s) (n := k) (u := u) (i := 0)).symm
      simpa only [abs_sub, incre_on_incre, ← incre_comm_zero, Nat.add_assoc, abs.injEq] using
        (ih (n := n) (m := m + 1) (u := incre 1 0 u) (s := incre 1 0 s))
  | app t₁ t₂ ih₁ ih₂ => simp only [app_sub, ih₁, ih₂]

/-- Specialization of `sub_comm` to substitution at index `0` with a lifted term
as the other substituent. -/
theorem sub_sub_incre {t : Term} {n k : Nat} {u s : Term} :
    t[n + 1 := incre (1 + k) 0 u][0 := s[n := incre k 0 u]] = t[0 := s][n := incre k 0 u] := by
  simpa only [incre_incre, Nat.add_zero] using
    (sub_comm (t := t) (u := incre k 0 u) (s := s) (n := n) (m := 0))

end Term

end Cslib.LambdaCalculus.Unscoped.Untyped
