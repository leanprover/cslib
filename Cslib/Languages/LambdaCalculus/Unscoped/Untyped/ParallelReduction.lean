/-
Copyright (c) 2026 zayn7lie. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Wang
-/
module

public import Cslib.Languages.LambdaCalculus.Unscoped.Untyped.BetaReduction

/-!
# Parallel β-reduction and complete developments

This file defines parallel β-reduction on de Bruijn lambda terms. Parallel reduction
contracts β-redexes across a term in a syntax-directed way, and it is the key technical
device used later to prove the Church–Rosser theorem.

The file also defines the complete development `Term.dev` of a term and proves that every
parallel reduct further reduces in parallel to this complete development.

## Main definitions

* `Par`: parallel β-reduction.
* `Term.dev`: the complete development of a term.

## Main lemmas

* `par_refl`: reflexivity of parallel reduction.
* `beta_subset_par`: every β-step is a parallel step.
* `par_subset_betaStar`: every parallel step induces a β-reduction sequence.
* `incre_par`: parallel reduction is preserved by shifting.
* `par_subst`: parallel reduction is preserved by substitution.
* `par_dev`: every term parallel-reduces to its complete development.
* `par_to_dev`: every parallel reduct of a term further parallel-reduces to the complete
  development of the original term.

These results provide the diamond argument used in the final Church–Rosser proof.
-/

@[expose] public section

namespace Cslib.LambdaCalculus.Unscoped.Untyped

open Term

/-- Parallel β-reduction (syntax-directed). -/
@[reduction_sys "∥"]
inductive Par : Term → Term → Prop
  /-- A variable reduces to itself. -/
  | var (n) : Par (var n) (var n)
  /-- Reduction under an abstraction. -/
  | abs {t t'} : Par t t' → Par (abs t) (abs t')
  /-- Function and argument of an application reduce at the same time. -/
  | app {t t' u u'} : Par t t' → Par u u' →
      Par (app t u) (app t' u')
  /-- Contraction of a redex after its body and its argument have reduced. -/
  | red {t t' s s'} : Par t t' → Par s s' →
      Par (app (abs t) s) t'[0 := s']

/-- Parallel reduction is reflexive. -/
@[simp] theorem par_refl {t} : t ⭢∥ t := by
  induction t with
  | var n => exact Par.var n
  | app t u iht ihu => exact Par.app iht ihu
  | abs t iht => exact Par.abs iht

/-- `Beta ⊆ Par`. -/
theorem beta_subset_par {a b} (h : a ⭢β b) : a ⭢∥ b := by
  induction h with
  | appL h ih => exact Par.app ih par_refl
  | appR h ih => exact Par.app par_refl ih
  | abs h ih => exact Par.abs ih
  | red t s => exact Par.red par_refl par_refl

/-- Simulation lemma: `Par ⊆ BetaStar`. -/
theorem par_subset_betaStar {a b} (h : a ⭢∥ b) :
    a ↠β b := by
  induction h with
  | var n => exact refl (var n)
  | app hpt hpu hbt hbu =>
      exact .trans
              (BetaStar.appL hbt) (BetaStar.appR hbu)
  | abs h ht => exact BetaStar.abs ht
  | red ht hs iht ihs =>
      exact .trans (BetaStar.appL (BetaStar.abs iht))
        (.tail (BetaStar.appR ihs) (Beta.red _ _))

/-- The increment of the term under de Bruijn does not change
  the property for parallel reduction. -/
theorem incre_par {a b i l} (h : a ⭢∥ b) :
    (incre i l a) ⭢∥ (incre i l b) := by
  induction h generalizing l with
  | var n => exact par_refl
  | abs ht ih => exact Par.abs ih
  | app ht hu iht ihu => exact Par.app iht ihu
  | red ht hs iht ihs =>
      have hsub {t s : Term} :
          (incre i (l + 1) t)[0 := incre i l s] =
            incre i l (t[0 := s]) := by
        simpa only [Nat.add_zero]
          using (incre_sub (i := i) (l := l) (n := 0)
            (t := t) (s := s))
      rw [← hsub]
      exact Par.red iht ihs

/-- Parallel reduction is preserved by substitution: if `t` reduces to `t'` and `u` to `u'`,
then substituting `u` (shifted by `k`) into `t` reduces to substituting `u'` into `t'`. -/
lemma par_subst {t t' u u'} (ht : t ⭢∥ t') (hu : u ⭢∥ u')
  (k : Nat) (n : Nat) :
    t[n := incre k 0 u] ⭢∥ t'[n := incre k 0 u'] := by
  induction ht generalizing k n with
  | var m =>
      obtain h | rfl | h := lt_trichotomy m n
      · simp only [var_sub_of_lt h, par_refl]
      · simp only [var_sub_self, incre_par hu]
      · simp only [var_sub_of_gt h, par_refl]
  | abs _ ih => simpa only [abs_sub, incre_incre] using Par.abs (ih (1 + k) (n + 1))
  | app _ _ ih₁ ih₂ => exact Par.app (ih₁ k n) (ih₂ k n)
  | red _ _ ih₁ ih₂ =>
      have hp := Par.red (ih₁ (1 + k) (n + 1)) (ih₂ k n)
      rw [sub_sub_incre] at hp
      simpa only [app_sub, abs_sub, incre_incre] using hp

/-- Complete development (maximal Par) for a term. -/
def Term.dev : Term → Term
  | var n => var n
  | abs t => abs (t.dev)
  | app (abs t) s => t.dev[0 := s.dev]
  | app t u => app t.dev u.dev

/-- Every term parallel-reduces to its complete development. -/
theorem par_dev (t : Term) : t ⭢∥ t.dev := by
  fun_induction dev t with
  | case1 n => exact Par.var n
  | case2 t ih => exact Par.abs ih
  | case3 t s iht ihs => exact Par.red iht ihs
  | case4 t u _ iht ihu => exact Par.app iht ihu

/-- Every parallel reduct of `t` further parallel-reduces to the complete development of `t`. -/
theorem par_to_dev {t u} (h : t ⭢∥ u) : u ⭢∥ (t.dev) := by
  induction h with
  | var n => exact Par.var n
  | abs _ ih => exact Par.abs ih
  | app ht _ iht ihs =>
      cases ht with
      | abs ht' => cases iht with
        | abs ih' => exact Par.red ih' ihs
      | _ => exact Par.app iht ihs
  | red _ _ iht ihs => simpa only [dev, incre_zero] using par_subst iht ihs 0 0

end Cslib.LambdaCalculus.Unscoped.Untyped
