/-
Copyright (c) 2025 Fabrizio Montesi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Montesi, Haoxuan Yin
-/

import Cslib.Languages.LambdaCalculus.Named.Untyped.Basic
import Cslib.Languages.LambdaCalculus.Named.Untyped.Rename
import Cslib.Languages.LambdaCalculus.Named.Untyped.AlphaEquiv

/-! # λ-calculus

Tests for the named untyped λ-calculus.

-/

namespace CslibTests

open Cslib Cslib.LambdaCalculus.Named.Untyped Cslib.LambdaCalculus.Named.Untyped.Term

def x := 0
def y := 1
def z := 2
def w := 3

def lambdaId := abs x (var x)

example : (abs x (var x)) =α (abs y (var y)) := by
  have h : (abs y (var y)) = (abs y ((var x).rename x y)) := by grind [rename]
  rw [h]
  apply AlphaEquiv.abs_rename
  simp only [vars]
  decide

example : (abs y (var x)).subst x (app (var y) (var z)) = (abs w (app (var y) (var z))) := by
  simp only [rename, subst, fv, vars]
  decide

-- section 5.3.4 of TAPL
example : (abs y (app (var x) (var y))).subst x (app (var y) (var z)) =
    (abs w (app (app (var y) (var z)) (var w))) := by
  simp only [subst, vars, rename]
  decide

example : (abs x (abs y (app (var x) (var y)))) =α (abs y (abs x (app (var y) (var x)))) := by
  apply AlphaEquiv.abs (y := z)
  · simp only [vars]
    decide
  simp only [rename]
  apply AlphaEquiv.abs (y := w)
  · simp only [vars]
    decide
  simp only [rename]
  apply AlphaEquiv.refl

-- Proposition 4.3 of [Crole2012]: the side condition of the rule `pi` cannot be weakened to
-- "the new atom differs from the two binders" (`AlphaEquivP2`), nor dropped (`AlphaEquivP3`).
-- In both counterexamples the weakened rule relates two abstractions with different free atoms.

/-- `∼²p` from Proposition 4.3 [Crole2012]: `=α` with the side condition of the rule `pi`
weakened to "the new atom differs from the two binders". -/
private inductive AlphaEquivP2 : Term ℕ → Term ℕ → Prop where
  | var {x : ℕ} : AlphaEquivP2 (var x) (var x)
  | abs {y x1 x2 : ℕ} {m1 m2} :
    y ∉ ({x1, x2} : Finset ℕ) →
    AlphaEquivP2 (m1.swap x1 y) (m2.swap x2 y) →
    AlphaEquivP2 (abs x1 m1) (abs x2 m2)
  | app {m1 n1 m2 n2} :
    AlphaEquivP2 m1 n1 → AlphaEquivP2 m2 n2 → AlphaEquivP2 (app m1 m2) (app n1 n2)

/-- `∼³p` from Proposition 4.3 [Crole2012]: `=α` with no side condition on the new atom. -/
private inductive AlphaEquivP3 : Term ℕ → Term ℕ → Prop where
  | var {x : ℕ} : AlphaEquivP3 (var x) (var x)
  | abs {y x1 x2 : ℕ} {m1 m2} :
    AlphaEquivP3 (m1.swap x1 y) (m2.swap x2 y) →
    AlphaEquivP3 (abs x1 m1) (abs x2 m2)
  | app {m1 n1 m2 n2} :
    AlphaEquivP3 m1 n1 → AlphaEquivP3 m2 n2 → AlphaEquivP3 (app m1 m2) (app n1 n2)

/-- `∼²p` is not `=α`: with witness `z`, which differs from both binders but occurs free on the
left, it relates `λx. x z` and `λy. y x`. -/
example : ¬ ∀ m n, AlphaEquivP2 m n ↔ m =α n := by
  intro h
  have hP2 : AlphaEquivP2 (abs x (app (var x) (var z))) (abs y (app (var y) (var x))) := by
    refine .abs (y := z) (by decide) ?_
    rw [show (app (var x) (var z)).swap x z = app (var z) (var x) by decide,
      show (app (var y) (var x)).swap y z = app (var z) (var x) by decide]
    exact .app .var .var
  have hfv := ((h _ _).mp hP2).same_fv
  simp only [fv] at hfv
  revert hfv
  decide

/-- `∼³p` is not `=α`: with witness `y`, the second binder, which occurs free on the left, it
relates `λx. y x` and `λy. x y`. -/
example : ¬ ∀ m n, AlphaEquivP3 m n ↔ m =α n := by
  intro h
  have hP3 : AlphaEquivP3 (abs x (app (var y) (var x))) (abs y (app (var x) (var y))) := by
    refine .abs (y := y) ?_
    rw [show (app (var y) (var x)).swap x y = app (var x) (var y) by decide,
      show (app (var x) (var y)).swap y y = app (var x) (var y) by decide]
    exact .app .var .var
  have hfv := ((h _ _).mp hP3).same_fv
  simp only [fv] at hfv
  revert hfv
  decide

end CslibTests
