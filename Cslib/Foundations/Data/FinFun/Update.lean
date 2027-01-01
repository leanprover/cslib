/-
Copyright (c) 2026 Fabrizio Montesi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Montesi
-/

module

public import Cslib.Foundations.Data.FinFun.Basic

/-! # Update for finite functions

This module defines the update operation for finite functions, that is, the equivalent of
`Function.update` for `FinFun`.
-/

@[expose] public section

namespace Cslib.FinFun

variable {α β : Type*} {d : β} [DecidableEq α] [∀ b : β, Decidable (b = d)]

set_option linter.tacticAnalysis.verifyGrindOnly false in
/-- `FinFun` equivalent of `Function.update`. -/
def update (f : FinFun α β d) (a : α) (b : β) : FinFun α β d where
  fn := Function.update f.fn a b
  support := if b = d then f.support \ {a} else f.support ∪ {a}
  mem_support_fn := by
    by_cases b = d
    · grind only [= Finset.mem_sdiff, = Finset.mem_singleton, = Function.update, = mem_support_fn]
    · grind

/-- `FinFun.update` is consistent with `Function.update`. -/
@[scoped grind =, simp]
theorem update_coe (f : FinFun α β d) : (f.update a b : α → β) = Function.update f a b := by
  grind [update]

/-- Conditional characterisation of the functional interface of `FinFun.update`. -/
@[scoped grind =]
theorem update_apply (f : FinFun α β d) : ((f.update a' b) a) = if a = a' then b else f a := by
  simp [Function.update_apply]

/-- Conditional characterisation of the support of an updated `FinFun`. -/
@[scoped grind =]
theorem update_support (f : FinFun α β d) :
    (f.update a b).support = if b = d then f.support \ {a} else f.support ∪ {a} := by simp [update]

/-- Updating a finite function on the same key is the same as doing the last update. -/
@[scoped grind =, simp]
theorem update_idem (f : FinFun α β d) : (f.update a b).update a b' = f.update a b' := by grind

/-- Updates on different keys commute. -/
@[scoped grind =]
theorem update_comm (f : FinFun α β d) (h : a ≠ a') :
    (f.update a b).update a' b' = (f.update a' b').update a b := by
  grind only [←= ext, = update_apply]

/-- Updates that do not change mappings are redundant. -/
@[scoped grind =]
theorem update_self (f : FinFun α β d) : (f.update a (f a)) = f := by grind

/-- Updating a function never grows its support more than adding the key. -/
@[scoped grind .]
theorem update_support_subseteq (f : FinFun α β d) :
    (f.update a b).support ⊆ f.support ∪ {a} := by grind

end Cslib.FinFun
