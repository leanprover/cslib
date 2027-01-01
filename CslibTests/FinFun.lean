import Cslib.Foundations.Data.FinFun.Update

namespace CslibTests

open Cslib FinFun

/-! Finite functions with default value `0`. -/

section Zero

variable {α β : Type*} [Zero β] [DecidableEq α] [∀ b : β, Decidable (b = 0)]

/-- `fromFun` uses `0` as default value when it is omitted, also without an expected type. -/
example (f : α → β) (s : Finset α) : (fromFun f s).support = s.filter (f · ≠ 0) :=
  fromFun_support f s

example (f : α → β) (s : Finset α) : α →₀ β := fromFun f s

example (f : α → β) (s : Finset α) : (f ↾₀ s) = fromFun f s := rfl

example (f : α →₀ β) (a : α) : a ∉ f.support ↔ f a = 0 := notMem_support_iff

set_option linter.deprecated false in
example (f : α →₀ β) (a : α) : a ∈ f.support ↔ f a ≠ 0 := mem_support_not_zero

example (f : α →₀ β) (a : α) (b : β) (h : b ≠ 0) : a ∈ (f.update a b).support := by
  grind

end Zero

/-! Finite functions with another default value. -/

section Default

/-- Finite functions from `ℕ` to `Bool` with default value `true`. -/
abbrev BoolFinFun := FinFun ℕ Bool true

example : (∅ : BoolFinFun) 3 = true := by simp

example (f : BoolFinFun) : f.update 3 false 3 = false := by simp [update_apply]

example (f : BoolFinFun) (a : ℕ) : a ∉ f.support ↔ f a = true := notMem_support_iff

example : (fromFun (fun n => decide (n < 2)) {0, 1, 2} true).support = {2} := by decide

example (f : BoolFinFun) (h : f.support = ∅) : f = ∅ := support_eq_empty.mp h

example (f : BoolFinFun) (a : ℕ) (h : f a = false) : a ∈ f.support := by
  grind

end Default

end CslibTests
