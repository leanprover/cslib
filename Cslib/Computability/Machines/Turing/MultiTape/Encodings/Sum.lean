/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module

public import Cslib.Computability.Machines.Turing.MultiTape.Combinators.AlmostConstant
public import Cslib.Computability.Machines.Turing.MultiTape.Combinators.Id
public import Cslib.Computability.Machines.Turing.MultiTape.Encodings.Basic
public import Cslib.Computability.Machines.Turing.MultiTape.Encodings.HeadCases

/-!
# Complexity of sums and options

The accessors of the sum and option encodings `Cslib.Encoding.encSum` and
`Cslib.Encoding.encOption` only inspect or change the tag bit of a code word. They are computable
in linear time and zero space, independently of the encodings of the components. The constructors
prepend a tag bit to the output of a machine computing the component. The sum accessors and
`Option.getD` can also be applied to computed outputs using their `ComputableInTimeAndSpace` lemmas.

## Main results

* `Turing.MultiTapeTM.ComputableInTimeAndSpace.sum_inl`,
  `Turing.MultiTapeTM.ComputableInTimeAndSpace.sum_inr`,
  `Turing.MultiTapeTM.ComputableInTimeAndSpace.option_some`: the constructors, applied to a
  computable function.
* `Turing.MultiTapeTM.computableInTimeAndSpace_sum_isLeft`,
  `Turing.MultiTapeTM.computableInTimeAndSpace_sum_isRight`,
  `Turing.MultiTapeTM.computableInTimeAndSpace_option_isSome`,
  `Turing.MultiTapeTM.computableInTimeAndSpace_option_isNone`: the tests.
* `Turing.MultiTapeTM.computableInTimeAndSpace_sum_swap`: swapping the components of a sum.
* `Turing.MultiTapeTM.computableInTimeAndSpace_sum_getLeft?`,
  `Turing.MultiTapeTM.computableInTimeAndSpace_sum_getRight?`,
  `Turing.MultiTapeTM.computableInTimeAndSpace_option_getD`: the partial accessors.
-/

public section

namespace Turing.MultiTapeTM

open Cslib.Encoding

variable {α β γ : Type*} {enc₁ : α ↪ List Bool} {enc₂ : β ↪ List Bool}
  {encIn : γ ↪ List Bool} {t s : γ → ℕ}

/-! ### Constructors -/

/-- `Sum.inl` of a computable function prepends the left tag to its output, in time at
most `2 * t + 1` and the same space. -/
theorem ComputableInTimeAndSpace.sum_inl {f : γ → α}
    (h : ComputableInTimeAndSpace f encIn enc₁ t s) :
    ComputableInTimeAndSpace (fun x => (Sum.inl (f x) : α ⊕ β)) encIn (encSum enc₁ enc₂)
      (fun x => 2 * t x + 1) s :=
  h.cons false fun _ => rfl

/-- `Sum.inr` of a computable function prepends the right tag to its output, in time at
most `2 * t + 1` and the same space. -/
theorem ComputableInTimeAndSpace.sum_inr {f : γ → β}
    (h : ComputableInTimeAndSpace f encIn enc₂ t s) :
    ComputableInTimeAndSpace (fun x => (Sum.inr (f x) : α ⊕ β)) encIn (encSum enc₁ enc₂)
      (fun x => 2 * t x + 1) s :=
  h.cons true fun _ => rfl

/-- `some` of a computable function prepends the presence tag to its output, in time at most
`2 * t + 1` and the same space. -/
theorem ComputableInTimeAndSpace.option_some {f : γ → α}
    (h : ComputableInTimeAndSpace f encIn enc₁ t s) :
    ComputableInTimeAndSpace (fun x => some (f x)) encIn (encOption enc₁)
      (fun x => 2 * t x + 1) s :=
  h.cons true fun _ => rfl

/-! ### Sums -/

/-- Applying `Sum.isLeft` to a computable sum adds at most one step and uses the same space. -/
theorem ComputableInTimeAndSpace.sum_isLeft {f : γ → α ⊕ β}
    (h : ComputableInTimeAndSpace f encIn (encSum enc₁ enc₂) t s) :
    ComputableInTimeAndSpace (fun x => (f x).isLeft) encIn encBool (fun x => t x + 1) s :=
  h.headCases_add [] (fun b => [!b]) (fun _ => false) (l := 1) (by simp) (by simp)
    (fun x => by cases f x <;> simp)

/-- `Sum.isLeft` is computable in linear time and zero space. -/
theorem computableInTimeAndSpace_sum_isLeft :
    ComputableInTimeAndSpaceOfLength (Sum.isLeft : α ⊕ β → Bool) (encSum enc₁ enc₂)
      encBool (· + 2) 0 :=
  computableInTimeAndSpace_id.sum_isLeft

/-- Applying `Sum.isRight` to a computable sum adds at most one step and uses the same space. -/
theorem ComputableInTimeAndSpace.sum_isRight {f : γ → α ⊕ β}
    (h : ComputableInTimeAndSpace f encIn (encSum enc₁ enc₂) t s) :
    ComputableInTimeAndSpace (fun x => (f x).isRight) encIn encBool (fun x => t x + 1) s :=
  h.headCases_add [] (fun b => [b]) (fun _ => false) (l := 1) (by simp) (by simp)
    (fun x => by cases f x <;> simp)

/-- `Sum.isRight` is computable in linear time and zero space. -/
theorem computableInTimeAndSpace_sum_isRight :
    ComputableInTimeAndSpaceOfLength (Sum.isRight : α ⊕ β → Bool) (encSum enc₁ enc₂)
      encBool (· + 2) 0 :=
  computableInTimeAndSpace_id.sum_isRight

/-- Applying `Sum.swap` to a computable sum preserves both bounds. -/
theorem ComputableInTimeAndSpace.sum_swap {f : γ → α ⊕ β}
    (h : ComputableInTimeAndSpace f encIn (encSum enc₁ enc₂) t s) :
    ComputableInTimeAndSpace (fun x => (f x).swap) encIn (encSum enc₂ enc₁) t s :=
  h.headCases_add [] (fun b => [!b]) (fun _ => true) (l := 0) (by simp) (by simp)
    (fun x => by cases f x <;> simp)

/-- `Sum.swap` is computable in linear time and zero space. -/
theorem computableInTimeAndSpace_sum_swap :
    ComputableInTimeAndSpaceOfLength (Sum.swap : α ⊕ β → β ⊕ α) (encSum enc₁ enc₂)
      (encSum enc₂ enc₁) (· + 1) 0 :=
  computableInTimeAndSpace_id.sum_swap

/-- Applying `Sum.getLeft?` to a computable sum adds at most one step and uses the same space. -/
theorem ComputableInTimeAndSpace.sum_getLeft? {f : γ → α ⊕ β}
    (h : ComputableInTimeAndSpace f encIn (encSum enc₁ enc₂) t s) :
    ComputableInTimeAndSpace (fun x => (f x).getLeft?) encIn (encOption enc₁)
      (fun x => t x + 1) s :=
  h.headCases_add [] (fun b => [!b]) (! ·) (l := 1) (by simp) (by simp)
    (fun x => by cases f x <;> simp)

/-- `Sum.getLeft?` is computable in linear time and zero space. -/
theorem computableInTimeAndSpace_sum_getLeft? :
    ComputableInTimeAndSpaceOfLength (Sum.getLeft? : α ⊕ β → Option α) (encSum enc₁ enc₂)
      (encOption enc₁) (· + 2) 0 :=
  computableInTimeAndSpace_id.sum_getLeft?

/-- Applying `Sum.getRight?` to a computable sum adds at most one step and uses the same space. -/
theorem ComputableInTimeAndSpace.sum_getRight? {f : γ → α ⊕ β}
    (h : ComputableInTimeAndSpace f encIn (encSum enc₁ enc₂) t s) :
    ComputableInTimeAndSpace (fun x => (f x).getRight?) encIn (encOption enc₂)
      (fun x => t x + 1) s :=
  h.headCases_add [] (fun b => [b]) id (l := 1) (by simp) (by simp)
    (fun x => by cases f x <;> simp)

/-- `Sum.getRight?` is computable in linear time and zero space. -/
theorem computableInTimeAndSpace_sum_getRight? :
    ComputableInTimeAndSpaceOfLength (Sum.getRight? : α ⊕ β → Option β) (encSum enc₁ enc₂)
      (encOption enc₂) (· + 2) 0 :=
  computableInTimeAndSpace_id.sum_getRight?

/-! ### Options -/

/-- `Option.isSome` is computable in constant time and zero space, since it is constant except on
`none`. -/
theorem computableInTimeAndSpace_option_isSome :
    ComputableInTimeAndSpaceOfLength (Option.isSome : Option α → Bool) (encOption enc₁) encBool
      (fun _ => 5) 0 :=
  (computableInTimeAndSpace_almostConstTime Option.isSome {none} [true]
    fun o ho => by cases o <;> simp_all).mono (fun _ => by simp [almostConstTime]) fun _ => le_rfl

/-- `Option.isNone` is computable in constant time and zero space, since it is constant except on
`none`. -/
theorem computableInTimeAndSpace_option_isNone :
    ComputableInTimeAndSpaceOfLength (Option.isNone : Option α → Bool) (encOption enc₁) encBool
      (fun _ => 5) 0 :=
  (computableInTimeAndSpace_almostConstTime Option.isNone {none} [false]
    fun o ho => by cases o <;> simp_all).mono (fun _ => by simp [almostConstTime]) fun _ => le_rfl

/-- Applying `Option.getD` to a computable option adds at most the length of the code of the
default `d` to the time bound and uses the same space. -/
theorem ComputableInTimeAndSpace.option_getD {f : γ → Option α}
    (h : ComputableInTimeAndSpace f encIn (encOption enc₁) t s) (d : α) :
    ComputableInTimeAndSpace (fun x => (f x).getD d) encIn enc₁
      (fun x => t x + (enc₁ d).length) s :=
  h.headCases_add [] (fun b => if b then [] else enc₁ d) id (l := (enc₁ d).length)
    (by intro b; cases b <;> simp) (by simp) (fun x => by cases f x <;> simp)

/-- `Option.getD` with a fixed default `d` is computable in linear time and zero space. -/
theorem computableInTimeAndSpace_option_getD (d : α) :
    ComputableInTimeAndSpaceOfLength (Option.getD · d : Option α → α) (encOption enc₁) enc₁
      (· + 1 + (enc₁ d).length) 0 :=
  computableInTimeAndSpace_id.option_getD d

end Turing.MultiTapeTM
