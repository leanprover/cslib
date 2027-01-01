/-
Copyright (c) 2025 Fabrizio Montesi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Montesi, Xueying Qin
-/

module

public import Cslib.Init

/-! # Finite functions

Given types `α` and `β` and a default value `d : β`, a `FinFun α β d` is a function from `α` to
`β` where only a finite number of elements in `α` are mapped to values other than `d`.
When `β` has a `Zero` element, `α →₀ β` stands for `FinFun α β 0`.
-/

@[expose] public section

namespace Cslib

/-- A `FinFun` is a function `fn` with a finite `support`, the elements that `fn` does not map to
the default value `d`.

This is similar to `Finsupp` in Mathlib, whose default value is `0`, but definitions are
computable. -/
structure FinFun (α β : Type*) (d : β) where
  /-- The underlying function. -/
  fn : α → β
  /-- The finite support of the function. -/
  support : Finset α
  /-- Proof that `support` is the support of the underlying function. -/
  mem_support_fn {a : α} : a ∈ support ↔ fn a ≠ d

attribute [scoped grind =] FinFun.mem_support_fn
scoped grind_pattern FinFun.mem_support_fn => self.fn a

namespace FinFun

/-- Finite functions whose default value is `0`. -/
scoped notation:25 (priority := high) α:26 " →₀ " β:25 => FinFun α β 0

variable {α β : Type*}

/-- Constructs a `FinFun` by restricting a function to a given support, filtering out all elements
of the support that are mapped to the default value `d`, which is `0` when omitted. -/
@[scoped grind .]
def fromFun [DecidableEq α] (fn : α → β) (support : Finset α) (d : β := by exact 0)
    [∀ b : β, Decidable (b = d)] : FinFun α β d where
  fn := (fun a => if a ∈ support then fn a else d)
  support := support.filter (fn · ≠ d)
  mem_support_fn := by grind

@[inherit_doc]
scoped notation f:25 "↾₀" support:51 => FinFun.fromFun f support 0

variable {d : β}

instance instFunLike : FunLike (FinFun α β d) α β where
  coe f := f.fn
  coe_injective := by
    rintro ⟨_, _⟩ ⟨_, _⟩
    simp_all [Finset.ext_iff]

@[scoped grind =]
theorem coe_fn {f : FinFun α β d} : (f : α → β) = f.fn := by simp [DFunLike.coe]

@[scoped grind =]
theorem coe_eq_fn {f : FinFun α β d} : f a = f.fn a := by
  simp [DFunLike.coe]

/-- Extensional equality for `FinFun`. -/
@[scoped grind ←=]
theorem ext {f g : FinFun α β d} (h : ∀ (a : α), f a = g a) : f = g :=
  DFunLike.ext (f := f) (g := g) h

@[scoped grind =]
theorem mem_support_iff {f : FinFun α β d} : a ∈ f.support ↔ f a ≠ d := by
  grind

scoped grind_pattern mem_support_iff => f a

@[scoped grind =]
theorem notMem_support_iff {f : FinFun α β d} : a ∉ f.support ↔ f a = d := by
  grind

scoped grind_pattern notMem_support_iff => f a

@[deprecated (since := "2026-12-10")] alias mem_support_not_zero := mem_support_iff

@[deprecated (since := "2026-12-10")] alias not_mem_support_zero := notMem_support_iff

/-- If two `FinFun`s are equal, their underlying functions and supports are equal. -/
@[scoped grind .]
theorem eq_fields_eq {f g : FinFun α β d} : f = g → f.fn = g.fn ∧ f.support = g.support :=
  by grind

/-- If two functions are equal, two `FinFun`s respectively using them as underlying functions
are equal. -/
@[scoped grind .]
theorem fn_eq_eq {f g : FinFun α β d} (h : f.fn = g.fn) : f = g :=
  ext (congrFun h)

@[scoped grind =>]
theorem congrFinFun {f g : FinFun α β d} (h : f = g) (a : α) : f a = g a := by grind

@[scoped grind =]
theorem fromFun_eq [DecidableEq α] [∀ b : β, Decidable (b = d)]
    (f : α → β) (support : Finset α) (h : ∀ a, a ∉ support → f a = d) :
    ⇑(fromFun f support d) = f := by grind

@[scoped grind =]
theorem fromFun_fn [DecidableEq α] [∀ b : β, Decidable (b = d)]
    (f : α → β) (support : Finset α) :
    (fromFun f support d).fn = (fun a => if a ∈ support then f a else d) := by
  grind

@[scoped grind =]
theorem fromFun_support [DecidableEq α] [∀ b : β, Decidable (b = d)]
    (f : α → β) (support : Finset α) :
    (fromFun f support d).support = support.filter (f · ≠ d) := by
  grind

/-- Restricting a function twice to the same support is idempotent. -/
@[scoped grind =]
theorem fromFun_idem [DecidableEq α] [∀ b : β, Decidable (b = d)] {f : α → β}
    {support : Finset α} :
    fromFun (fromFun f support d) support d = fromFun f support d := by grind

/-- Restricting a `FinFun` to its own support is the identity. -/
@[scoped grind =]
theorem coe_fromFun_id [DecidableEq α] [∀ b : β, Decidable (b = d)] {f : FinFun α β d} :
    fromFun f f.support d = f := by grind

/-- Restricting a function twice to two supports is equal to restricting to their intersection. -/
@[scoped grind =]
theorem fromFun_inter [DecidableEq α] [∀ b : β, Decidable (b = d)] {f : α → β}
    {support1 support2 : Finset α} :
    fromFun (fromFun f support1 d) support2 d = fromFun f (support1 ∩ support2) d := by grind

/-- Restricting a function is commutative. -/
@[scoped grind =]
theorem fromFun_comm [DecidableEq α] [∀ b : β, Decidable (b = d)] {f : α → β}
    {support1 support2 : Finset α} :
    fromFun (fromFun f support1 d) support2 d = fromFun (fromFun f support2 d) support1 d := by
  grind only [= coe_eq_fn, = fromFun_fn, ←= ext]

/-- Decidable equality -/
instance instDecidableEq [DecidableEq α] [DecidableEq β] : DecidableEq (FinFun α β d) :=
  fun f g =>
    if h : ∀ a ∈ f.support ∪ g.support, f a = g a then
      isTrue <| ext fun a => by grind
    else
      isFalse <| by grind

section Empty

/-- The empty finite function, which maps every element to the default value. -/
instance instEmptyCollection : EmptyCollection (FinFun α β d) where
  emptyCollection := { fn := fun _ => d, support := ∅, mem_support_fn := by simp }

instance instInhabited : Inhabited (FinFun α β d) := ⟨∅⟩

@[simp]
theorem coe_empty : ⇑(∅ : FinFun α β d) = fun _ => d := rfl

@[scoped grind =, simp]
theorem empty_apply (a : α) : (∅ : FinFun α β d) a = d := rfl

@[scoped grind =, simp]
theorem support_empty : (∅ : FinFun α β d).support = ∅ := rfl

@[simp]
theorem support_eq_empty {f : FinFun α β d} : f.support = ∅ ↔ f = ∅ := by
  refine ⟨fun h => ext fun a => ?_, fun h => h ▸ support_empty⟩
  rw [empty_apply, ← notMem_support_iff, h]
  exact Finset.notMem_empty a

end Empty

end FinFun

end Cslib
