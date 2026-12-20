/-
Copyright (c) 2026 Luis Henrique Costa Neto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luis Henrique Costa Neto
-/

module

public import Cslib.Init
public import Mathlib.Data.Nat.Basic
public import Mathlib.Order.Basic

/-!
# Place/Transition Nets (P/T Nets)

This file defines Place/Transition Nets (P/T Nets), a classical model of
concurrent and distributed computation introduced by Carl Adam Petri.

## Main definitions

- `Marking P` is the type of markings of a P/T net with places of type `P`,
  representing a distribution of tokens across places as a function `P → ℕ`.
- `WeightedNet P T` is a P/T net with places of type `P` and transitions of type `T`,
  described by pre- and post-condition weight functions.
- `WeightedNet.Enabled N M t` states that transition `t` is enabled in marking `M` under net `N`.
- `WeightedNet.firingResult N M t` is the marking obtained by firing transition `t` from `M`
  in `N`.
- `WeightedNet.Fires N M t M'` states that `t` is enabled in `M` and firing it yields `M'`.

## References

* [T. Murata, *Petri Nets: Properties, Analysis and Applications*][Murata1989]
-/

@[expose] public section

namespace Cslib.PetriNet

universe u v

/-- A marking of a P/T net with places of type `P` is a distribution of tokens,
represented as a function assigning a natural number (token count) to each place. -/
abbrev Marking (P : Type u) := P → ℕ

/-- A Place/Transition Net (P/T Net) with places `P` and transitions `T` consists of
pre- and post-condition weight functions specifying how many tokens each transition
consumes from and produces in each place. -/
@[ext]
structure WeightedNet (P : Type u) (T : Type v) where
  /-- Pre-condition weights: number of tokens consumed from each place per transition. -/
  pre : P → T → ℕ
  /-- Post-condition weights: number of tokens produced in each place per transition. -/
  post : P → T → ℕ

namespace WeightedNet

variable {P : Type u} {T : Type v} (N : WeightedNet P T)

/-- Transition `t` is enabled in marking `M` if every place holds at least as many
tokens as required by the pre-condition weight. -/
def Enabled (M : Marking P) (t : T) : Prop :=
  ∀ p, N.pre p t ≤ M p

instance [Fintype P] (M : Marking P) (t : T) : Decidable (N.Enabled M t) :=
  inferInstanceAs (Decidable (∀ p, N.pre p t ≤ M p))

/-- Firing transition `t` in marking `M` produces a new marking by consuming
`N.pre p t` tokens and producing `N.post p t` tokens at each place `p`.

Note: natural number subtraction is used; enabledness (`Enabled`) ensures `M p ≥ N.pre p t`,
guaranteeing no underflow at enabled transitions. -/
def firingResult (M : Marking P) (t : T) : Marking P :=
  fun p => M p - N.pre p t + N.post p t

/-! ## Lemmas -/

/-- Unfolds `firingResult` at a single place. -/
@[simp]
theorem firingResult_apply (M : Marking P) (t : T) (p : P) :
    N.firingResult M t p = M p - N.pre p t + N.post p t := rfl

/-- Unfolds `Enabled` as token sufficiency at each place. -/
theorem enabled_iff (M : Marking P) (t : T) :
    N.Enabled M t ↔ ∀ p, N.pre p t ≤ M p := Iff.rfl

/-- When `t` is enabled, the pre-condition is satisfied at every individual place. -/
theorem Enabled.pre_le {N : WeightedNet P T} {M : Marking P} {t : T}
    (h : N.Enabled M t) (p : P) :
    N.pre p t ≤ M p := h p

/-- Enabledness is monotone: adding tokens to a marking preserves enabledness. -/
theorem Enabled.mono {N : WeightedNet P T} {M M' : Marking P} {t : T}
    (h : N.Enabled M t) (hle : M ≤ M') : N.Enabled M' t :=
  fun p => Nat.le_trans (h p) (hle p)

/-- A transition whose pre-condition is zero everywhere is always enabled. -/
theorem enabled_of_pre_zero {t : T} (h : ∀ p, N.pre p t = 0) (M : Marking P) :
    N.Enabled M t :=
  fun p => by simp [h p]

/-- When `t` is enabled, the number of tokens at `p` after firing satisfies
`(N.firingResult M t) p + N.pre p t = M p + N.post p t`. -/
theorem fire_token_balance {M : Marking P} {t : T}
    (h : N.Enabled M t) (p : P) :
    N.firingResult M t p + N.pre p t = M p + N.post p t := by
  simp only [firingResult_apply]
  have hp := h p
  omega

/-- `N.Fires M t M'` holds if `t` is enabled in `M` and firing it yields `M'`. -/
def Fires (M : Marking P) (t : T) (M' : Marking P) : Prop :=
  N.Enabled M t ∧ ∀ p, M' p = N.firingResult M t p

/-- The target of a firing is `firingResult`. -/
theorem Fires.eq_firingResult {N : WeightedNet P T} {M M' : Marking P} {t : T}
    (h : N.Fires M t M') : M' = N.firingResult M t :=
  funext h.2

end WeightedNet

end Cslib.PetriNet
