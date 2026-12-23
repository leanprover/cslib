/-
Copyright (c) 2026 Franck Cassez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Franck Cassez
-/

module

public import Cslib.Init
public import Mathlib.Algebra.Notation.Pi.Defs

/-!
# Weighted P/T nets

Provides basic definitions for a weighted place/transition net (weighted P/T
net for short)

`N = (P, T, Pre, Post)`,

where `P` and `T` are the types of places and transitions, and
`Pre, Post : P → T → ℕ` are the pre- and post-incidence functions.
A zero value of `Pre` or `Post` denotes the absence of the corresponding arc;
it does not represent an existing arc of weight zero.

A state of the net is given by a *marking*, which assigns a natural number of
tokens to each place, i.e. a function `P → ℕ`.

The state of the net changes by *firing* transitions.

If a marking contains at least `Pre p t` tokens in each place `p`, then the
transition `t` is *enabled* and can *fire*.

Firing a transition `t` consumes `Pre p t` tokens from each place `p` and
produces `Post p t` tokens in each place `p`.
The result of firing a transition `t` at a marking `M` is the marking `M'`
given by

```text
forall p, M' p = M p - Pre p t + Post p t.
```

This module contains only the one-step semantics of a net. Firing
sequences and reachability are defined in `PetriNets.Reachability`.

## Example

A net is usually depicted as a bipartite graph with places (circles) and
transitions (squares), and weighted arcs connecting them.
Consider a net with two places `p₁`, `p₂` and one transition `t`:

```text
               2          1
       ( p₁ ) ───▶ [ t ] ───▶ ( p₂ )
```

The transition `t` consumes two tokens from `p₁` and produces one token in
`p₂`. It is enabled in any marking `(x, y)` with `x ≥ 2`, and firing it
produces the marking `(x - 2, y + 1)`. It is not enabled at `(1, 0)`, because
`p₁` does not contain enough tokens.

This net corresponds to the tuple `(P, T, Pre, Post)` with:

- `P = {p₁, p₂}`
- `T = {t}`
- `Pre` and `Post` given by

```text
Pre p₁ t = 2      Post p₁ t = 0
Pre p₂ t = 0      Post p₂ t = 1.
```

## References

* W. Reisig, *Understanding Petri Nets: Modeling Techniques, Analysis Methods,
  Case Studies*, Springer, 2013, especially "The Basic Concepts", pp. 13–24.
  DOI: 10.1007/978-3-642-33278-4.
* T. Murata, "Petri Nets: Properties, Analysis and Applications",
  *Proceedings of the IEEE* 77(4), 1989, pp. 541–580, especially Section II
  for weighted nets, markings, enabling, and firing.
  DOI: 10.1109/5.24143.
-/

@[expose] public section

namespace Cslib.PetriNet

/-! ## Nets and markings -/

/-- A weighted P/T net represented by its pre- and post-incidence functions.

`pre p t` is the number of tokens consumed from place `p` when transition `t`
fires. `post p t` is the number of tokens produced in `p`.
In either function, zero denotes the absence of consumption or production of tokens.
-/
structure WeightedNet (P : Type*) (T : Type*) where
  /-- The number of tokens consumed at each place by each transition. -/
  pre : P → T → ℕ
  /-- The number of tokens produced at each place by each transition. -/
  post : P → T → ℕ

/-- A marking assigns a token count to each place.

It is the state of a net: the distribution of tokens across its places. -/
abbrev Marking (P : Type*) := P → ℕ

variable {P T : Type*}

/-! ## Enabledness and firing -/

/-- A transition `t` is enabled when every place `p` contains at least the number of
tokens required by `pre p t`. -/
def WeightedNet.Enabled (net : WeightedNet P T)
    (m : Marking P) (t : T) : Prop :=
  ∀ p, net.pre p t ≤ m p

/-- The marking obtained by applying the token update of transition `t` to
`src`.

This is a total function. It represents the marking that would result
from firing `t` at `src`, regardless of whether `t` is actually enabled.

If `t` is not enabled, natural-number subtraction may truncate values to zero,
so the result may not represent a valid firing.
The relation `net.Fires src t tgt` additionally requires enabledness, in which
case no truncation occurs. -/
def WeightedNet.firingResult (net : WeightedNet P T)
    (src : Marking P) (t : T) : Marking P := fun p =>
  src p - net.pre p t + net.post p t

@[simp]
theorem WeightedNet.firingResult_apply
    (net : WeightedNet P T) (src : Marking P) (t : T) (p : P) :
    net.firingResult src t p = src p - net.pre p t + net.post p t :=
  rfl

/-- For an enabled transition, adding tokens to the source adds the same
tokens to the firing result.
note: this is not true if the transition is not enabled. -/
theorem WeightedNet.firingResult_add {net : WeightedNet P T} {m : Marking P} {t : T}
    (h : net.Enabled m t) (d : Marking P) :
    net.firingResult (m + d) t = net.firingResult m t + d := by
  funext p
  have henabled := h p
  simp only [Pi.add_apply, WeightedNet.firingResult_apply]
  omega

/-- A marking `m` is dead when no transition is enabled in `m`. -/
def WeightedNet.IsDead (net : WeightedNet P T)
    (m : Marking P) : Prop :=
  ∀ t, ¬net.Enabled m t

/-- The one-step firing relation of the `net`.

`net.Fires m t m'` means that `t` is enabled at `m` and
`m'` is the marking computed by `net.firingResult m t`. -/
def WeightedNet.Fires (net : WeightedNet P T)
    (m : Marking P) (t : T) (m' : Marking P) : Prop :=
  net.Enabled m t ∧
    ∀ p, m' p = net.firingResult m t p

/-- The target of a valid firing is the marking computed by
`firingResult`. -/
theorem WeightedNet.Fires.eq_firingResult
    {net : WeightedNet P T} {m m' : Marking P} {t : T}
    (h : net.Fires m t m') : m' = net.firingResult m t := by
  funext p
  exact h.right p

/-- A transition is enabled exactly when it can fire to its computed result. -/
theorem WeightedNet.enabled_iff_fires_firingResult
    (net : WeightedNet P T) (m : Marking P) (t : T) :
    net.Enabled m t ↔ net.Fires m t (net.firingResult m t) := by
  constructor
  · intro henabled
    exact ⟨henabled, fun _ => rfl⟩
  · intro ⟨ henabled, _ ⟩
    exact henabled

/-- Firing a transition from a marking has a unique result. -/
theorem WeightedNet.fires_is_deterministic {net : WeightedNet P T}
    {m m₁ m₂ : Marking P} {t : T}
    (h₁ : net.Fires m t m₁)
    (h₂ : net.Fires m t m₂) : m₁ = m₂ := by
  exact h₁.eq_firingResult.trans h₂.eq_firingResult.symm

end Cslib.PetriNet
