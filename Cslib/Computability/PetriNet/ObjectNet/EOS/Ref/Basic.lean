/-
Copyright (c) 2026 Luis Henrique Costa Neto, Edward Hermann Haeusler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luis Henrique Costa Neto, Edward Hermann Haeusler
-/

module

public import Cslib.Computability.PetriNet.Basic

/-!
# Elementary Object Systems (EOS) under reference semantics

An Elementary Object System consists of a system net whose tokens are either black tokens or
references to one of `k` object nets, each object net being a P/T net. This file defines EOS
under reference semantics: their structure, markings, actions, and enabling and firing rules.

## Main definitions

- `EOS.Ref k`: an EOS with `k` object nets; the system net and the object nets are `WeightedNet`s.
- `EOS.Ref.Marking E`: a marking `(R, M)` of `E` under reference semantics.
- `EOS.Ref.Action`, `EOS.Ref.Action.Valid`, `EOS.Ref.Action.Enabled`, `EOS.Ref.Action.fire`:
  actions, their enabling and firing rules.

## References

* [R. Valk, *Object Petri Nets: Using the Nets-within-Nets Paradigm*][Valk2004]
-/

@[expose] public section

namespace Cslib.PetriNet

universe u

/-- `N` extended with the empty transition `τ`, represented by `none`: it is always enabled
and moves no tokens. -/
def WeightedNet.withTau {P T : Type*} (N : WeightedNet P T) : WeightedNet P (Option T) where
  pre p t := t.elim 0 (N.pre p)
  post p t := t.elim 0 (N.post p)

/-- An Elementary Object System with `k` object nets, under reference semantics. -/
structure EOS.Ref (k : ℕ) where
  /-- Object places of the system net, which hold references to object nets. -/
  Pob : Type u
  /-- Black token places of the system net. -/
  Pbt : Type u
  /-- Transitions of the system net. -/
  Tsys : Type u
  /-- The system net. -/
  sys : WeightedNet (Pob ⊕ Pbt) Tsys
  /-- Places of the object net `i`. -/
  Pobj : Fin k → Type u
  /-- Transitions of the object net `i`. -/
  Tobj : Fin k → Type u
  /-- The object net `i`. -/
  obj : (i : Fin k) → WeightedNet (Pobj i) (Tobj i)
  /-- The interaction relation: synchronised pairs of system and object net transitions. -/
  rho : Set (Tsys × Σ i, Tobj i)

namespace EOS.Ref

variable {k : ℕ} (E : EOS.Ref k)

/-- A marking of the system net under reference semantics: each object place holds a
multiset of object net indices, each black token place a number of tokens. -/
structure SysMarking where
  /-- Object tokens: the number of references to object net `i` in object place `p`. -/
  ob : E.Pob → Fin k → ℕ
  /-- Black tokens. -/
  bt : E.Pbt → ℕ

/-- A marking `(R, M)` of an EOS: the system net marking `R` and one marking per
object net. -/
structure Marking where
  /-- The system net marking `R`. -/
  sys : E.SysMarking
  /-- The marking `M i` of the object net `i`. -/
  obj : (i : Fin k) → PetriNet.Marking (E.Pobj i)

variable {E}

/-- The system net marking as seen by object net `j`: object places count only the
references to `j`. -/
def SysMarking.proj (R : E.SysMarking) (j : Fin k) : PetriNet.Marking (E.Pob ⊕ E.Pbt) :=
  Sum.elim (fun p => R.ob p j) R.bt

variable (E)

/-- An action `(t̂, j, t)`: a system net transition (or `τ`), the index `j` of an object
net, and a transition of that object net (or `τ`). -/
structure Action where
  /-- The system net transition, or `τ` (`none`). -/
  tSys : Option E.Tsys
  /-- The index of the object net. -/
  netIdx : Fin k
  /-- The object net transition, or `τ` (`none`). -/
  tObj : Option (E.Tobj netIdx)

variable {E}

/-- An action is valid if it is not empty and, following [Valk2004], transitions that take
part in the interaction relation only fire together: `(t̂, j, t)` with both transitions needs
the pair in `rho`, `(t̂, j, τ)` (transport) needs `t̂` not to interact, and `(τ, j, t)`
(autonomous firing) needs `t` not to interact. -/
def Action.Valid (a : E.Action) : Prop :=
  match a.tSys, a.tObj with
  | some tHat, some t => (tHat, ⟨a.netIdx, t⟩) ∈ E.rho
  | some tHat, none => ∀ t', (tHat, t') ∉ E.rho
  | none, some t => ∀ tHat', (tHat', ⟨a.netIdx, t⟩) ∉ E.rho
  | none, none => False

/-- Action `a` is enabled in `(R, M)` if `t` is enabled in object net `j` and `t̂` is enabled
in the system net restricted to references to `j`. -/
def Action.Enabled (a : E.Action) (M : E.Marking) : Prop :=
  (E.obj a.netIdx).withTau.Enabled (M.obj a.netIdx) a.tObj ∧
    E.sys.withTau.Enabled (M.sys.proj a.netIdx) a.tSys

/-- The marking `(R', M')` obtained by firing action `a` from `(R, M)`. It is only
meaningful when `a` is enabled (otherwise subtraction truncates at `0`, as in
`WeightedNet.firingResult`). -/
def Action.fire (a : E.Action) (M : E.Marking) : E.Marking where
  sys :=
    { ob := fun p i =>
        if i = a.netIdx then E.sys.withTau.firingResult (M.sys.proj i) a.tSys (.inl p)
        else M.sys.ob p i
      bt := fun p => E.sys.withTau.firingResult (M.sys.proj a.netIdx) a.tSys (.inr p) }
  obj := Function.update M.obj a.netIdx
    ((E.obj a.netIdx).withTau.firingResult (M.obj a.netIdx) a.tObj)

variable (E)

/-- The valid actions of an EOS. Invalid actions (interactions not allowed by `rho`) are
labels neither of the EOS nor of the equivalent net. -/
def ValidAction := {a : E.Action // a.Valid}

end EOS.Ref

end Cslib.PetriNet
