/-
Copyright (c) 2026 Fabrizio Montesi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Montesi
-/

module

public import Cslib.Languages.Mech.Common.GlobalStore
public import Cslib.Languages.StatefulProcesses.Basic

/-! # Networks of stateful processes and their semantics

This module defines networks (maps from process names to process terms), as well as their symbolic
and concrete operational semantics.

## Implementation notes

We leverage the fact that networks are functions to formulate the semantics without requiring a
definition of parallel composition.

Networks are parametrised over a signature `S : Sig Pid`, which maps process names to local
signatures. Each process with name `p` runs a program (`Process`) over its own local signature
`S p`.

## References

* [F. Montesi, *Introduction to Choreographies*][Montesi2023]
-/

@[expose] public section

namespace Cslib.StatefulProcesses

open Cslib.Mech

universe u v w

/-! ## Networks and their symbolic semantics -/

/-- A network maps each participant to a process over its local signature. -/
abbrev Network (Pid : Type u) (S : Sig.{u, v, w} Pid) (SelLabel ProcName : Type*) :=
  (p : Pid) → Process Pid (S p) SelLabel ProcName

instance : Zero (Network Pid S SelLabel ProcName) := ⟨fun _ => 0⟩

@[simp]
theorem Network.zero_apply (p : Pid) : (0 : Network Pid S SelLabel ProcName) p = 0 := rfl

/-- Symbolic transition labels for networks. -/
inductive Network.TrLabel (Pid : Type u) (S : Sig.{u, v, w} Pid) (SelLabel : Type*)
  | local (p : Pid) (μ : Act Pid (S p) SelLabel)
  | com {α : Type w} (p : Pid) (e : S.Expr p α) (q : Pid) (x : S.Var q α)
  | sel (p q : Pid) (l : SelLabel)

variable {Pid : Type u} {S : Sig.{u, v, w} Pid} {SelLabel ProcName : Type*} [DecidableEq Pid]

/-- Symbolic transition relation. Communication connects matching value types. -/
inductive Network.Tr : Network Pid S SelLabel ProcName → TrLabel Pid S SelLabel →
    Network Pid S SelLabel ProcName → Prop
  | local {n n' : Network Pid S SelLabel ProcName} {p : Pid} {μ : Act Pid (S p) SelLabel}
      {prP : Process Pid (S p) SelLabel ProcName}
      (hμ : μ.isInternal) (htr : Process.lts.Tr (n p) μ prP)
      (hn' : n' = Function.update n p prP) : Tr n (.local p μ) n'
  | com {n n' : Network Pid S SelLabel ProcName} {p q : Pid} {α : Type w} {e : S.Expr p α}
      {x : S.Var q α} {prP : Process Pid (S p) SelLabel ProcName}
      {prQ : Process Pid (S q) SelLabel ProcName}
      (hsend : Process.lts.Tr (n p) (.sendValue q e) prP)
      (hrecv : Process.lts.Tr (n q) (.recvValue p x) prQ)
      (hn' : n' = Function.update (Function.update n p prP) q prQ) :
      Tr n (.com p e q x) n'
  | sel {n n' : Network Pid S SelLabel ProcName} {p q : Pid} {l : SelLabel}
      {prP : Process Pid (S p) SelLabel ProcName} {prQ : Process Pid (S q) SelLabel ProcName}
      (hsend : Process.lts.Tr (n p) (.sendLabel q l) prP)
      (hrecv : Process.lts.Tr (n q) (.recvLabel p l) prQ)
      (hn' : n' = Function.update (Function.update n p prP) q prQ) :
      Tr n (.sel p q l) n'

/-- Symbolic LTS of networks. -/
def Network.lts : LTS (Network Pid S SelLabel ProcName) (Network.TrLabel Pid S SelLabel) :=
  ⟨Network.Tr⟩

/-- The terminated network has no transitions. -/
@[simp]
theorem Network.not_tr_zero {μ : TrLabel Pid S SelLabel} {n : Network Pid S SelLabel ProcName} :
    ¬Network.lts.Tr 0 μ n := by
  rintro (⟨-, h, -⟩ | ⟨h, -, -⟩ | ⟨h, -, -⟩) <;> exact Process.not_tr_zero h

/-! ## Networks with two participants -/

/-- The network where `alice` runs `P`, `bob` runs `Q`, and any other participant is terminated. -/
def Network.twoParty (alice bob : Pid) (P : Process Pid (S alice) SelLabel ProcName)
    (Q : Process Pid (S bob) SelLabel ProcName) : Network Pid S SelLabel ProcName :=
  Function.update (Function.update 0 alice P) bob Q

/-- The transitions that `p` can start when it runs `P` and its only peer `q` runs `Q`: an internal
action, or sending a value or a label to `q`. -/
inductive Network.PeerTr {p q : Pid} (P : Process Pid (S p) SelLabel ProcName)
    (Q : Process Pid (S q) SelLabel ProcName) : TrLabel Pid S SelLabel →
    Process Pid (S p) SelLabel ProcName → Process Pid (S q) SelLabel ProcName → Prop
  | local (hμ : μ.isInternal) (h : Process.lts.Tr P μ P') : PeerTr P Q (.local p μ) P' Q
  | com (hs : Process.lts.Tr P (.sendValue q e) P') (hr : Process.lts.Tr Q (.recvValue p x) Q') :
      PeerTr P Q (.com p e q x) P' Q'
  | sel (hs : Process.lts.Tr P (.sendLabel q l) P') (hr : Process.lts.Tr Q (.recvLabel p l) Q') :
      PeerTr P Q (.sel p q l) P' Q'

variable {alice bob : Pid} {P : Process Pid (S alice) SelLabel ProcName}
  {Q : Process Pid (S bob) SelLabel ProcName}

@[simp]
theorem Network.twoParty_zero :
    twoParty alice bob 0 0 = (0 : Network Pid S SelLabel ProcName) := by
  rw [twoParty, ← zero_apply alice, Function.update_eq_self, ← zero_apply bob,
    Function.update_eq_self]

/-- Every transition of a network with two distinct participants is started by one of them. -/
theorem Network.tr_twoParty_iff (hne : alice ≠ bob) {μ : TrLabel Pid S SelLabel}
    {n : Network Pid S SelLabel ProcName} : Network.lts.Tr (twoParty alice bob P Q) μ n ↔
    ∃ P' Q', n = twoParty alice bob P' Q' ∧
      (PeerTr P Q μ P' Q' ∨ PeerTr Q P μ Q' P') := by
  -- Looking up and updating the process of each participant.
  have left : twoParty alice bob P Q alice = P := by simp [twoParty, hne]
  have right : twoParty alice bob P Q bob = Q := by simp [twoParty]
  have update_left (P' Q) : Function.update (twoParty alice bob P Q) alice P' =
      twoParty alice bob P' Q := by simp [twoParty, Function.update_comm hne]
  have update_right (P Q') : Function.update (twoParty alice bob P Q) bob Q' =
      twoParty alice bob P Q' := by simp [twoParty]
  constructor
  · -- Only `alice` and `bob` can act.
    have party {q : Pid} {ν} {pr : Process Pid (S q) SelLabel ProcName}
        (hq : Process.lts.Tr (twoParty alice bob P Q q) ν pr) : q = alice ∨ q = bob := by
      by_contra! hq'
      simp [twoParty, hq'] at hq
    -- A participant cannot communicate with itself, by `Process.eq_toAct_of_tr`.
    rintro (⟨hμ, htr, hn⟩ | ⟨hs, hr, hn⟩ | ⟨hs, hr, hn⟩)
    · obtain rfl | rfl := party htr <;> grind [PeerTr]
    all_goals
      obtain rfl | rfl := party hs <;> obtain rfl | rfl := party hr <;>
        grind [PeerTr, Process.eq_toAct_of_tr (prf := .sendValue _ _),
          Process.eq_toAct_of_tr (prf := .sendLabel _ _)]
  · rintro ⟨P', Q', rfl, h | h⟩ <;> cases h
    case inl.local hμ h | inr.local hμ h => exact .local hμ (by simpa [left, right]) (by simp [*])
    case inl.com hs hr | inr.com hs hr =>
      exact .com (by simpa [left, right]) (by simpa [left, right]) (by simp [*])
    all_goals exact .sel (by simpa [left, right]) (by simpa [left, right]) (by simp [*])

/-! ## Configurations and their concrete semantics -/

/-- Configurations consist of a network and a local store for every participant. -/
structure Cfg (Pid : Type u) (S : Sig.{u, v, w} Pid) (SelLabel ProcName : Type*) where
  /-- Network. -/
  net : Network Pid S SelLabel ProcName
  /-- The global store, with a local store for every participant. -/
  store : S.Store

/-- Observable labels, including the type and value of each communicated message. -/
inductive Cfg.TrLabel (Pid SelLabel : Type*)
  | local (p : Pid)
  | com {α : Type w} (p q : Pid) (v : α)
  | sel (p q : Pid) (l : SelLabel)

/-- Concrete transitions evaluate local expressions in the acting participant's store. -/
inductive Cfg.Tr :
    Cfg Pid S SelLabel ProcName → Cfg.TrLabel Pid SelLabel →
    Cfg Pid S SelLabel ProcName → Prop where
  | assign {cfg cfg' : Cfg Pid S SelLabel ProcName} {p : Pid} {α} {x : S.Var p α}
      {e : S.Expr p α} {v : α}
      (htr : Network.lts.Tr cfg.net (.local p (.assign x e)) cfg'.net)
      (heval : e.Eval (cfg.store p) v)
      (hstore : cfg'.store = cfg.store[⟨p, x⟩ := v]) :
      Tr cfg (.local p) cfg'
  | condThen {cfg cfg' : Cfg Pid S SelLabel ProcName} {p : Pid} {α} {_ : HasTrue α}
      {e : S.Expr p α}
      (htr : Network.lts.Tr cfg.net (.local p (.condThen e)) cfg'.net)
      (heval : e.Eval (cfg.store p) HasTrue.true)
      (hstore : cfg'.store = cfg.store) :
      Tr cfg (.local p) cfg'
  | condElse {cfg cfg' : Cfg Pid S SelLabel ProcName} {p : Pid} {α} {_ : HasTrue α}
      {e : S.Expr p α} {v : α}
      (htr : Network.lts.Tr cfg.net (.local p (.condElse e)) cfg'.net)
      (heval : e.Eval (cfg.store p) v) (hne : v ≠ HasTrue.true)
      (hstore : cfg'.store = cfg.store) :
      Tr cfg (.local p) cfg'
  | com {cfg cfg' : Cfg Pid S SelLabel ProcName} {p q : Pid} {α} {e : S.Expr p α}
      {x : S.Var q α} {v : α}
      (htr : Network.lts.Tr cfg.net (.com p e q x) cfg'.net)
      (heval : e.Eval (cfg.store p) v)
      (hstore : cfg'.store = cfg.store[⟨q, x⟩ := v]) :
      Tr cfg (.com p q v) cfg'
  | sel {cfg cfg' : Cfg Pid S SelLabel ProcName} {p q : Pid} {l : SelLabel}
      (htr : Network.lts.Tr cfg.net (.sel p q l) cfg'.net)
      (hstore : cfg'.store = cfg.store) : Tr cfg (.sel p q l) cfg'

/-- Concrete LTS of configurations. -/
def Cfg.lts : LTS (Cfg Pid S SelLabel ProcName) (Cfg.TrLabel.{w} Pid SelLabel) := ⟨Cfg.Tr⟩

/-- LTS of the effects of symbolic transitions on global stores, following the rules of `Cfg.Tr`.
A local label carrying a communication action has no transitions, as in `Network.Tr`. -/
def Cfg.storeLts : LTS S.Store (Network.TrLabel Pid S SelLabel) where
  Tr gs μ gs' := match μ with
    | .com p e q x => ∃ v, e.Eval (gs p) v ∧ gs' = gs[⟨q, x⟩ := v]
    | .sel _ _ _ => gs' = gs
    | .local p (.assign x e) => ∃ v, e.Eval (gs p) v ∧ gs' = gs[⟨p, x⟩ := v]
    | .local p (.condThen (inst := _) e) => e.Eval (gs p) HasTrue.true ∧ gs' = gs
    | .local p (.condElse (inst := _) e) => ∃ v, e.Eval (gs p) v ∧ v ≠ HasTrue.true ∧ gs' = gs
    | .local _ _ => False

/-- Every concrete transition consists of a symbolic transition and its effect on the store. -/
theorem Cfg.exists_network_tr {cfg cfg' : Cfg Pid S SelLabel ProcName}
    {l : Cfg.TrLabel Pid SelLabel} (h : Cfg.lts.Tr cfg l cfg') :
    ∃ μ, Network.lts.Tr cfg.net μ cfg'.net ∧ Cfg.storeLts.Tr cfg.store μ cfg'.store := by
  cases h with
  | com htr heval hstore | assign htr heval hstore => exact ⟨_, htr, _, heval, hstore⟩
  | condThen htr heval hstore => exact ⟨_, htr, heval, hstore⟩
  | condElse htr heval hne hstore => exact ⟨_, htr, _, heval, hne, hstore⟩
  | sel htr hstore => exact ⟨_, htr, hstore⟩

/-- Every concrete execution consists of a symbolic execution and its effect on the store. -/
theorem Cfg.exists_network_mTr {cfg cfg' : Cfg Pid S SelLabel ProcName}
    {ls : List (Cfg.TrLabel Pid SelLabel)} (h : Cfg.lts.MTr cfg ls cfg') :
    ∃ μs, Network.lts.MTr cfg.net μs cfg'.net ∧ Cfg.storeLts.MTr cfg.store μs cfg'.store := by
  induction h with
  | refl => exact ⟨[], .refl, .refl⟩
  | stepL h _ ih =>
    obtain ⟨μ, hnet, hstore⟩ := Cfg.exists_network_tr h
    obtain ⟨μs, hnets, hstores⟩ := ih
    exact ⟨μ :: μs, .stepL hnet hnets, .stepL hstore hstores⟩

end Cslib.StatefulProcesses
