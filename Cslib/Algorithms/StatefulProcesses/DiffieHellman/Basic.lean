/-
Copyright (c) 2026 Fabrizio Montesi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Montesi
-/

module

public import Cslib.Languages.StatefulProcesses.Network
public import Mathlib.Data.ZMod.Defs

/-!
# Diffie-Hellman Key Exchange in Stateful Processes (testbed)

This module formalises the Diffie-Hellman key exchange protocol in `StatefulProcesses`.

It is also intended as a simple testbed to measure improvement on how CSLib deals with embedded DSLs
like Stateful Processes and reasoning on operational semantics.

`net_completeTraces` is proved by characterising the transitions of each network that the protocol
goes through (`tr_net_iff`, `tr_net₁_iff`, etc.), and `net_fun_correct` by computing the effect of
each complete trace on the store. The networks and their transitions are still written by hand.

## Implementation notes

The public parameters are a generator `g : ZMod p`, with the modulus `p` left implicit. Each role
takes only what its participant knows: the public parameters, the identity of its peer, and handles
to its own local variables.

Private exponents are local variables rather than Lean constants, so they live in the
participants' stores and never occur in the process terms or in their transition labels. As a
consequence, correctness statements assume that, in each role, the variable receiving the peer's
public value differs from the exponent, which the reception would otherwise overwrite.

The key-agreement computation does not require primality or a primitive root; security properties
would require additional assumptions.
-/

@[expose] public section

namespace Cslib.Algorithms.StatefulProcesses.DiffieHellman

open Cslib.Mech Cslib.StatefulProcesses

/-! ## Basics -/

/-- The two participants compute the same shared key. -/
theorem shared_secret_eq (p : ℕ) (g : ZMod p) (a b : ℕ) :
    (g ^ b) ^ a = (g ^ a) ^ b := by
  rw [← pow_mul, ← pow_mul, Nat.mul_comm]

/-! ## Behaviour -/

variable {L : LocalSig}

/-- Alice's program, the initiator. It sends `g ^ a` to `bob`, receives Bob's public value in
`peerPub`, and stores the shared key in `key`. The private exponent `a` is a local variable. -/
def aliceProc (bob : Pid) (g : ZMod p) (a : L.Var ℕ) (peerPub key : L.Var (ZMod p)) :
    Process Pid L SelLabel ProcName :=
  `(SP| bob ! {g ^ $a};
        bob ? peerPub;
        key ≔ {$peerPub ^ $a};
        0)

/-- Bob's program, the responder. It receives Alice's public value in `peerPub`, sends `g ^ b` to
`alice`, and stores the shared key in `key`. The private exponent `b` is a local variable. -/
def bobProc (alice : Pid) (g : ZMod p) (b : L.Var ℕ) (peerPub key : L.Var (ZMod p)) :
    Process Pid L SelLabel ProcName :=
  `(SP| alice ? peerPub;
        alice ! {g ^ $b};
        key ≔ {$peerPub ^ $b};
        0)

/-- Alice's program after its first communication. -/
def aliceProc₁ (bob : Pid) (a : L.Var ℕ) (peerPub key : L.Var (ZMod p)) :
    Process Pid L SelLabel ProcName :=
  `(SP| bob ? peerPub; key ≔ {$peerPub ^ $a}; 0)

/-- Alice's program after both communications. -/
def aliceProc₂ (a : L.Var ℕ) (peerPub key : L.Var (ZMod p)) : Process Pid L SelLabel ProcName :=
  `(SP| key ≔ {$peerPub ^ $a}; 0)

/-- Bob's program after its first communication. -/
def bobProc₁ (alice : Pid) (g : ZMod p) (b : L.Var ℕ) (peerPub key : L.Var (ZMod p)) :
    Process Pid L SelLabel ProcName :=
  `(SP| alice ! {g ^ $b}; key ≔ {$peerPub ^ $b}; 0)

/-- Bob's program after both communications. -/
def bobProc₂ (b : L.Var ℕ) (peerPub key : L.Var (ZMod p)) : Process Pid L SelLabel ProcName :=
  `(SP| key ≔ {$peerPub ^ $b}; 0)

/-! ## The protocol -/

variable [DecidableEq Pid] {S : Sig Pid}

/-- The protocol between Alice (`alice`) and Bob (`bob`), whose local signatures are `S alice` and
`S bob`. Alice's private exponent is in `a`, she receives Bob's public value in `y`, and she stores
the key in `aliceKey`. Bob's private exponent is in `b`, he receives Alice's public value in `x`,
and he stores the key in `bobKey`. -/
def net (g : ZMod p) (alice bob : Pid) (a : S.Var alice ℕ) (y aliceKey : S.Var alice (ZMod p))
    (b : S.Var bob ℕ) (x bobKey : S.Var bob (ZMod p)) : Network Pid S SelLabel ProcName :=
  Function.update (Function.update 0 alice (aliceProc bob g a y aliceKey)) bob
    (bobProc alice g b x bobKey)

section Transitions

variable {g : ZMod p} {alice bob : Pid} {a : S.Var alice ℕ} {y aliceKey : S.Var alice (ZMod p)}
  {b : S.Var bob ℕ} {x bobKey : S.Var bob (ZMod p)} {μ : Network.TrLabel Pid S SelLabel}
  {n : Network Pid S SelLabel ProcName}

/-- The protocol can only start with Alice sending `g ^ a` to Bob. -/
theorem tr_net_iff (hne : alice ≠ bob) :
    Network.lts.Tr (net g alice bob a y aliceKey b x bobKey) μ n ↔
      μ = .com alice `(MechExpr| {g ^ $a}) bob x ∧
      n = Network.twoParty alice bob (aliceProc₁ bob a y aliceKey)
        (bobProc₁ alice g b x bobKey) := by
  refine (Network.tr_twoParty_iff hne).trans ?_
  grind [aliceProc, bobProc, aliceProc₁, bobProc₁, Network.PeerTr, Process.tr_pre_iff,
    Act.isInternal]

/-- After the first communication, Bob sends `g ^ b` to Alice. -/
theorem tr_net₁_iff (hne : alice ≠ bob) :
    Network.lts.Tr (Network.twoParty alice bob (aliceProc₁ bob a y aliceKey)
      (bobProc₁ alice g b x bobKey)) μ n ↔
      μ = .com bob `(MechExpr| {g ^ $b}) alice y ∧
      n = Network.twoParty alice bob (aliceProc₂ a y aliceKey) (bobProc₂ b x bobKey) := by
  grind [Network.tr_twoParty_iff, aliceProc₁, bobProc₁, aliceProc₂, bobProc₂, Network.PeerTr,
    Process.tr_pre_iff, Act.isInternal]

/-- After both communications, Alice and Bob can compute the shared key in either order. -/
theorem tr_net₂_iff (hne : alice ≠ bob) :
    Network.lts.Tr (Network.twoParty alice bob (aliceProc₂ a y aliceKey)
      (bobProc₂ b x bobKey)) μ n ↔
      (μ = .local alice (.assign aliceKey `(MechExpr| {$y ^ $a})) ∧
        n = Network.twoParty alice bob 0 (bobProc₂ b x bobKey)) ∨
      (μ = .local bob (.assign bobKey `(MechExpr| {$x ^ $b})) ∧
        n = Network.twoParty alice bob (aliceProc₂ a y aliceKey) 0) := by
  grind [Network.tr_twoParty_iff, aliceProc₂, bobProc₂, Network.PeerTr,
    Process.tr_pre_iff, Act.isInternal]

/-- After Alice has computed the key, Bob computes it. -/
theorem tr_net₃_bob_iff (hne : alice ≠ bob) :
    Network.lts.Tr (Network.twoParty alice bob 0 (bobProc₂ b x bobKey)) μ n ↔
      μ = .local bob (.assign bobKey `(MechExpr| {$x ^ $b})) ∧
      n = Network.twoParty alice bob 0 0 := by
  grind [Network.tr_twoParty_iff, Process.not_tr_zero, bobProc₂, Network.PeerTr,
    Process.tr_pre_iff, Act.isInternal]

/-- After Bob has computed the key, Alice computes it. -/
theorem tr_net₃_alice_iff (hne : alice ≠ bob) :
    Network.lts.Tr (Network.twoParty alice bob (aliceProc₂ a y aliceKey) 0) μ n ↔
      μ = .local alice (.assign aliceKey `(MechExpr| {$y ^ $a})) ∧
      n = Network.twoParty alice bob 0 0 := by
  grind [Network.tr_twoParty_iff, Process.not_tr_zero, aliceProc₂, Network.PeerTr,
    Process.tr_pre_iff, Act.isInternal]

/-- If Alice and Bob are the same participant, the protocol is stuck: a participant cannot
communicate with itself. -/
theorem not_tr_net_self {q : Pid} {a : S.Var q ℕ} {y aliceKey : S.Var q (ZMod p)} {b : S.Var q ℕ}
    {x bobKey : S.Var q (ZMod p)} : ¬Network.lts.Tr (net g q q a y aliceKey b x bobKey) μ n := by
  intro h
  cases h with
  | @«local» _ r | @com _ r | @sel _ r =>
    obtain rfl | hr := eq_or_ne r q <;>
      simp_all [net, bobProc, Process.tr_pre_iff, Act.isInternal]

end Transitions

/-- Characterisation of the complete symbolic traces of DH. -/
theorem net_completeTraces (g : ZMod p) (alice bob : Pid) (hne : alice ≠ bob)
    (a : S.Var alice ℕ) (y aliceKey : S.Var alice (ZMod p))
    (b : S.Var bob ℕ) (x bobKey : S.Var bob (ZMod p)) :
  (Network.lts (SelLabel := SelLabel) (ProcName := ProcName)).completeTraces
    (net g alice bob a y aliceKey b x bobKey) = {μs |
  μs = [
    Network.TrLabel.com alice `(MechExpr| {g ^ $a}) bob x,
    .com bob `(MechExpr| {g ^ $b}) alice y,
    .local alice (.assign aliceKey `(MechExpr| {$y ^ $a})),
    .local bob (.assign bobKey `(MechExpr| {$x ^ $b}))
  ] ∨ μs = [
    .com alice `(MechExpr| {g ^ $a}) bob x,
    .com bob `(MechExpr| {g ^ $b}) alice y,
    .local bob (.assign bobKey `(MechExpr| {$x ^ $b})),
    .local alice (.assign aliceKey `(MechExpr| {$y ^ $a}))
  ]} := by
  -- Used below to unfold the complete traces of each reachable network, one transition at a time.
  have hstep (n : Network Pid S SelLabel ProcName) {μs} :=
    LTS.mem_completeTraces_iff_eq_nil_or_cons (lts := Network.lts) (s := n) (μs := μs)
  ext μs
  rw [hstep]
  simp [LTS.IsTerminal, tr_net_iff hne, tr_net₁_iff hne, tr_net₂_iff hne, tr_net₃_bob_iff hne,
    tr_net₃_alice_iff hne, hstep (Network.twoParty alice bob _ _), hstep 0, and_or_left,
    or_and_right, exists_or, forall_and]

/-- Functional correctness over complete executions, for any initial values of the exponents. -/
theorem net_fun_correct (g : ZMod p) (alice bob : Pid)
    (a : S.Var alice ℕ) (y aliceKey : S.Var alice (ZMod p))
    (b : S.Var bob ℕ) (x bobKey : S.Var bob (ZMod p))
    (hya : y.name ≠ a.name) (hxb : x.name ≠ b.name)
    {gs gs' : S.Store} {μs : List (Cfg.TrLabel Pid SelLabel)}
    (hmtr : (Cfg.lts (SelLabel := SelLabel) (ProcName := ProcName)).MTr
      ⟨net g alice bob a y aliceKey b x bobKey, gs⟩ μs ⟨0, gs'⟩) :
    (gs' alice)[aliceKey] = (gs' bob)[bobKey] := by
  obtain ⟨μs, hnet, hstore⟩ := Cfg.exists_network_mTr hmtr
  obtain rfl | hne := eq_or_ne alice bob
  · obtain ⟨-, h⟩ | ⟨_, _, _, h, -⟩ := (LTS.mTr_iff ..).mp hnet
    · simpa [net, bobProc] using congrFun h alice
    · exact (not_tr_net_self h).elim
  have hμs : μs ∈ Network.lts.completeTraces (net g alice bob a y aliceKey b x bobKey) :=
    ⟨0, by simp [LTS.IsTerminal], hnet⟩
  rw [net_completeTraces g alice bob hne] at hμs
  -- Compute the final store of each of the two possible traces.
  obtain rfl | rfl := hμs
  all_goals
    simp only [LTS.MTr.cons_iff, LTS.MTr.nil_iff, Cfg.storeLts, LocalSig.Expr.Eval.map_iff,
      LocalSig.Expr.Eval.seq_iff, LocalSig.Expr.Eval.var_iff, existsAndEq, true_and] at hstore
    subst hstore
    simp [hne, hne.symm, hya.symm, hxb.symm, shared_secret_eq]

end Cslib.Algorithms.StatefulProcesses.DiffieHellman
