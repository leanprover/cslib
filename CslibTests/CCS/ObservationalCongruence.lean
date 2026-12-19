/-
Copyright (c) 2026 Coleman Maher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Coleman Maher
-/

import Cslib.Languages.CCS.ObservationalCongruence

namespace CslibTests

open Cslib CCS Process LTS

section CCSObservationalCongruence

private abbrev lts0 := CCS.lts (Name := String) (Constant := Empty) (defs := fun _ => none)

-- Milner's three τ-laws on arbitrary processes.
example (p : Process String Empty) :
    (pre (Act.name "a") (pre Act.τ p)) ≈ᶜ[lts0] (pre (Act.name "a") p) :=
  rootedWeakBisimilarity_tau_law₁ (Act.name "a") p

example (p : Process String Empty) :
    (choice p (pre Act.τ p)) ≈ᶜ[lts0] (pre Act.τ p) :=
  rootedWeakBisimilarity_tau_law₂ p

example (p q : Process String Empty) :
    (choice (pre (Act.name "a") (choice p (pre Act.τ q))) (pre (Act.name "a") q)) ≈ᶜ[lts0]
      (pre (Act.name "a") (choice p (pre Act.τ q))) :=
  rootedWeakBisimilarity_tau_law₃ (Act.name "a") p q

-- Observational congruence works with the generic `Congruence` (`≡[...]`) API.
open scoped Congruence in
example (p : Process String Empty) :
    (choice p (pre Act.τ p)) ≡[(· ≈ᶜ[lts0] ·)] (pre Act.τ p) :=
  rootedWeakBisimilarity_tau_law₂ p

-- Closed CCS DSL examples: weak bisimilarity fails congruence under choice.
example :
    ¬(`(CCS| ((Act.τ). (Act.name "a"). 0) + ((Act.coname "a"). 0)) ≈[lts0]
      `(CCS| ((Act.name "a"). 0) + ((Act.coname "a"). 0))) :=
  (weakBisimilarity_not_congr_choice (defs := fun _ : Empty => none) "a").2

-- Closed CCS DSL example: private handshake hides internal communication across a restricted name.
example :
    `(CCS| ν "sync" (((Act.name "sync"). (Act.name "done"). 0) |
      ((Act.coname "sync"). (Act.name "ack"). 0))) ≈[lts0]
    `(CCS| ((Act.name "done"). 0) | ((Act.name "ack"). 0)) :=
  weakBisimilarity_res_com_pre (by simp) (by simp [Process.nameList, Act.nameList])
    (by simp [Process.nameList, Act.nameList])

-- Guarded private handshake is an observational congruence.
example :
    `(CCS| (Act.name "start"). ν "sync" (((Act.name "sync"). (Act.name "done"). 0) |
      ((Act.coname "sync"). (Act.name "ack"). 0))) ≈ᶜ[lts0]
    `(CCS| (Act.name "start"). (((Act.name "done"). 0) | ((Act.name "ack"). 0))) :=
  rootedWeakBisimilarity_pre_res_com_pre (Act.name "start") (by simp)
    (by simp [Process.nameList, Act.nameList]) (by simp [Process.nameList, Act.nameList])

-- Full abstraction characterization over `ℕ` names (`HasFresh ℕ`).
example (p q : Process ℕ Empty) :
    p ≈ᶜ[CCS.lts (defs := fun _ => none)] q ↔
      ∀ c : CCS.Context ℕ Empty,
        (c.fill p) ≈[CCS.lts (defs := fun _ => none)] (c.fill q) :=
  rootedWeakBisimilarity_iff_forall_context_weakBisimilarity_none

end CCSObservationalCongruence

end CslibTests
