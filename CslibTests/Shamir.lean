/-
Copyright (c) 2026 Flashbots. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo Arias Fonseca
-/

import Cslib.Crypto.Protocols.SecretSharing.Shamir
import Mathlib.Algebra.Field.ZMod

namespace CslibTests.Shamir

open Cslib.Crypto.Protocols.SecretSharing

instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Four parties at the points 1, 2, 3 and 4 modulo 7, with threshold 1:
any two parties can reconstruct. -/
def fourParties : Shamir.Params (ZMod 7) (Fin 4) where
  threshold := 1
  threshold_lt_card := by decide
  point i := (i : ZMod 7) + 1
  point_injective := by
    unfold Function.Injective
    decide
  point_nonzero := by decide

-- With threshold 1 the tail is the constant polynomial of its one coefficient.
theorem share_fourParties (coeffs : Shamir.Randomness fourParties) (secretValue : ZMod 7)
    (i : Fin 4) :
    Shamir.share fourParties coeffs secretValue i =
      secretValue + ((i : ZMod 7) + 1) * coeffs ⟨0, by decide⟩ := by
  have hdeg :
      (Shamir.Polynomial.tailPolynomial fourParties.threshold coeffs).degree ≤ 0 :=
    Nat.WithBot.lt_one_iff_le_zero.mp (Shamir.Polynomial.tailPolynomial_degree_lt _ _)
  rw [Shamir.share, Shamir.Polynomial.sharingPolynomial_eval,
    Polynomial.eq_C_of_degree_le_zero hdeg, Polynomial.eval_C,
    Shamir.Polynomial.tailPolynomial_coeff _ coeffs ⟨0, by decide⟩]
  rfl

-- Party 0, at the point 1, gets 3 + 1 * 5 = 1 modulo 7.
example : Shamir.share fourParties (fun _ => 5) 3 0 = 1 := by
  rw [share_fourParties]
  decide

-- Party 2 holds a share of 3 (tail 5) and a share of 2 (tail 4). Their sum is
-- party 2's share of 3 + 2 = 5 (tail 5 + 4 = 2).
example :
    Shamir.share fourParties (fun _ => 5) (3 : ZMod 7) (2 : Fin 4)
        + Shamir.share fourParties (fun _ => 4) (2 : ZMod 7) (2 : Fin 4) =
      Shamir.share fourParties (fun _ => 2) (5 : ZMod 7) (2 : Fin 4) := by
  rw [← Shamir.share_add]
  -- tails 5 + 4 = 2 and secrets 3 + 2 = 5 modulo 7: both sides agree by computation
  congr 1

-- Parties 0 and 1 together reconstruct the secret 3.
example :
    Shamir.reconstruct fourParties {0, 1}
        (fun i => Shamir.share fourParties (fun _ => 5) (3 : ZMod 7) i) = 3 :=
  Shamir.reconstruct_share_eq_secret _ _ _ (by unfold Shamir.authorized; decide)

-- Party 0 alone is not authorized: with threshold 1 it takes two parties.
example : ¬ Shamir.authorized fourParties {0} := by
  unfold Shamir.authorized
  decide

end CslibTests.Shamir
