/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

import Cslib.Crypto.Protocols.SigmaProtocol.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

/-!
# Tests for Sigma protocols

Concrete Schnorr identification protocol over the prime-order additive group `ZMod 11`,
verifying `Complete`, `SpecialSoundness` (with explicit witness extraction), `SpecialHVZK`
(with explicit perfect simulator), and concrete accepting/rejecting transcripts
(concrete `ZMod 11` transcript vectors adapted from `cslib-frontier`).
-/

namespace CslibTests.SigmaProtocol

open Cslib.Crypto.Protocols Cslib.Probability

instance : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- The discrete-log relation in the additive group `ZMod 11` with generator `2`. -/
abbrev schnorrRel (x y : ZMod 11) : Prop := x * 2 = y

/-- Concrete Schnorr Sigma protocol over `ZMod 11` with generator `2`. -/
noncomputable def schnorr11 : SigmaProtocol (ZMod 11) (ZMod 11) (ZMod 11) (ZMod 11) (ZMod 11) where
  State := ZMod 11
  commit _ _ := (PMF.uniformOfFintype (ZMod 11)).map fun r => (r * 2, r)
  respond x _ r c := r + c * x
  verify y t c z := decide (z * 2 = t + c * y)

/-- Explicit witness extractor for `schnorr11`. -/
def schnorrExtract (_y _t c z c' z' : ZMod 11) : ZMod 11 :=
  (z - z') * (c - c')⁻¹

/-- Explicit special HVZK simulator for `schnorr11`. -/
noncomputable def schnorrSimulate (y c : ZMod 11) : PMF (ZMod 11 × ZMod 11) :=
  (PMF.uniformOfFintype (ZMod 11)).map fun z => (z * 2 - c * y, z)

theorem schnorr11_complete : schnorr11.Complete schnorrRel := by
  intro x y hxy c tz htz
  simp only [SigmaProtocol.transcript, schnorr11, PMF.map_comp, Function.comp_def,
    PMF.mem_support_map_iff] at htz
  obtain ⟨r, -, rfl⟩ := htz
  simp only [SigmaProtocol.Accepts, schnorr11, decide_eq_true_eq]
  rw [← hxy]
  ring

theorem schnorr11_specialSoundness :
    schnorr11.SpecialSoundness schnorrRel schnorrExtract := by
  intro y t c z c' z' hne hz hz'
  simp only [SigmaProtocol.Accepts, schnorr11, decide_eq_true_eq] at hz hz'
  have hsub : (z - z') * 2 = (c - c') * y := by
    calc (z - z') * 2 = z * 2 - z' * 2 := by ring
      _ = (t + c * y) - (t + c' * y) := by rw [hz, hz']
      _ = (c - c') * y := by ring
  have hne0 : c - c' ≠ 0 := sub_ne_zero.mpr hne
  change (z - z') * (c - c')⁻¹ * 2 = y
  calc (z - z') * (c - c')⁻¹ * 2 = (c - c')⁻¹ * ((z - z') * 2) := by ring
    _ = (c - c')⁻¹ * ((c - c') * y) := by rw [hsub]
    _ = ((c - c')⁻¹ * (c - c')) * y := by ring
    _ = 1 * y := by rw [inv_mul_cancel₀ hne0]
    _ = y := one_mul y

theorem schnorr11_specialHVZK : schnorr11.SpecialHVZK schnorrRel schnorrSimulate where
  accepts := by
    intro y c tz htz
    simp only [schnorrSimulate, PMF.mem_support_map_iff] at htz
    obtain ⟨z, -, rfl⟩ := htz
    simp only [SigmaProtocol.Accepts, schnorr11, decide_eq_true_eq]
    ring
  transcript_eq := by
    intro x y hxy c
    have hshift :
        (PMF.uniformOfFintype (ZMod 11)).map (Equiv.addRight (c * x)) =
          PMF.uniformOfFintype (ZMod 11) :=
      PMF.uniformOfFintype_map_equiv (Equiv.addRight (c * x))
    rw [schnorrSimulate, ← hshift, PMF.map_comp]
    simp only [SigmaProtocol.transcript, schnorr11, PMF.map_comp]
    congr 1
    funext r
    change ((r + c * x) * 2 - c * y, r + c * x) = (r * 2, r + c * x)
    rw [← hxy]
    exact Prod.ext (by ring) rfl

/-! ### Concrete transcripts and extraction (witness `7`, statement `7 * 2 = 3`) -/

example : schnorrRel 7 3 := by decide
example : schnorr11.Accepts 3 10 3 4 := by decide
example : schnorr11.Accepts 3 10 6 3 := by decide
example : ¬ schnorr11.Accepts 3 10 6 4 := by decide

/-- Witness extraction recovers `7` from the two accepting transcripts `(10, 3, 4)` and
`(10, 6, 3)`. -/
example : schnorrExtract 3 10 3 4 6 3 = 7 := by decide +kernel

/-- Special soundness certifies existence of a witness from the two transcripts. -/
example : ∃ x, schnorrRel x 3 :=
  schnorr11_specialSoundness.exists_witness (t := 10) (z := 4) (z' := 3)
    (by decide : (3 : ZMod 11) ≠ 6) (by decide) (by decide)

/-- The simulated conversation with a uniform challenge equals the honest conversation law. -/
example :
    schnorr11.conversation 7 3 = do
      let c ← PMF.uniformOfFintype (ZMod 11)
      let tz ← schnorrSimulate 3 c
      return (tz.1, c, tz.2) :=
  schnorr11_specialHVZK.conversation_eq (by decide)

end CslibTests.SigmaProtocol
