/-
Copyright (c) 2025 Fabrizio Montesi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Montesi
-/

module

public import Cslib.Foundations.Semantics.FLTS.FLTSToLTS
public import Cslib.Foundations.Semantics.LTS.SetImage
public import Cslib.Foundations.Semantics.LTS.Total

/-! # Converting from `LTS` to `FLTS` -/

@[expose] public section

variable {State Label : Type*}

namespace Cslib.LTS

/-- Converts an `LTS` that is `Functional` into an `FLTS` with the same states. -/
noncomputable def toFLTS (lts : LTS State Label) [lts.Functional] : FLTS State Label :=
  lts.chooseFLTS

variable {lts : LTS State Label}

/-- The transition function of `LTS.toFLTS` follows the transitions of the original `LTS`. -/
@[scoped grind .]
theorem toFLTS_tr [lts.Functional] (s : State) (μ : Label) :
    lts.Tr s μ (lts.toFLTS.tr s μ) :=
  Total.chooseFLTS lts s μ

/-- Characterisation of the transition function of `LTS.toFLTS`. -/
@[scoped grind =_]
theorem toFLTS_tr_eq_iff [lts.Functional] {s s' : State} {μ : Label} :
    lts.toFLTS.tr s μ = s' ↔ lts.Tr s μ s' :=
  ⟨fun h => h ▸ toFLTS_tr s μ, Deterministic.eq_of_tr (toFLTS_tr s μ)⟩

@[simp, scoped grind =]
theorem toFLTS_toLTS [lts.Functional] : lts.toFLTS.toLTS = lts := by
  ext
  exact toFLTS_tr_eq_iff

end Cslib.LTS

namespace Cslib.FLTS

@[simp, scoped grind =]
theorem toLTS_toFLTS (flts : FLTS State Label) : flts.toLTS.toFLTS = flts := by
  ext s μ
  exact LTS.toFLTS_tr_eq_iff.mpr rfl

end Cslib.FLTS

namespace Cslib.LTS

variable {lts : LTS State Label}

/-- Functional `LTS`s and `FLTS`s are equivalent. This proves that `FLTS` is just a convenient
representation of a functional LTS. -/
noncomputable def functionalEquivFLTS :
    {lts : LTS State Label // lts.Functional} ≃ FLTS State Label where
  toFun lts := have := lts.property; lts.val.toFLTS
  invFun flts := ⟨flts.toLTS, inferInstance⟩
  left_inv lts := have := lts.property; Subtype.ext toFLTS_toLTS
  right_inv := FLTS.toLTS_toFLTS

@[simp]
theorem functionalEquivFLTS_apply (lts : LTS State Label) [h : lts.Functional] :
    functionalEquivFLTS ⟨lts, h⟩ = lts.toFLTS := rfl

@[simp]
theorem functionalEquivFLTS_symm_apply (flts : FLTS State Label) :
    (functionalEquivFLTS.symm flts : LTS State Label) = flts.toLTS := rfl

/-- The subset construction, presented as an `FLTS`: a set of states moves along `μ` to its
`μ`-image. -/
@[scoped grind =]
def toSubsetFLTS (lts : LTS State Label) : FLTS (Set State) Label where
  tr := lts.setImage

@[simp, scoped grind =]
theorem toSubsetFLTS_toLTS : lts.toSubsetFLTS.toLTS = lts.toSubsetLTS := rfl

@[simp, scoped grind =]
theorem toSubsetLTS_toFLTS : lts.toSubsetLTS.toFLTS = lts.toSubsetFLTS := by
  ext S μ : 3
  exact toFLTS_tr_eq_iff.mpr (toSubsetLTS_tr.mpr rfl)

/-- Characterisation of transitions in `LTS.toSubsetFLTS` wrt transitions in the original `LTS`. -/
@[scoped grind =]
theorem toSubsetFLTS_mem_tr {S : Set State} {s' : State} {μ : Label} :
    s' ∈ lts.toSubsetFLTS.tr S μ ↔ ∃ s ∈ S, lts.Tr s μ s' := by
  simp only [LTS.toSubsetFLTS, LTS.setImage, Set.mem_iUnion, exists_prop]
  grind

/-- Characterisation of multistep transitions in `LTS.toSubsetFLTS` wrt multistep transitions in
the original `LTS`. -/
@[scoped grind =]
theorem toSubsetFLTS_mem_mtr {S : Set State} {s' : State} {μs : List Label} :
    s' ∈ lts.toSubsetFLTS.mtr S μs ↔ ∃ s ∈ S, lts.MTr s μs s' :=
  ⟨by grind [FLTS.mtr], by grind [FLTS.mtr]⟩

/-- Characterisation of multistep transitions in `LTS.toSubsetFLTS` as image transitions in
`LTS`. -/
@[scoped grind =]
theorem toSubsetFLTS_mtr_setImageMultistep : lts.toSubsetFLTS.mtr = lts.setImageMultistep := by
  grind

end Cslib.LTS
