/-
Copyright (c) 2026 Fabrizio Montesi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Montesi
-/

module

public import Cslib.Foundations.Semantics.LTS.Bisimulation

/-! # Isomorphisms of LTSs

An isomorphism between two LTSs `lts₁ : LTS State₁ Label` and `lts₂ : LTS State₂ Label` is a
bijection between their state types that preserves and reflects transitions.

## Main definitions

- `LTS.Iso lts₁ lts₂`: the type of isomorphisms between `lts₁` and `lts₂`.
- `LTS.reindex e`: lifts an equivalence `e` of state types to an equivalence of LTSs.
- `LTS.reindexIso lts e`: the isomorphism between `lts` and `lts.reindex e`.

## Notations

- `lts₁ ≃lts lts₂`: `LTS.Iso lts₁ lts₂`.

## Main statements

- `LTS.Iso.map_mTr_iff`: isomorphisms preserve and reflect multistep transitions.
- `LTS.Iso.isBisimulation`: the graph of an isomorphism is a bisimulation.
- `LTS.Iso.bisimilarity`: every state is bisimilar to its image under an isomorphism.
- `LTS.Iso.traceEq`: every state is trace equivalent to its image under an isomorphism.
-/

@[expose] public section

namespace Cslib.LTS

variable {State State₁ State₂ State₃ Label : Type*}
  {lts : LTS State Label} {lts₁ : LTS State₁ Label} {lts₂ : LTS State₂ Label}
  {lts₃ : LTS State₃ Label}

/-- An isomorphism between `lts₁` and `lts₂` is a bijection between their states that preserves
and reflects transitions. -/
structure Iso (lts₁ : LTS State₁ Label) (lts₂ : LTS State₂ Label) extends State₁ ≃ State₂ where
  /-- An isomorphism preserves and reflects transitions.

  Do not use this field directly: use `LTS.Iso.map_tr_iff` instead, which is stated in terms of
  the coercion of `LTS.Iso` to functions. -/
  map_tr_iff' {s : State₁} {μ : Label} {s' : State₁} :
    lts₂.Tr (toEquiv s) μ (toEquiv s') ↔ lts₁.Tr s μ s'

@[inherit_doc]
scoped infixl:25 " ≃lts " => Iso

namespace Iso

instance : EquivLike (lts₁ ≃lts lts₂) State₁ State₂ where
  coe e := e.toEquiv
  inv e := e.toEquiv.symm
  left_inv e := e.toEquiv.left_inv
  right_inv e := e.toEquiv.right_inv
  coe_injective' := by
    intro ⟨e₁, _⟩ ⟨e₂, _⟩ h _
    congr
    exact DFunLike.coe_injective h

@[simp]
theorem coe_toEquiv (e : lts₁ ≃lts lts₂) : (e.toEquiv : State₁ → State₂) = e := rfl

@[ext, grind ext]
theorem ext {e₁ e₂ : lts₁ ≃lts lts₂} (h : ∀ s, e₁ s = e₂ s) : e₁ = e₂ :=
  DFunLike.ext _ _ h

/-- An LTS isomorphism preserves and reflects transitions. -/
@[simp, grind =]
theorem map_tr_iff (e : lts₁ ≃lts lts₂) {s : State₁} {μ : Label} {s' : State₁} :
    lts₂.Tr (e s) μ (e s') ↔ lts₁.Tr s μ s' :=
  e.map_tr_iff'

/-! ## Isomorphisms form a groupoid -/

/-- The identity isomorphism. -/
@[refl]
def refl (lts : LTS State Label) : lts ≃lts lts where
  toEquiv := Equiv.refl State
  map_tr_iff' := Iff.rfl

/-- The inverse of an isomorphism. -/
@[symm]
def symm (e : lts₁ ≃lts lts₂) : lts₂ ≃lts lts₁ where
  toEquiv := e.toEquiv.symm
  map_tr_iff' {s μ s'} := by
    rw [← e.map_tr_iff]
    simp [← coe_toEquiv]

/-- The composition of two isomorphisms. -/
@[trans]
def trans (e₁ : lts₁ ≃lts lts₂) (e₂ : lts₂ ≃lts lts₃) : lts₁ ≃lts lts₃ where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_tr_iff' := e₂.map_tr_iff.trans e₁.map_tr_iff

@[simp, grind =]
theorem refl_apply (s : State) : Iso.refl lts s = s := rfl

@[simp, grind =]
theorem trans_apply (e₁ : lts₁ ≃lts lts₂) (e₂ : lts₂ ≃lts lts₃) (s : State₁) :
    e₁.trans e₂ s = e₂ (e₁ s) := rfl

@[simp, grind =]
theorem symm_apply_apply (e : lts₁ ≃lts lts₂) (s : State₁) : e.symm (e s) = s :=
  e.toEquiv.symm_apply_apply s

@[simp, grind =]
theorem apply_symm_apply (e : lts₁ ≃lts lts₂) (s : State₂) : e (e.symm s) = s :=
  e.toEquiv.apply_symm_apply s

@[simp, grind =]
theorem symm_symm (e : lts₁ ≃lts lts₂) : e.symm.symm = e := rfl

/-! ## Transitions and multistep transitions -/

/-- An isomorphism is a simulation map. -/
theorem isSimulationMap (e : lts₁ ≃lts lts₂) : IsSimulationMap lts₁ lts₂ e :=
  fun _ _ _ h => e.map_tr_iff.mpr h

/-- An isomorphism preserves and reflects multistep transitions. -/
@[simp, grind =]
theorem map_mTr_iff (e : lts₁ ≃lts lts₂) {s : State₁} {μs : List Label} {s' : State₁} :
    lts₂.MTr (e s) μs (e s') ↔ lts₁.MTr s μs s' := by
  refine ⟨fun h => ?_, e.isSimulationMap.sim_trace⟩
  grind [e.symm.isSimulationMap.sim_trace h]

/-! ## Isomorphisms are bisimulations -/

/-- The graph of an isomorphism is a bisimulation. -/
theorem isBisimulation (e : lts₁ ≃lts lts₂) :
    IsBisimulation lts₁ lts₂ (fun s₁ s₂ => s₂ = e s₁) := by
  rintro s₁ _ rfl μ
  refine ⟨fun s₁' _ => ⟨e s₁', ?_⟩, fun s₂' _ => ⟨e.symm s₂', ?_⟩⟩ <;> grind

/-- Every state is bisimilar to its image under an isomorphism. -/
theorem bisimilarity (e : lts₁ ≃lts lts₂) (s : State₁) : s ~[lts₁,lts₂] (e s) :=
  ⟨_, rfl, e.isBisimulation⟩

/-- Every state is trace equivalent to its image under an isomorphism. -/
theorem traceEq (e : lts₁ ≃lts lts₂) (s : State₁) : s ~tr[lts₁,lts₂] (e s) :=
  e.isBisimulation.traceEq rfl

end Iso

/-! ## Reindexing an LTS along an equivalence of state types -/

/-- Lifts an equivalence on states to an equivalence on LTSs. -/
def reindex (e : State₁ ≃ State₂) : LTS State₁ Label ≃ LTS State₂ Label where
  toFun lts := ⟨fun s μ t => lts.Tr (e.symm s) μ (e.symm t)⟩
  invFun lts := ⟨fun s μ t => lts.Tr (e s) μ (e t)⟩
  left_inv _ := by simp
  right_inv _ := by simp

@[simp]
theorem reindex_tr {e : State₁ ≃ State₂} {lts : LTS State₁ Label} {s t : State₂} {μ : Label} :
    (reindex e lts).Tr s μ t ↔ lts.Tr (e.symm s) μ (e.symm t) := .rfl

@[simp]
theorem reindex_refl (lts : LTS State Label) : reindex (Equiv.refl State) lts = lts := rfl

@[simp]
theorem symm_reindex (e : State₁ ≃ State₂) :
    (reindex (Label := Label) e).symm = reindex e.symm := rfl

@[simp]
theorem reindex_trans (e₁ : State₁ ≃ State₂) (e₂ : State₂ ≃ State₃) :
    reindex (Label := Label) (e₁.trans e₂) = (reindex e₁).trans (reindex e₂) := rfl

/-- An isomorphism is given by any equivalence of states that reindexes `lts₁` into `lts₂`. -/
def Iso.ofReindexEq {e : State₁ ≃ State₂} (h : reindex e lts₁ = lts₂) : lts₁ ≃lts lts₂ where
  toEquiv := e
  map_tr_iff' := by subst h; simp

@[simp, grind =]
theorem Iso.ofReindexEq_apply {e : State₁ ≃ State₂} (h : reindex e lts₁ = lts₂) (s : State₁) :
    Iso.ofReindexEq h s = e s := rfl

/-- Reindexing along the underlying equivalence of an isomorphism `lts₁ ≃lts lts₂` gives
`lts₂`. -/
theorem Iso.reindex_eq (e : lts₁ ≃lts lts₂) : reindex e.toEquiv lts₁ = lts₂ := by
  ext
  exact e.symm.map_tr_iff

/-- An LTS is isomorphic to any of its reindexings. -/
def reindexIso (lts : LTS State₁ Label) (e : State₁ ≃ State₂) : lts ≃lts reindex e lts :=
  Iso.ofReindexEq rfl

@[simp, grind =]
theorem reindexIso_apply (lts : LTS State₁ Label) (e : State₁ ≃ State₂) (s : State₁) :
    lts.reindexIso e s = e s := rfl

@[simp]
theorem reindexIso_toEquiv (lts : LTS State₁ Label) (e : State₁ ≃ State₂) :
    (lts.reindexIso e).toEquiv = e := rfl

end Cslib.LTS
