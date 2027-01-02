/-
Copyright (c) 2026 Thomas Waring. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Waring
-/

module

public import Cslib.Init
public import Mathlib.Order.PrimeSeparator

/-! # Auxilliary results for `Order.PFilter`

Many of these results will be superceded if
[Mathlib PR #34855](https://github.com/leanprover-community/mathlib4/pull/34855) using `to_dual`
for `Order.Ideal` and `Order.PFilter` is merged.
-/

@[expose] public section

namespace Order.PFilter

lemma mem_principal_self {α : Type*} [Preorder α] (a : α) : a ∈ PFilter.principal a :=
  PFilter.mem_principal.mpr le_rfl

lemma IsPrime.bot_notMem {α : Type*} [Preorder α] [OrderBot α] {F : PFilter α}
    (hF : F.IsPrime) : ⊥ ∉ F := Set.notMem_of_mem_compl hF.compl_ideal.toIdeal.bot_mem

lemma IsPrime.mem_or_mem {α : Type*} [SemilatticeSup α] {F : PFilter α}
    (hF : F.IsPrime) {a b : α} (h : a ⊔ b ∈ F) : a ∈ F ∨ b ∈ F := by
  contrapose! h
  exact hF.compl_ideal.toIdeal.sup_mem_iff.mpr h

lemma IsPrime.sup_mem_iff {α : Type*} [SemilatticeSup α] {F : PFilter α}
    (hF : F.IsPrime) {a b : α} : a ⊔ b ∈ F ↔ a ∈ F ∨ b ∈ F :=
  ⟨hF.mem_or_mem, Or.rec (F.mem_of_le le_sup_left) (F.mem_of_le le_sup_right)⟩

section Lattice

variable {α : Type*} [SemilatticeInf α] [IsDirectedOrder α]

instance instLattice : Lattice (PFilter α) where
  sup F G := ⟨F.dual ⊔ G.dual⟩
  le_sup_left F _ := le_sup_left (a := F.dual)
  le_sup_right F _ := le_sup_right (a := F.dual)
  sup_le F _ _ := sup_le (a := F.dual)
  inf F G := ⟨F.dual ⊓ G.dual⟩
  inf_le_left F _ := inf_le_left (a := F.dual)
  inf_le_right F _ := inf_le_right (a := F.dual)
  le_inf F _ _ := le_inf (c := F.dual)

@[simp] lemma sup_coe {F G : PFilter α} :
    ((F ⊔ G : PFilter α) : Set α) = {x : α | ∃ a ∈ F, ∃ b ∈ G, a ⊓ b ≤ x} := rfl

@[simp] lemma inf_coe {F G : PFilter α} : ((F ⊓ G : PFilter α) : Set α) = (F : Set α) ∩ G := rfl

@[simp] lemma mem_sup {F G : PFilter α} {x : α} : x ∈ F ⊔ G ↔ ∃ a ∈ F, ∃ b ∈ G, a ⊓ b ≤ x := .rfl

@[simp] lemma mem_inf {F G : PFilter α} {x : α} : x ∈ F ⊓ G ↔ x ∈ F ∧ x ∈ G := .rfl

end Lattice

lemma mem_top {α : Type*} [Preorder α] [OrderBot α] (a : α) : a ∈ (⊤ : PFilter α) :=
  Set.mem_univ a

lemma bot_eq_principal {α : Type*} [Preorder α] [OrderTop α] :
  (⊥ : PFilter α) = principal ⊤ := rfl

lemma mem_bot_iff {α : Type*} [PartialOrder α] [OrderTop α] {a : α} :
  a ∈ (⊥ : PFilter α) ↔ a = ⊤ := by rw [bot_eq_principal, mem_principal, top_le_iff]

lemma mem_sup_principal {α : Type*} [Lattice α] {F : PFilter α} {a b : α} :
    b ∈ F ⊔ .principal a ↔ ∃ c ∈ F, c ⊓ a ≤ b := by
  simp only [mem_sup, mem_principal]
  refine ⟨?_, fun ⟨x, hx, hle⟩ ↦ ⟨x, hx, a, le_rfl, hle⟩⟩
  intro ⟨x, hx, y, hy, hle⟩
  use x, hx
  grw [hy, hle]

lemma disjoint_idealPrincipal_iff {α : Type*} [Preorder α] {F : PFilter α} {a : α} :
    Disjoint (F : Set α) (Ideal.principal a) ↔ a ∉ F := by
  contrapose
  rw [Set.not_disjoint_iff]
  refine ⟨fun ⟨b, hbF, hba⟩ ↦ F.mem_of_le hba hbF, fun h ↦ ⟨a, h, mem_principal_self a⟩⟩

open Classical in
noncomputable def IsPrime.boundedLatticeHomBool {α : Type*} [Lattice α] [BoundedOrder α]
    {F : PFilter α} (hF : F.IsPrime) : BoundedLatticeHom α Bool where
  toFun a := decide (a ∈ F)
  map_sup' := by simp [hF.sup_mem_iff]
  map_inf' a b := by simp
  map_top' := by simp
  map_bot' := by simpa using hF.bot_notMem

open Classical in
@[simp]
lemma IsPrime.boundedLatticeHomBool_eq_true {α : Type*} [Lattice α] [BoundedOrder α]
    {F : PFilter α} (hF : F.IsPrime) (a : α) : hF.boundedLatticeHomBool a = true ↔ a ∈ F :=
  decide_eq_true_iff

open Classical in
@[simp]
lemma IsPrime.boundedLatticeHomBool_eq_false {α : Type*} [Lattice α] [BoundedOrder α]
    {F : PFilter α} (hF : F.IsPrime) (a : α) : hF.boundedLatticeHomBool a = false ↔ a ∉ F :=
  decide_eq_false_iff_not

end Order.PFilter

open Order PFilter

theorem DistribLattice.exists_prime_pair_of_disjoint {α : Type*} [DistribLattice α] {I : Ideal α}
    {F : PFilter α} (h : Disjoint (I : Set α) F) :
      ∃ (P : Ideal.PrimePair α), I ≤ P.I ∧ F ≤ P.F := by
  obtain ⟨J, ⟨hF⟩, hle, hdisj⟩ := DistribLattice.prime_ideal_of_disjoint_filter_ideal h.symm
  exact ⟨⟨J, hF.toPFilter, isCompl_compl⟩, hle, Set.subset_compl_iff_disjoint_right.mpr hdisj⟩

theorem DistribLattice.exists_pfilter_isPrime_notMem {α : Type*} [DistribLattice α] {a : α}
    {F : PFilter α} (h : a ∉ F) : ∃ F' : PFilter α, F'.IsPrime ∧ F ≤ F' ∧ a ∉ F' := by
  simp_rw [← disjoint_idealPrincipal_iff] at h ⊢
  obtain ⟨P, haP, hFP⟩ := exists_prime_pair_of_disjoint h.symm
  exact ⟨P.F, P.F_isPrime, hFP, P.disjoint.symm.mono_right haP⟩

lemma DistribLattice.not_le_iff_exists_pfilter_isPrime {α : Type*} [DistribLattice α]
    {a b : α} : ¬ a ≤ b ↔ ∃ (F : PFilter α), F.IsPrime ∧ a ∈ F ∧ b ∉ F := by
  constructor
  · intro h
    obtain ⟨F, hF, ha, hb⟩ := exists_pfilter_isPrime_notMem (show b ∉ principal a from h)
    exact ⟨F, hF, mem_of_mem_of_le (mem_principal_self a) ha, hb⟩
  · intro ⟨F, _, ha, hb⟩ hle
    exact hb <| F.mem_of_le hle ha

theorem DistribLattice.eq_top_of_forall_pfilter_isPrime_mem {α : Type*} [DistribLattice α]
    [OrderTop α] {a : α} (ha : ∀ F : PFilter α, F.IsPrime → a ∈ F) : a = ⊤ := by
  contrapose! ha
  obtain ⟨F, hF, _, ha⟩ := exists_pfilter_isPrime_notMem fun h ↦ ha <| mem_bot_iff.mp h
  exact ⟨F, hF, ha⟩

theorem GeneralizedHeytingAlgebra.himp_mem_pfilter_iff {α : Type*} [GeneralizedHeytingAlgebra α]
    {a b : α} {F : PFilter α} :
    a ⇨ b ∈ F ↔ ∀ (G : PFilter α), G.IsPrime → F ≤ G → a ∈ G → b ∈ G := by
  constructor
  · intro h G hG hle ha
    exact G.mem_of_le inf_himp_le <| G.inf_mem ha (mem_of_mem_of_le h hle)
  · intro h
    by_contra hmem
    have : b ∉ F ⊔ principal a := by
      simp_rw [mem_sup_principal, ← le_himp_iff]
      exact fun ⟨c, hcF, hc⟩ ↦ hmem <| mem_of_le hc hcF
    obtain ⟨G, hG, hle, hb⟩ := DistribLattice.exists_pfilter_isPrime_notMem this
    exact hb <| h G hG (le_sup_left.trans hle)
      (mem_of_mem_of_le (mem_principal_self a) (le_sup_right.trans hle))
