/-
Copyright (c) 2026 Tanner Duve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tanner Duve, Bhavik Mehta, Aleph Prover
-/

module

public import Cslib.Logics.LinearLogic.CLL.PhaseSemantics.Soundness
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Data.Set.Basic
import Mathlib.Algebra.Group.Idempotent
import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# Completeness for MALL via a phase model

This file constructs a canonical phase model and proves completeness for the
multiplicative-additive fragment of classical linear logic.

## Main definitions

* `CanonM`: the monoid of sequents
* `prSet`: the interpretation of propositions in the model
* `canonVal`: the distinguished valuation

## Main results

* `prSet_eq_orth`: truth sets are characterized by orthogonality
* `interpProp_canon_carrier`: semantic interpretation agrees with `prSet`
* `derivable_of_foldParr`: derivability of the folded formula implies derivability of the sequent
* `derivable_of_isValid_canonVal`: validity in the canonical model implies derivability for
  MALL sequents
* `derivable_of_isValid` (completeness): semantic validity implies derivability for MALL
  sequents

TODO: extend completeness from MALL to full CLL with exponentials. This
requires a more complex phase-model construction to account for `!` and `?`.

A future formulation of `PhaseSpace` over `AddCommMonoid` would let the canonical
model use sequents directly as its carrier.
-/

@[expose] public section

namespace Cslib.Logic.CLL

open scoped Pointwise
open PhaseSpace Logic InferenceSystem
open PhaseSpace.Fact Sequent

universe u

variable {Atom : Type u} {M : Type*} [PhaseSpace M]

/-- The canonical monoid for the completeness construction: sequents under multiset addition. -/
@[reducible] def CanonM (Atom : Type u) : Type u := Multiplicative (Sequent Atom)

/-- The truth set of a proposition: sequent contexts that make `a` provable. -/
def prSet (Atom : Type u) (a : Proposition Atom) : Set (CanonM Atom) :=
  {m | Derivable (a ::ₘ m.toAdd)}

theorem one_mem_prSet_iff {Atom : Type u} (a : Proposition Atom) :
    (1 : CanonM Atom) ∈ prSet Atom a ↔ Derivable ({a} : Sequent Atom) := by
  simp [prSet]

theorem prSet_top {Atom : Type u} : prSet Atom ⊤ = .univ := by
  ext m
  exact ⟨fun _ => trivial, fun _ => ⟨Proof.top⟩⟩

theorem prSet_with {Atom : Type u} (a b : Proposition Atom) :
    prSet Atom (a & b) = prSet Atom a ∩ prSet Atom b := by
  ext m
  simp only [prSet, Set.mem_ofPred_eq, Set.mem_inter_iff]
  exact ⟨fun ⟨p⟩ => ⟨⟨p.withInversion₁⟩, ⟨p.withInversion₂⟩⟩,
    fun ⟨⟨p⟩, ⟨q⟩⟩ => ⟨.with p q⟩⟩

/-- The bottom set of the canonical phase space: provable sequents. -/
def canonBot (Atom : Type u) : Set (CanonM Atom) :=
  {m | Derivable m.toAdd}

theorem prSet_bot {Atom : Type u} : prSet Atom ⊥ = canonBot Atom := by
  ext m
  exact ⟨fun ⟨p⟩ => ⟨p.botInversion⟩, fun ⟨p⟩ => ⟨p.bot⟩⟩

instance canonPhaseSpace (Atom : Type u) : PhaseSpace (CanonM Atom) where
  bot := canonBot Atom

@[simp] theorem canonPhaseSpace_bot :
    PhaseSpace.bot = canonBot Atom := rfl

/-- A singleton sequent `{a}` belongs to the truth set of `a⫠` by the axiom rule. -/
theorem singleton_mem_prSet_dual {Atom : Type u} (a : Proposition Atom) :
    (Multiplicative.ofAdd ({a} : Sequent Atom) : CanonM Atom) ∈ prSet Atom a⫠ :=
  ⟨@Proof.ax' Atom a⟩

theorem prSet_eq_orth {Atom : Type u} (a : Proposition Atom) :
    prSet Atom a = orthogonal (prSet Atom (Proposition.dual a)) := by
  ext m
  constructor
  · intro hm n hn
    simp only [canonPhaseSpace_bot]
    exact ⟨(toAdd_mul m n).symm ▸ hm.toDerivation.cut hn.toDerivation⟩
  · intro hm
    exact ⟨(hm _ (singleton_mem_prSet_dual a)).toDerivation.rwConclusion
      (by simp [toAdd_mul, add_comm])⟩

theorem prSet_dual_eq_orth {Atom : Type u} (a : Proposition Atom) :
    prSet Atom (Proposition.dual a) = orthogonal (prSet Atom a) := by
  rw [prSet_eq_orth a⫠, Proposition.dual_involution]

theorem prSet_oplus {Atom : Type u} (a b : Proposition Atom) :
    prSet Atom (a ⊕ b) = orthogonal (orthogonal (prSet Atom a ∪ prSet Atom b)) := by
  rw [prSet_eq_orth]
  congr 1
  simp_rw [Proposition.dual, prSet_with a⫠ b⫠, prSet_dual_eq_orth a, prSet_dual_eq_orth b]
  exact (orth_union _ _).symm

theorem prSet_parr {Atom : Type u} (a b : Proposition Atom) :
    prSet Atom (a ⅋ b) =
    orthogonal (prSet Atom (Proposition.dual a) * prSet Atom (Proposition.dual b)) := by
  ext m
  constructor
  · intro hm x hx
    rcases Set.mem_mul.mp hx with ⟨s, hs, t, ht, rfl⟩
    simp only [canonPhaseSpace_bot]
    have hab := Proof.parrInversion hm.toDerivation
    have hb : ⇓(b ::ₘ (m.toAdd + s.toAdd)) :=
      Proof.rwConclusion (by simp) (Proof.cut hab (hs : Derivable _).toDerivation)
    exact ⟨Proof.rwConclusion (by simp [toAdd_mul, add_assoc])
      (Proof.cut hb (ht : Derivable _).toDerivation)⟩
  · intro hm
    have hprov := hm _ (Set.mul_mem_mul (singleton_mem_prSet_dual a) (singleton_mem_prSet_dual b))
    exact ⟨Proof.parr (hprov.toDerivation.rwConclusion
      (by simp [toAdd_mul, add_comm, Multiset.singleton_add]))⟩

theorem prSet_tensor {Atom : Type u} (a b : Proposition Atom) :
    prSet Atom (a ⊗ b) =
    orthogonal (orthogonal (prSet Atom a * prSet Atom b)) := by
  rw [prSet_eq_orth (a ⊗ b)]
  simp_rw [Proposition.dual, prSet_parr, Proposition.dual_involution]

/-- The canonical valuation: interprets each atom via its dual's truth set. -/
def canonVal {Atom : Type u} (a : Atom) : Fact (CanonM Atom) :=
  dualFact (prSet Atom (Proposition.atomDual a))

theorem coe_canonVal (a : Atom) : (canonVal a : Set (CanonM Atom)) = prSet Atom (.atom a) :=
  (prSet_eq_orth (.atom a)).symm

theorem interpProp_list_foldr_parr
    (v : Atom → Fact M) (l : List (Proposition Atom)) :
    ⟦l.foldr (· ⅋ ·) ⊥⟧v = l.foldr (fun a acc => ⟦a⟧v ⅋ acc) ⊥ := by
  induction l <;> simp_all

theorem Sequent.toFact_eq_interpProp_foldParr
    (v : Atom → Fact M) (Γ : Sequent Atom) :
    Sequent.toFact v Γ = ⟦foldParr Γ⟧v := by
  rw [Sequent.toFact, foldParr, interpProp_list_foldr_parr, ← List.foldr_map,
      ← Multiset.coe_fold_r, ← Multiset.map_coe, Γ.coe_toList]

theorem interpProp_canon_carrier {Atom : Type u} (a : Proposition Atom)
    (ha : Proposition.IsMALL a) : (⟦a⟧canonVal : Set (CanonM Atom)) = prSet Atom a := by
  induction a with
  | atom a => exact coe_canonVal a
  | atomDual a =>
    rw [interpProp_atomDual, coe_neg, coe_canonVal]
    exact (prSet_dual_eq_orth (.atom a)).symm
  | one =>
    rw [interpProp, coe_one, canonPhaseSpace_bot, prSet_eq_orth .one]
    congrm $prSet_bot.symm⫠
  | zero =>
    rw [interpProp, coe_zero, prSet_eq_orth .zero]
    congrm $prSet_top.symm⫠
  | top => exact prSet_top.symm
  | bot => exact prSet_bot.symm
  | tensor _ _ iha ihb =>
    simp [tensor, dualFact_coe, iha ha.1, ihb ha.2, prSet_tensor]
  | parr _ _ iha ihb =>
    simp [parr, dualFact_coe, iha ha.1, ihb ha.2, prSet_parr, prSet_dual_eq_orth]
  | oplus _ _ iha ihb =>
    simp [oplus, dualFact_coe, iha ha.1, ihb ha.2, prSet_oplus]
  | «with» _ _ iha ihb => simp [withh, iha ha.1, ihb ha.2, prSet_with]
  | bang _ _ => exact False.elim ha
  | quest _ _ => exact False.elim ha

/-- In the canonical model, the interpretation of a MALL sequent is the truth set of
its par-fold. -/
theorem Sequent.toFact_canon_eq_prSet_foldParr {Atom : Type u} (Γ : Sequent Atom)
    (hMALL : IsMALL Γ) :
    (Sequent.toFact canonVal Γ : Set (CanonM Atom)) =
      prSet Atom (foldParr Γ) := by
  rw [Sequent.toFact_eq_interpProp_foldParr, interpProp_canon_carrier _ (foldParr_isMALL Γ hMALL)]

/-- A MALL sequent that is valid in the canonical model under `canonVal` is derivable. -/
theorem derivable_of_isValid_canonVal {Atom : Type u} {Γ : Sequent Atom} (hMALL : IsMALL Γ)
    (h : (Sequent.toFact canonVal Γ).IsValid) : Derivable Γ := by
  rw [Fact.IsValid, ← SetLike.mem_coe, Sequent.toFact_canon_eq_prSet_foldParr Γ hMALL,
    one_mem_prSet_iff] at h
  exact derivable_of_foldParr Γ h

/-- Completeness for MALL: a sequent valid in every phase space under every valuation is
derivable. -/
theorem derivable_of_isValid {Atom : Type u} {Γ : Sequent Atom} (hMALL : IsMALL Γ)
    (h : ∀ (M : Type u) [PhaseSpace M] (v : Atom → Fact M), (Sequent.toFact v Γ).IsValid) :
    Derivable Γ :=
  derivable_of_isValid_canonVal hMALL (h _ canonVal)

end Cslib.Logic.CLL
