/-
Copyright (c) 2026 Ido Ram & Roi Tiefenbrunn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ido Ram & Roi Tiefenbrunn
-/

import Cslib.Computability.Automata.DOCN.Basic
import Cslib.Foundations.Semantics.FLTS.Basic
import Cslib.Computability.Languages.MyhillNerode

namespace CslibTests

open Cslib.Automata
open Cslib

-- Define alphabet
inductive S
  | a
  | b
deriving DecidableEq, Repr

-- Define States
inductive Q
  | qa
  | qb
  | qsink
deriving DecidableEq, Repr

-- Define Automata via tr and states
def anbm : DOCN.FinAcc Q S where
  tr := fun
    | .qa, .a => (.qa, SignType.pos)
    | .qa, .b => (.qb, SignType.neg)
    | .qb, .b => (.qb, SignType.neg)
    | _, _ => (.qsink, SignType.zero)
  start := .qa
  accept := {.qa, .qb}

-- Run Automata on words using Acceptor instance
example : Acceptor.Accepts anbm [.a, .a, .b] := by
  simp [Acceptor.Accepts, anbm, DOCN.toNatFLTS, FLTS.mtr]

example : ¬ Acceptor.Accepts anbm [.a, .b, .b] := by
  simp [Acceptor.Accepts, anbm, DOCN.toNatFLTS, FLTS.mtr]

def anbm_lang : Language S := {w | ∃ n m, n≥m ∧ w = List.replicate n .a ++ List.replicate m .b}

theorem accumulating_a (n : Nat)
    : anbm.toNatFLTS.mtr (some (.qa, 0)) (List.replicate n .a) = some (.qa, n) := by
  induction n with
  | zero => simp
  | succ m ih =>
    simp [List.replicate_succ', ih]
    simp [anbm, DOCN.toNatFLTS]
    grind

theorem spending_b (n m : Nat) (mpos : m ≥ 1) (h : n ≥ m)
    : anbm.toNatFLTS.mtr (some (.qa, n)) (List.replicate m .b) = some (.qb, n - m) := by
  induction m, mpos using Nat.le_induction with
  | base => simp [anbm, DOCN.toNatFLTS, FLTS.mtr]; grind
  | succ k hk ih =>
    specialize ih (by exact Nat.le_of_succ_le h)
    simp [List.replicate_succ', ih]
    simp [anbm, DOCN.toNatFLTS]
    grind

theorem stays_in_qa
    (w : List S) (c : Nat) (h : anbm.toNatFLTS.mtr (some (.qa, 0)) w = some (.qa, c))
    : w = List.replicate c .a := by
  induction w using List.reverseRecOn generalizing c with
  | nil => simp [anbm] at *; simp [h]
  | append_singleton head tail ih =>
    simp only [FLTS.mtr_append_eq] at h
    have headsome := anbm.out_some_in_some (by exact Option.isSome_of_mem h)
    simp only [Option.isSome_iff_exists, Prod.exists] at headsome
    obtain ⟨q, c', headsome⟩ := headsome
    specialize ih c'
    simp only [headsome, Option.some.injEq, Prod.mk.injEq, and_true] at h ih
    cases q
    · simp at ih
      cases tail with
      | a =>
        have : c = c' + 1 := by
          simp [anbm, FLTS.mtr, DOCN.toNatFLTS] at h
          grind
        subst c
        subst head
        exact Eq.symm List.replicate_succ'
      | b => simp [anbm, FLTS.mtr, DOCN.toNatFLTS] at h
    · simp [FLTS.mtr, anbm] at h
      cases tail <;> simp [DOCN.toNatFLTS] at h
    · simp [FLTS.mtr, anbm] at h
      cases tail <;> simp [DOCN.toNatFLTS] at h

theorem cannot_go_from_qb_to_qa
    (w : List S) (c c' : Nat) (h : anbm.toNatFLTS.mtr (some (.qb, c)) w = some (.qa, c'))
    : False := by
  induction w using List.reverseRecOn generalizing c c' with
  | nil => simp at h
  | append_singleton head tail ih =>
    simp only [FLTS.mtr_append_eq] at h
    have := anbm.out_some_in_some (by exact Option.isSome_of_mem h)
    simp only [Option.isSome_iff_exists, Prod.exists] at this
    obtain ⟨q1, c1, headsome⟩ := this
    rw [headsome] at h
    simp only [FLTS.mtr, List.foldl_cons, List.foldl_nil] at h
    cases q1 with
    | qa => grind
    | qb => cases tail <;> simp [anbm, DOCN.toNatFLTS] at h
    | qsink => simp [anbm, DOCN.toNatFLTS] at h

theorem counter_decreases_from_b
    (w : List S) (q : Q) (c c' : Nat) (h : anbm.toNatFLTS.mtr (some (Q.qb, c)) w = some (q, c'))
    : c' ≤ c := by
  induction w using List.reverseRecOn generalizing q c' with
  | nil => simp [anbm] at h; grind
  | append_singleton head tail ih =>
    simp only [FLTS.mtr_append_eq] at h
    have := anbm.out_some_in_some (by exact Option.isSome_of_mem h)
    simp only [Option.isSome_iff_exists, Prod.exists] at this
    obtain ⟨q1, c1, headsome⟩ := this
    rw [headsome] at h
    simp only [FLTS.mtr, List.foldl_cons, List.foldl_nil] at h
    cases q1 with
    | qa => exact (cannot_go_from_qb_to_qa head c c1 headsome).elim
    | qb => cases tail <;> (simp [anbm, DOCN.toNatFLTS] at h; grind)
    | qsink => simp [anbm, DOCN.toNatFLTS] at h; grind

theorem stays_in_qb
    (w : List S) (c c' : Nat) (h : anbm.toNatFLTS.mtr (some (.qb, c)) w = some (.qb, c'))
    : w = List.replicate (c - c') .b := by
  induction w using List.reverseRecOn generalizing c c' with
  | nil => simp_all
  | append_singleton head tail ih =>
    simp only [FLTS.mtr_append_eq] at h
    have := anbm.out_some_in_some (by exact Option.isSome_of_mem h)
    simp only [Option.isSome_iff_exists, Prod.exists] at this
    obtain ⟨q1, c1, headsome⟩ := this
    rw [headsome] at h
    simp only [FLTS.mtr, DOCN.toNatFLTS, List.foldl_cons, List.foldl_nil,
        Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq]
      at h
    cases tail with
    | a => simp [anbm] at h; cases q1 <;> grind /- impossible -/
    | b =>
      simp only [anbm, SignType.pos_eq_one, SignType.neg_eq_neg_one, SignType.zero_eq_zero] at h
      specialize ih c c1
      cases q1 with
      | qa => exact (cannot_go_from_qb_to_qa head c c1 headsome).elim
      | qb =>
        specialize ih headsome
        have := counter_decreases_from_b head .qb c c1 headsome
        simp only [SignType.coe_neg, SignType.coe_one, Int.reduceNeg, le_add_neg_iff_add_le,
            zero_add, true_and]
          at h
        have : c' = c1 - 1 := by grind
        subst head c'
        have : c - (c1 - 1) = c - c1 + 1 := by grind
        rw [this]
        exact Eq.symm List.replicate_succ'
      | qsink => simp at h

theorem from_a_to_b
    (w : List S) (c : Nat) (h : anbm.toNatFLTS.mtr (some (Q.qa, 0)) w = some (Q.qb, c))
    : ∃ (w1 w2 : List S) (c' c'' : Nat),
      w = w1 ++ [.b] ++ w2 ∧ anbm.toNatFLTS.mtr (some (Q.qa, 0)) w1 = some (Q.qa, c') ∧ c' ≥ 1
        ∧ anbm.toNatFLTS.mtr (some (Q.qb, c' - 1)) w2 = some (Q.qb, c'') := by
  induction w using List.reverseRecOn generalizing c with
  | nil => simp_all
  | append_singleton head tail ih =>
    simp only [FLTS.mtr_append_eq] at h
    have := anbm.out_some_in_some (by exact Option.isSome_of_mem h)
    simp only [Option.isSome_iff_exists, Prod.exists] at this
    obtain ⟨q1, c1, headsome⟩ := this
    rw [headsome] at h
    simp only [FLTS.mtr, List.foldl_cons, List.foldl_nil] at h
    cases q1 with
    | qa =>
      have := stays_in_qa head c1 headsome
      use head
      use []
      cases tail with
      | a =>
        simp only [DOCN.toNatFLTS, anbm, SignType.pos_eq_one, SignType.neg_eq_neg_one,
            SignType.zero_eq_zero, SignType.coe_one, Int.toNat_natCast_add_one]
          at h
        by_cases h : 0 ≤ c1 + 1 <;> grind
      | b =>
        simp_all
        simp [anbm, DOCN.toNatFLTS] at h
        grind
    | qb =>
      specialize ih c1
      have ih := ih headsome
      obtain ⟨w1, w2, c', c'', ih⟩ := ih
      use w1
      use (w2 ++ [tail])
      simp_all only [List.append_assoc, List.cons_append, List.nil_append, ge_iff_le,
        exists_and_left, Option.some.injEq, Prod.mk.injEq, true_and, FLTS.mtr_concat_eq,
        exists_eq_left', forall_const]
      have h := Option.mem_def.mp h
      have := counter_decreases_from_b [tail] .qb c1 c h
      use c
      have : c1 = c'' := by
        have : w1 ++ S.b :: w2 = w1 ++ [S.b] ++ w2 := by grind
        rw [this] at headsome
        simp only [FLTS.mtr_append_eq] at headsome
        have : anbm.toNatFLTS.mtr (some (Q.qa, 0)) w1 = some (Q.qa, c') := by grind
        rw [this] at headsome
        have : anbm.toNatFLTS.mtr (some (Q.qa, c')) [S.b] = some (Q.qb, c' - 1) := by
          simp [FLTS.mtr, anbm, DOCN.toNatFLTS]; grind
        grind
      grind
    | qsink => simp [anbm, DOCN.toNatFLTS] at h

theorem a_n_b_m_language : Acceptor.language anbm = anbm_lang := by
  simp only [Acceptor.language, anbm_lang]
  ext w
  constructor
  · intro wacc
    have h : Acceptor.Accepts anbm w := wacc
    clear wacc
    change ∃ n m, n ≥ m ∧ w = List.replicate n S.a ++ List.replicate m S.b
    have valid := anbm.accepts_valid w h
    simp only [Option.isSome_iff_exists, Prod.exists] at valid
    obtain ⟨q, c, valid⟩ := valid
    simp only [Acceptor.Accepts, valid] at h
    simp only [anbm, SignType.pos_eq_one, SignType.neg_eq_neg_one, SignType.zero_eq_zero,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      at h
    cases h with
    | inl hq =>
      simp only [show anbm.start = Q.qa from rfl, hq] at valid
      have := stays_in_qa w c valid
      use c
      use 0
      simp [this]
    | inr hq =>
      simp only [show anbm.start = Q.qa from rfl, hq] at valid
      have := from_a_to_b w c valid
      obtain ⟨w1, w2, c', c'', a_to_b_transition⟩ := this
      use w1.length
      use w2.length+1
      have := stays_in_qa w1
      have := stays_in_qb w2
      grind
  · intro wlang
    obtain ⟨n, m, hnm, h_w⟩ := wlang
    change Acceptor.Accepts anbm w
    simp [Acceptor.Accepts]
    have a_acc := accumulating_a n
    simp only [show anbm.start = Q.qa from rfl, show anbm.accept = {Q.qa, Q.qb} from rfl]
    by_cases mpos : m ≥ 1
    · have b_acc := spending_b n m mpos hnm
      subst w
      simp [FLTS.mtr_append_eq, a_acc, b_acc]
    · simp at mpos
      subst m
      simp only [List.replicate_zero, List.append_nil] at h_w
      rw [← h_w] at a_acc
      simp [a_acc]

theorem anbm_not_regular : ¬anbm_lang.IsRegular := by
  simp only [Language.IsRegular.iff_finite_nerodeQuotient]
  by_contra
  apply not_injective_infinite_finite (fun n : Nat =>
    (Quotient.mk anbm_lang.NerodeCongruence.eq (List.replicate n S.a)))
  intro i j hij
  simp only at hij
  by_contra
  wlog h : i < j generalizing i j with H
  · specialize @H j i
    grind
  · let z := List.replicate j S.b
    let w1 := List.replicate i S.a
    let w2 := List.replicate j S.a
    have hz : z = List.replicate j S.b := by rfl
    have hw1 : w1 = List.replicate i S.a := by rfl
    have hw2 : w2 = List.replicate j S.a := by rfl
    rw [← hw1, ← hw2] at hij
    have acc : w2 ++ z ∈ anbm_lang := by
      simp only [anbm_lang, ge_iff_le, hw2, hz]
      exact ⟨j, j, le_rfl, rfl⟩
    have rej : w1 ++ z ∉ anbm_lang := by
      simp only [anbm_lang, ge_iff_le, hw1, hz]
      intro ⟨n, m, hmn, h⟩
      have ha := congrArg (List.count S.a) h
      have hb := congrArg (List.count S.b) h
      grind
    have weq : ∀ z, w1 ++ z ∈ anbm_lang ↔ w2 ++ z ∈ anbm_lang := Quotient.exact hij
    specialize weq z
    grind

end CslibTests
