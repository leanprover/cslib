/-
Copyright (c) 2025 David Wegmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Wegmann
-/


module

public import Cslib.Languages.LambdaCalculus.LocallyNameless.Untyped.FullBeta

import Cslib.Foundations.Relation.Attr

/-! Multiple application for untyped lambda calculus. -/

set_option linter.unusedDecidableInType false

@[expose] public section

namespace Cslib

universe u

variable {Var : Type u}

namespace LambdaCalculus.LocallyNameless.Untyped.Term

/-- multiApp f [x₁, x₂, ..., xₙ] applies the arguments x₁, x₂, ..., xₙ
    to f in left-associative order, i.e. as (((f x₁) x₂) ... xₙ). -/
@[simp, scoped grind =]
def multiApp (f : Term Var) : List (Term Var) → Term Var
| []      => f
| a :: as => multiApp (app f a) as

/-- A list of arguments performs a single reduction step

    [x₁, ..., xᵢ ..., xₙ] ⭢βᶠ [x₁, ..., xᵢ', ..., xₙ]

    if one of the arguments performs a single step xᵢ ⭢βᶠ xᵢ'
    and the rest of the arguments are locally closed. -/
@[scoped grind, reduction_sys "lβᶠ"]
inductive ListFullBeta : List (Term Var) → List (Term Var) → Prop where
/-- head of the list performs a single reduction step, the rest are locally closed -/
| step : N ⭢βᶠ N' → (∀ N ∈ Ns, LC N) → ListFullBeta (N :: Ns) (N' :: Ns)
/-- given a list that already contains a step, we can add locally closed terms to the front -/
| cons : LC N → ListFullBeta Ns Ns' → ListFullBeta (N :: Ns) (N :: Ns')

variable {M M' : Term Var} {Ns Ns' : List (Term Var)}

lemma multiApp_tail {N} : (M.multiApp (Ns ++ [N])) = (M.multiApp Ns).app  N:= by
  induction Ns generalizing M with
  | nil => grind
  | cons head tail ih => rw [List.cons_append]; apply ih

/-- A term resulting from a multi-application is locally closed if
    and only if the leftmost term and all arguments applied to it are locally closed -/
@[scoped grind ←]
lemma multiApp_lc : LC (M.multiApp Ns) ↔ LC M ∧ (∀ N ∈ Ns, LC N) := by
  #adaptation_note
  /-- lean4#16147 replaced the `grind` option `splits`, which capped the depth of the
  search tree, with `branches`, which caps its total size. This goal splits broadly
  rather than deeply and needs about 1250 branches, above the default of 1024. -/
  induction Ns generalizing M with grind (branches := 2048) [cases LC]

/-- Just like ordinary beta reduction, the left-hand side
    of a multi-application step is locally closed -/
@[scoped grind ←]
lemma step_multiApp_l (steps : M ⭢βᶠ M') (lc_Ns : ∀ N ∈ Ns, LC N) :
    M.multiApp Ns ⭢βᶠ M'.multiApp Ns := by
  #adaptation_note
  /-- A grind regression found moving to nightly-2026-10-01 (changes from lean#15420):
  this goal now needs more E-matching rounds. -/
  induction Ns generalizing M M' with grind (ematch := 7)

/-- Congruence lemma for multi reduction of the left most term of a multi-application -/
lemma steps_multiApp_l (steps : M ↠βᶠ M') (lc_Ns : ∀ N ∈ Ns, LC N) :
    M.multiApp Ns ↠βᶠ M'.multiApp Ns := by
  induction steps <;> grind

/-- Congruence lemma for single reduction of one of the arguments of a multi-application -/
@[scoped grind ←]
lemma step_multiApp_r (steps : Ns ⭢lβᶠ Ns') (lc_M : LC M) : M.multiApp Ns ⭢βᶠ M.multiApp Ns' := by
  induction steps generalizing M <;> grind

/-- Congruence lemma for multiple reduction of one of the arguments of a multi-application -/
lemma steps_multiApp_r (steps : Ns ↠lβᶠ Ns') (lc_M : LC M) : M.multiApp Ns ↠βᶠ M.multiApp Ns' := by
  induction steps <;> grind

/-- Reducing the head argument of an argument list yields a single argument-list step. -/
lemma listFullBeta_cons_head (h : M ⭢βᶠ M') (h_lc : ∀ N ∈ Ns, LC N) :
    (M :: Ns) ⭢lβᶠ (M' :: Ns) :=
  .step h h_lc

/-- Prepending a locally closed argument preserves a single argument-list step. -/
lemma listFullBeta_cons_tail (h : Ns ⭢lβᶠ Ns') (lc_M : LC M) :
    (M :: Ns) ⭢lβᶠ (M :: Ns') :=
  .cons lc_M h

/-- Multi-step congruence for the head of an argument list. -/
lemma listFullBeta_steps_cons_head (h : M ↠βᶠ M') (h_lc : ∀ N ∈ Ns, LC N) :
    (M :: Ns) ↠lβᶠ (M' :: Ns) := by
  induction h with
  | refl => rfl
  | tail _ step ih => exact ih.tail (.step step h_lc)

/-- Multi-step congruence for the tail of an argument list. -/
lemma listFullBeta_steps_cons_tail (h : Ns ↠lβᶠ Ns') (lc_M : LC M) :
    (M :: Ns) ↠lβᶠ (M :: Ns') := by
  induction h with
  | refl => rfl
  | tail _ step ih => exact ih.tail (.cons lc_M step)

/-- Prepending a list of locally closed arguments preserves a single argument-list step. -/
lemma listFullBeta_append_r (h : Ns ⭢lβᶠ Ns') (h_lc : ∀ M ∈ l, LC M) :
    (l ++ Ns) ⭢lβᶠ (l ++ Ns') := by
  induction l using List.reverseRecOn generalizing Ns Ns' with grind

@[deprecated (since := "2026-11-18")] alias listFullBeta_cons_r := listFullBeta_append_r

/-- Appending a list of locally closed arguments preserves a single argument-list step. -/
lemma listFullBeta_append_l (h : Ns ⭢lβᶠ Ns') (h_lc : ∀ M ∈ l, LC M) :
    (Ns ++ l) ⭢lβᶠ (Ns' ++ l) := by
  induction h with grind

@[deprecated (since := "2026-11-18")] alias listFullBeta_cons_l := listFullBeta_append_l

/-- Prepending a list of locally closed arguments preserves multi-step argument-list reduction. -/
lemma listFullBeta_steps_append_r (h : Ns ↠lβᶠ Ns') (h_lc : ∀ M ∈ l, LC M) :
    (l ++ Ns) ↠lβᶠ (l ++ Ns') := by
  induction h with
  | refl => rfl
  | tail _ step ih => exact ih.tail (listFullBeta_append_r step h_lc)

/-- Appending a list of locally closed arguments preserves multi-step argument-list reduction. -/
lemma listFullBeta_steps_append_l (h : Ns ↠lβᶠ Ns') (h_lc : ∀ M ∈ l, LC M) :
    (Ns ++ l) ↠lβᶠ (Ns' ++ l) := by
  induction h with
  | refl => rfl
  | tail _ step ih => exact ih.tail (listFullBeta_append_l step h_lc)

/-- Just like ordinary beta reduction, the left-hand side
    of a multi-application step is locally closed. -/
lemma multiApp_step_lc_l (step : Ns ⭢lβᶠ Ns') : ∀ N ∈ Ns, LC N := by
  induction step <;> grind [FullBeta.step_lc_l]

set_option linter.tacticAnalysis.verifyGrindOnly false in
/-- If a term (λ M) N P_1 ... P_n reduces in a single step to Q, then
    Q must be one of the following forms:

    Q = (λ M') N P₁ ... Pₙ where M ⭢βᶠ M' or
    Q = (λ M) N' P₁ ... Pₙ where N ⭢βᶠ N' or
    Q = (λ M) N P₁' ... Pₙ' where P_i ⭢βᶠ P_i' for some i or
    Q = (M ^ N) P₁ ... Pₙ -/
lemma invert_abs_multiApp_st {Ps} {M N Q : Term Var}
  (h_red : multiApp (M.abs.app N) Ps ⭢βᶠ Q) :
    (∃ M', M.abs ⭢βᶠ Term.abs M' ∧ Q = multiApp (M'.abs.app N) Ps) ∨
    (∃ N', N ⭢βᶠ N' ∧ Q = multiApp (M.abs.app N') Ps) ∨
    (∃ Ps', Ps ⭢lβᶠ Ps' ∧ Q = multiApp (M.abs.app N) Ps') ∨
    (Q = multiApp (M ^ N) Ps) := by
  induction Ps using List.reverseRecOn generalizing M N Q with
  | nil => grind only [cases Xi, multiApp]
  | append_singleton Ps P ih =>
    rw [multiApp_tail] at h_red
    cases h_red with
    | @appL _ _ P' _ P_P' =>
      have : (Ps ++ [P]) ⭢lβᶠ Ps ++ [P'] := by
        apply listFullBeta_append_r (.step P_P' ?_) <;> grind
      grind [multiApp_tail]
    | appR _ h =>
      have {Ps'} (h : Ps ⭢lβᶠ Ps') : (Ps ++ [P]) ⭢lβᶠ Ps' ++ [P] :=
        listFullBeta_append_l h (by grind)
      grind [multiApp_tail]
    | base => induction Ps using List.reverseRecOn with grind [multiApp_tail]


/-- If a term (λ M) N P₁ ... Pₙ reduces in multiple steps to Q, then either Q if of the form

      Q = (λ M') N' P'₁ ... P'ₙ

      or

    we first reach an intermediate term of this shape,

      (λ M) N P₁ ... Pₙ ↠βᶠ (λ M') N' P'₁ ... P'ₙ

      then perform a beta reduction and reduce further to Q

      (λ M') N' P'₁ ... P'ₙ ↠βᶠ M' ^ N' P'_₁ ... P'_ₙ ↠βᶠ Q

   where M ↠βᶠ M' and N ↠βᶠ N' and P_i ↠βᶠ P_i' for all i -/
lemma invert_abs_multiApp_mst {Ps} {M N Q : Term Var}
  (h_red : multiApp (M.abs.app N) Ps ↠βᶠ Q) :
    ∃ M' N' Ns', M.abs ↠βᶠ M'.abs ∧ N ↠βᶠ N' ∧ Ps ↠lβᶠ Ns' ∧
                 (Q = multiApp (M'.abs.app N') Ns' ∨
     (multiApp (M.abs.app N) Ps ↠βᶠ multiApp (M' ^ N') Ns' ∧
                                     multiApp (M' ^ N') Ns' ↠βᶠ Q)) := by
  induction h_red with
  | refl => grind
  | tail _ step ih =>
    obtain ⟨_, _, _, _, _, _, h⟩ := ih
    rcases h with heq | _
    · subst heq
      grind [invert_abs_multiApp_st step]
    · grind [Relation.ReflTransGen.single]

variable [DecidableEq Var] [HasFresh Var]

/-- Just like ordinary beta reduction, the right-hand side
    of a multi-application step is locally closed -/
lemma multiApp_step_lc_r (step : Ns ⭢lβᶠ Ns') : ∀ N ∈ Ns', LC N := by
  induction step <;> grind [FullBeta.step_lc_r]

/-- Just like ordinary beta reduction, multiple steps of a argument list preserves local closure -/
lemma multiApp_steps_lc (step : Ns ↠lβᶠ Ns') (H : ∀ N ∈ Ns, LC N) : ∀ N ∈ Ns', LC N := by
  induction step <;> grind [FullBeta.step_lc_r, multiApp_step_lc_r]

end LambdaCalculus.LocallyNameless.Untyped.Term

end Cslib
