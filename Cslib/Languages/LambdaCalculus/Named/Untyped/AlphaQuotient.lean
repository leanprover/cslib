/-
Copyright (c) 2026 Chris Anto Fröschl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Anto Fröschl
-/

module

public import Cslib.Foundations.Relation.Attr
public import Cslib.Foundations.Relation.Defs
public import Cslib.Languages.LambdaCalculus.Named.Untyped.AlphaEquiv

/-! # Named λ-terms up to α-equivalence

The type `TermAlpha Var` of named λ-terms quotiented by α-equivalence, so that terms differing
only in the names of bound variables are equal. Variables, application, abstraction and
capture-avoiding substitution are lifted from raw terms, and β- and η-reduction are defined
directly on the quotient.

## Main definitions

* `TermAlpha` : the quotient, with `⟦m⟧α` the class of `m` and `TermAlpha.var`, `app`, `abs`,
  `subst` and `fv` lifted from raw terms.
* `TermAlpha.Xi` : the congruence closure of a relation on `TermAlpha`.
* `BetaAlpha`, `EtaAlpha` : β- and η-reduction on `TermAlpha`, the congruence closures of the
  contraction rules `TermAlpha.Beta` and `TermAlpha.Eta`.
-/

@[expose] public section

namespace Cslib

universe u

variable {Var : Type u} [DecidableEq Var]

namespace LambdaCalculus.Named.Untyped

/-- α-equivalence as a `Setoid`: two raw terms are identified when they differ only in the names
of their bound variables. -/
def Term.alphaSetoid (Var : Type u) [DecidableEq Var] [Infinite Var] : Setoid (Term Var) where
  r := Term.AlphaEquiv
  iseqv := ⟨Term.AlphaEquiv.refl, Term.AlphaEquiv.symm, Term.AlphaEquiv.trans⟩

/-- Raw terms up to α-equivalence. -/
def TermAlpha (Var : Type u) [DecidableEq Var] [Infinite Var] : Type u :=
  Quotient (Term.alphaSetoid Var)

namespace TermAlpha

section Infinite

variable [Infinite Var]

/-- The α-equivalence class of a raw term. -/
def mk (m : Term Var) : TermAlpha Var := Quotient.mk (Term.alphaSetoid Var) m

@[inherit_doc] scoped notation "⟦" m "⟧α" => TermAlpha.mk m

/-- Two raw terms have the same class iff they are α-equivalent. -/
lemma mk_eq_mk {m n : Term Var} : (⟦m⟧α : TermAlpha Var) = ⟦n⟧α ↔ m =α n :=
  Quotient.eq

/-- Variables of `TermAlpha`. -/
def var (x : Var) : TermAlpha Var := ⟦Term.var x⟧α

/-- Application in `TermAlpha`, lifted from raw terms. -/
def app : TermAlpha Var → TermAlpha Var → TermAlpha Var :=
  Quotient.map₂ Term.app (fun _ _ h₁ _ _ h₂ => Term.AlphaEquiv.app h₁ h₂)

/-- Abstraction in `TermAlpha`, lifted from raw terms. This operation is *not* injective. -/
def abs (x : Var) : TermAlpha Var → TermAlpha Var :=
  Quotient.map (Term.abs x) (fun _ _ h => Term.AlphaEquiv.abs_congr h)

/-- Free variables of a `TermAlpha`, well defined because α-equivalent terms have the same free
variables (`Term.AlphaEquiv.same_fv`). -/
def fv : TermAlpha Var → Finset Var :=
  Quotient.lift Term.fv (fun _ _ h => Term.AlphaEquiv.same_fv h)

/-- Application on classes is application on representatives. -/
lemma app_mk (m n : Term Var) : app ⟦m⟧α ⟦n⟧α = ⟦Term.app m n⟧α := rfl

/-- Abstraction on classes is abstraction on representatives. -/
lemma abs_mk (x : Var) (m : Term Var) : abs x ⟦m⟧α = ⟦Term.abs x m⟧α := rfl

/-- The free variables of a class are those of its representatives. -/
lemma fv_mk (m : Term Var) : (⟦m⟧α : TermAlpha Var).fv = m.fv := rfl

/-- Induction principle for `TermAlpha`: every element is the class of a raw term. -/
@[elab_as_elim, cases_eliminator, induction_eliminator]
protected lemma ind {motive : TermAlpha Var → Prop} (mk : ∀ m, motive ⟦m⟧α) (M) :
    motive M := Quotient.ind mk M

/-- The only free variable of a variable is itself. -/
@[simp]
lemma fv_var (x : Var) : (var x).fv = {x} := rfl

/-- The free variables of an application are those of its two parts. -/
@[simp]
lemma fv_app (M N : TermAlpha Var) : (app M N).fv = M.fv ∪ N.fv := by
  cases M; cases N
  rfl

/-- Abstraction removes the bound variable from the free variables. -/
@[simp]
lemma fv_abs (x : Var) (M : TermAlpha Var) : (abs x M).fv = M.fv.erase x := by
  cases M
  rfl

/-- Two applications are equal iff their parts are. -/
lemma app_inj {M N M' N' : TermAlpha Var} : app M N = app M' N' ↔ M = M' ∧ N = N' := by
  refine ⟨fun h => ?_, by grind⟩
  cases M; cases N; cases M'; cases N'
  cases mk_eq_mk.mp h with
  | app h₁ h₂ => exact ⟨mk_eq_mk.mpr h₁, mk_eq_mk.mpr h₂⟩

/-- An application is not a variable. -/
lemma app_ne_var {M N : TermAlpha Var} {x : Var} : app M N ≠ var x := by
  intro h
  cases M; cases N
  cases mk_eq_mk.mp h

/-- An application is not an abstraction. -/
lemma app_ne_abs {M N P : TermAlpha Var} {x : Var} : app M N ≠ abs x P := by
  intro h
  cases M; cases N; cases P
  cases mk_eq_mk.mp h

/-- An abstraction is not a variable. -/
lemma abs_ne_var {M : TermAlpha Var} {x y : Var} : abs x M ≠ var y := by
  intro h
  cases M
  cases mk_eq_mk.mp h

end Infinite

variable [HasFresh Var]

/-- Capture-avoiding substitution on `TermAlpha`, well defined because substitution respects
α-equivalence (`Term.subst.preserve_AlphaEquiv`). -/
def subst (M : TermAlpha Var) (x : Var) (N : TermAlpha Var) : TermAlpha Var :=
  Quotient.map₂ (fun m n => m[x := n])
    (fun _ _ h₁ _ _ h₂ => Term.subst.preserve_AlphaEquiv h₁ h₂) M N

instance : HasSubstitution (TermAlpha Var) Var (TermAlpha Var) where
  subst := subst

/-- The notation `M[x := N]` is the normal form of substitution. -/
@[simp]
lemma subst_def (M N : TermAlpha Var) (x : Var) : M.subst x N = M[x := N] := rfl

/-- Substitution on classes is substitution on representatives. -/
lemma subst_mk (m n : Term Var) (x : Var) :
    ⟦m⟧α[x := ⟦n⟧α] = ⟦m[x := n]⟧α := rfl

/-- Substituting for a variable replaces it. -/
lemma var_subst_self (x : Var) (M : TermAlpha Var) : (var x)[x := M] = M := by
  cases M
  cbv

/-- Substitution leaves every other variable unchanged. -/
lemma var_subst_of_ne {x y : Var} (hyx : y ≠ x) (M : TermAlpha Var) :
    (var y)[x := M] = var y := by
  cases M
  simp [var, subst_mk, hyx]

/-- Substitution distributes over application. -/
lemma app_subst (M N P : TermAlpha Var) (x : Var) :
    (app M N)[x := P] = app (M[x := P]) (N[x := P]) := by
  cases M; cases N; cases P
  simp [app_mk, subst_mk]

/-- Substitution stops at an abstraction that binds the substituted variable. -/
lemma abs_subst_self (x : Var) (M N : TermAlpha Var) : (abs x M)[x := N] = abs x M := by
  cases M; cases N
  simp [abs_mk, subst_mk]

/-- Substitution goes under an abstraction whose bound variable is neither the substituted
variable nor free in the substituted term. -/
lemma abs_subst_of_ne {x y : Var} (hyx : y ≠ x) (M N : TermAlpha Var) (hy : y ∉ N.fv) :
    (abs y M)[x := N] = abs y (M[x := N]) := by
  cases M; cases N
  simp_all [abs_mk, subst_mk, fv_mk]

end TermAlpha

/-- Congruence closure of a relation on `TermAlpha`: one step of `R` anywhere inside a term. -/
inductive TermAlpha.Xi [Infinite Var] (R : TermAlpha Var → TermAlpha Var → Prop) :
    TermAlpha Var → TermAlpha Var → Prop where
  /-- The base relation. -/
  | base {M N : TermAlpha Var} : R M N → Xi R M N
  /-- Congruence in the left argument of an application. -/
  | appL {M N : TermAlpha Var} (Z : TermAlpha Var) : Xi R M N → Xi R (app M Z) (app N Z)
  /-- Congruence in the right argument of an application. -/
  | appR {M N : TermAlpha Var} (Z : TermAlpha Var) : Xi R M N → Xi R (app Z M) (app Z N)
  /-- Congruence under an abstraction. -/
  | abs {M N : TermAlpha Var} (x : Var) : Xi R M N → Xi R (abs x M) (abs x N)

/-- Contraction of a β-redex. -/
inductive TermAlpha.Beta [HasFresh Var] : TermAlpha Var → TermAlpha Var → Prop where
  /-- `(λx. M) N` contracts to `M[x := N]`. -/
  | red (x : Var) (M N : TermAlpha Var) : Beta (app (abs x M) N) M[x := N]

/-- β-reduction on `TermAlpha`. -/
@[reduction_sys "βα"]
abbrev BetaAlpha [HasFresh Var] : TermAlpha Var → TermAlpha Var → Prop :=
  TermAlpha.Xi TermAlpha.Beta

/-- A variable is in β-normal form. -/
lemma BetaAlpha.normal_var [HasFresh Var] (x : Var) :
    Relation.Normal BetaAlpha (TermAlpha.var x) := by
  grind [cases TermAlpha.Xi, cases TermAlpha.Beta, TermAlpha.app_ne_var, TermAlpha.abs_ne_var]

/-- A β-reduction step from `M x` is either a step in `M` or the contraction of `M x` itself. -/
lemma BetaAlpha.invert_step_app_var [HasFresh Var] {M N : TermAlpha Var} {x : Var}
    (step : TermAlpha.app M (TermAlpha.var x) ⭢βα N) :
    (∃ M', N = TermAlpha.app M' (TermAlpha.var x) ∧ M ⭢βα M') ∨
      (∃ y M₁, M = TermAlpha.abs y M₁ ∧ N = M₁[y := TermAlpha.var x]) := by
  generalize h : TermAlpha.app M (TermAlpha.var x) = P at step
  cases step with
  | base step =>
    cases step
    grind [TermAlpha.app_inj]
  | appL _ step => grind [TermAlpha.app_inj]
  | appR _ step => grind [TermAlpha.app_inj, BetaAlpha.normal_var x]
  | abs => exact (TermAlpha.app_ne_abs h).elim

/-- Every β-reduct of an abstraction is an abstraction. -/
lemma BetaAlpha.invert_steps_abs [HasFresh Var] {M N : TermAlpha Var} {x : Var}
    (steps : TermAlpha.abs x M ↠βα N) : ∃ y M', N = TermAlpha.abs y M' := by
  induction steps with
    grind [cases TermAlpha.Xi, cases TermAlpha.Beta, TermAlpha.app_ne_abs]

/-- Contraction of an η-redex. -/
inductive TermAlpha.Eta [Infinite Var] : TermAlpha Var → TermAlpha Var → Prop where
  /-- `λx. M x` contracts to `M` if `x` is not free in `M`. -/
  | red (x : Var) (M : TermAlpha Var) (h : x ∉ M.fv) : Eta (abs x (app M (var x))) M

/-- η-reduction on `TermAlpha`. -/
@[reduction_sys "ηα"]
abbrev EtaAlpha [Infinite Var] : TermAlpha Var → TermAlpha Var → Prop :=
  TermAlpha.Xi TermAlpha.Eta

/-- A variable is in η-normal form. -/
lemma EtaAlpha.normal_var [Infinite Var] (x : Var) :
    Relation.Normal EtaAlpha (TermAlpha.var x) := by
  grind [cases TermAlpha.Xi, cases TermAlpha.Eta, TermAlpha.app_ne_var, TermAlpha.abs_ne_var]

/-- An η-reduction step from `M x` is a step in `M`. -/
lemma EtaAlpha.invert_step_app_var [Infinite Var] {M N : TermAlpha Var} {x : Var}
    (step : TermAlpha.app M (TermAlpha.var x) ⭢ηα N) :
    ∃ M', N = TermAlpha.app M' (TermAlpha.var x) ∧ M ⭢ηα M' := by
  generalize h : TermAlpha.app M (TermAlpha.var x) = P at step
  cases step with
  | base step =>
    cases step
    exact (TermAlpha.app_ne_abs h).elim
  | appL _ step => grind [TermAlpha.app_inj]
  | appR _ step => grind [TermAlpha.app_inj, EtaAlpha.normal_var x]
  | abs => exact (TermAlpha.app_ne_abs h).elim

end LambdaCalculus.Named.Untyped

end Cslib
