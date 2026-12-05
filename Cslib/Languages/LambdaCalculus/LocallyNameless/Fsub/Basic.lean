/-
Copyright (c) 2025 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Cslib.Foundations.Data.HasFresh
public import Cslib.Languages.LambdaCalculus.LocallyNameless.Context
public import Cslib.Languages.Notation

/-! # λ-calculus

The λ-calculus with polymorphism and subtyping, with a locally nameless representation of syntax.

## References

* [A. Chargueraud, *The Locally Nameless Representation*][Chargueraud2012]
* See also <https://www.cis.upenn.edu/~plclub/popl08-tutorial/code/>, from which
  this is adapted

-/

@[expose] public section

namespace Cslib

variable {Var : Type*} [HasFresh Var] [DecidableEq Var]

namespace LambdaCalculus.LocallyNameless.Fsub

/-- Types of the polymorphic lambda calculus. -/
inductive Ty (Var : Type*)
  /-- The type ⊤, with a single inhabitant. -/
  | top : Ty Var
  /-- Bound variables that appear in a type, using a de-Bruijn index. -/
  | bvar : ℕ → Ty Var
  /-- Free type variables. -/
  | fvar : Var → Ty Var
  /-- A function type. -/
  | arrow : Ty Var → Ty Var → Ty Var
  /-- A universal quantification. -/
  | all : Ty Var → Ty Var → Ty Var
  /-- A sum type. -/
  | sum : Ty Var → Ty Var → Ty Var
  deriving Inhabited

/-- Syntax of locally nameless lambda terms, with free variables over `Var`. -/
inductive Term (Var : Type*)
  /-- Bound term variables that appear under a lambda abstraction, using a de-Bruijn index. -/
  | bvar : ℕ → Term Var
  /-- Free term variables. -/
  | fvar : Var → Term Var
  /-- Lambda abstraction, introducing a new bound term variable. -/
  | abs : Ty Var → Term Var → Term Var
  /-- Function application. -/
  | app : Term Var → Term Var → Term Var
  /-- Type abstraction, introducing a new bound type variable. -/
  | tabs : Ty Var → Term Var → Term Var
  /-- Type application. -/
  | tapp : Term Var → Ty Var → Term Var
  /-- Binding of a term. -/
  | let' : Term Var → Term Var → Term Var
  /-- Left constructor of a sum. -/
  | inl : Term Var → Term Var
  /-- Right constructor of a sum. -/
  | inr : Term Var → Term Var
  /-- Case matching on a sum. -/
  | case : Term Var → Term Var → Term Var → Term Var

/-- Syntax Category for polymorphic typed terms -/
declare_embedded "⟪" polymorphicTypeTerm "⟫ₜ"
/-- Syntax Category for polymorphic lambda terms -/
declare_embedded "⟪" polymorphicLambdaTerm "⟫ₘ"

@[inherit_doc] scoped embedded_notation:max "⊤" : polymorphicTypeTerm => Ty.top
@[inherit_doc] scoped embedded_notation:max n:num : polymorphicTypeTerm => Ty.bvar n
@[inherit_doc] scoped embedded_notation:max i:ident : polymorphicTypeTerm => Ty.fvar i
@[inherit_doc] scoped embedded_notation:max s:str : polymorphicTypeTerm => Ty.fvar s
@[inherit_doc] scoped embedded_infixr:25 " → " : polymorphicTypeTerm => Ty.arrow
@[inherit_doc] scoped embedded_notation:100 "∀ " t1 ", " t2 : polymorphicTypeTerm => Ty.all t1 t2
@[inherit_doc] scoped embedded_infixl:65 " + " : polymorphicTypeTerm => Ty.sum
@[inherit_doc] scoped embedded_notation:max n:num : polymorphicLambdaTerm => Term.bvar n
@[inherit_doc] scoped embedded_notation:max i:ident : polymorphicLambdaTerm => Term.fvar i
@[inherit_doc] scoped embedded_notation:max s:str : polymorphicLambdaTerm => Term.fvar s
@[inherit_doc] scoped embedded_notation:max "λ " "[" t:polymorphicTypeTerm "]" e2
  : polymorphicLambdaTerm => Term.abs t e2
@[inherit_doc] scoped embedded_notation:arg e1:arg e2:max : polymorphicLambdaTerm =>
  Term.app e1 e2
@[inherit_doc] scoped embedded_notation:max "Λ " "[" e1:polymorphicTypeTerm "]" e2
  : polymorphicLambdaTerm => Term.tabs e1 e2
@[inherit_doc] scoped embedded_notation:max e "[" t:polymorphicTypeTerm "]"
  : polymorphicLambdaTerm =>Term.tapp e t
@[inherit_doc] scoped embedded_notation:max "let " e1 " in " e2 : polymorphicLambdaTerm =>
  Term.let' e1 e2
@[inherit_doc] scoped embedded_notation:max "ι₁ " e:max : polymorphicLambdaTerm => Term.inl e
@[inherit_doc] scoped embedded_notation:max "ι₂ " e:max : polymorphicLambdaTerm => Term.inr e
@[inherit_doc] scoped embedded_notation:max "match " e " with " "ι₁" " => " l
  " | " "ι₂" " => " r :polymorphicLambdaTerm => Term.case e l r

/-- A context binding. -/
inductive Binding (Var : Type*)
  /-- Subtype binding. -/
  | sub : Ty Var → Binding Var
  /-- Type binding. -/
  | ty : Ty Var → Binding Var
  deriving Inhabited

/-- Free variables of a type. -/
@[scoped grind =]
def Ty.fv : Ty Var → Finset Var
| top | bvar _ => {}
| fvar X => {X}
| arrow σ τ | all σ τ | sum σ τ => σ.fv ∪ τ.fv

/-- Free variables of a binding. -/
@[scoped grind =]
def Binding.fv : Binding Var → Finset Var
| sub σ | ty σ => σ.fv

/-- Free type variables of a term. -/
@[scoped grind =]
def Term.fvTy : Term Var → Finset Var
| bvar _ | fvar _ => {}
| abs σ t₁ | tabs σ t₁ | tapp t₁ σ => σ.fv ∪ t₁.fvTy
| inl t₁ | inr t₁ => t₁.fvTy
| app t₁ t₂ | let' t₁ t₂ => t₁.fvTy ∪ t₂.fvTy
| case t₁ t₂ t₃ => t₁.fvTy ∪ t₂.fvTy ∪ t₃.fvTy

/-- Free term variables of a term. -/
@[scoped grind =]
def Term.fvTm : Term Var → Finset Var
| bvar _ => {}
| fvar x => {x}
| abs _ t₁ | tabs _ t₁ | tapp t₁ _ | inl t₁ | inr t₁ => t₁.fvTm
| app t₁ t₂ | let' t₁ t₂ => t₁.fvTm ∪ t₂.fvTm
| case t₁ t₂ t₃ => t₁.fvTm ∪ t₂.fvTm ∪ t₃.fvTm

/-- A context of bindings. -/
abbrev Env (Var : Type*) := Context Var (Binding Var)

end LambdaCalculus.LocallyNameless.Fsub

end Cslib
