/-
Copyright (c) 2026 zayn7lie. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Wang
-/
module

public import Cslib.Languages.LambdaCalculus.Unscoped.Untyped.Basic
public import Cslib.Foundations.Relation.Attr

/-!
# One-step β-reduction and its reflexive-transitive closure (Star)

This file defines the usual compatible one-step β-reduction on de Bruijn lambda terms.
It also introduces its reflexive-transitive closure and proves basic closure lemmas for
application and abstraction.

## Main definitions

* `Beta`: one-step β-reduction.

## Main lemmas

Inside `namespace BetaStar` we provide congruence lemmas for multi-step β-reduction:

* `BetaStar.appL`, `BetaStar.appR`, `BetaStar.app`, `BetaStar.abs`

These lemmas are used later to compare β-reduction with parallel reduction.
-/

@[expose] public section

namespace Cslib.LambdaCalculus.Unscoped.Untyped

open Relation.ReflTransGen

/-- One-step β-reduction (compatible closure). -/
@[reduction_sys "β"]
inductive Beta : Term → Term → Prop
  /-- Reduction under an abstraction. -/
  | abs {t t'} : Beta t t' → Beta (Term.abs t) (Term.abs t')
  /-- Reduction in the function of an application. -/
  | appL {t t' u} : Beta t t' → Beta (Term.app t u) (Term.app t' u)
  /-- Reduction in the argument of an application. -/
  | appR {t u u'} : Beta u u' → Beta (Term.app t u) (Term.app t u')
  /-- Contraction of a redex: `app (abs t') s` reduces to `t'` with `s` substituted for
  index `0`. -/
  | red (t' s : Term) : Beta (Term.app (Term.abs t') s) t'[0 := s]

namespace BetaStar

/-- Multi-step β-reduction is compatible with application in the function position. -/
theorem appL {t t' u : Term} (h : t ↠β t') :
    (Term.app t u) ↠β (Term.app t' u) := h.lift (Term.app · u) (fun _ _ => .appL)

/-- Multi-step β-reduction is compatible with application in the argument position. -/
theorem appR {t u u' : Term} (h : u ↠β u') :
    (Term.app t u) ↠β (Term.app t u') := h.lift (Term.app t ·) (fun _ _ => .appR)

/-- Multi-step β-reduction is compatible with application. -/
theorem app {t t' u u'}
    (ht : t ↠β t') (hu : u ↠β u') :
    (Term.app t u) ↠β (Term.app t' u') := (appL ht).trans (appR hu)

/-- Multi-step β-reduction is compatible with abstraction. -/
theorem abs {t t' : Term} (h : t ↠β t') :
    (Term.abs t) ↠β (Term.abs t') := h.lift Term.abs (fun _ _ => Beta.abs)

end BetaStar

end Cslib.LambdaCalculus.Unscoped.Untyped
