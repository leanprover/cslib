/-
Copyright (c) 2026 zayn7lie. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Wang
-/
module

public import Cslib.Foundations.Relation.Basic
public import Cslib.Foundations.Relation.Confluence
public import Cslib.Languages.LambdaCalculus.Unscoped.Untyped.ParallelReduction

/-!
# The Church–Rosser theorem for β-reduction

This file proves confluence of β-reduction on de Bruijn lambda terms.  The proof follows
the classical route:

1. define parallel β-reduction,
2. show that parallel reduction has the diamond property using complete developments,
3. compare parallel reduction with ordinary β-reduction via reflexive-transitive closure,
4. transport confluence back to β-reduction.

## Main results

* `diamond_par`: parallel reduction is diamond.
* `churchRosser_beta`: β-reduction is confluent.

## Implementation note

The proof relies on the generic rewriting lemmas from `ConfluentReduction` together with
the complete-development machinery from `ParallelReduction`.
-/

@[expose] public section

namespace Cslib.LambdaCalculus.Unscoped.Untyped

open Relation

/-- Parallel Reduction is Diamond. -/
private lemma diamond_par : Diamond Par := by
  intro a b c hab hac
  exact ⟨a.dev, par_to_dev hab, par_to_dev hac⟩

/-- Church–Rosser: β is confluent (on RTC). -/
theorem churchRosser_beta : Confluent Beta := by
  -- Confluence of Par from diamond
  have hPar : Confluent Par :=
    Diamond.to_confluent (r := Par) diamond_par
  -- Identify BetaStar and ParStar via sandwich
  have hEq {a b : Term} : a ↠β b ↔ a ↠∥ b := by
    have hRel : ReflTransGen Beta = ReflTransGen Par :=
      reflTransGen_mono_closed (r₁ := Beta) (r₂ := Par)
        (by intro a b h; exact beta_subset_par h)
        (by intro a b h; exact par_subset_betaStar h)
    simp only [hRel]
  -- Transport confluence
  intro a b c hab hac
  have hab' : a ↠∥ b := (hEq).1 hab
  have hac' : a ↠∥ c := (hEq).1 hac
  rcases hPar hab' hac' with ⟨d, hbd, hcd⟩
  exact ⟨d, (hEq).2 hbd, (hEq).2 hcd⟩

end Cslib.LambdaCalculus.Unscoped.Untyped
