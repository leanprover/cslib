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
* `confluent_beta`: β-reduction is confluent.
* `churchRosser_beta`: β-convertible terms have a common β-reduct.
-/

@[expose] public section

namespace Cslib.LambdaCalculus.Unscoped.Untyped

open Relation

/-- Parallel reduction has the diamond property. -/
theorem diamond_par : Diamond Par := by
  intro a b c hab hac
  exact ⟨a.dev, par_to_dev hab, par_to_dev hac⟩

/-- β-reduction is confluent. -/
theorem confluent_beta : Confluent Beta := by
  rw [Confluent, reflTransGen_mono_closed (fun _ _ => beta_subset_par)
    (fun _ _ => par_subset_betaStar)]
  exact Diamond.to_confluent diamond_par

/-- The Church–Rosser theorem: β-convertible terms have a common β-reduct. -/
theorem churchRosser_beta : ChurchRosser Beta := confluent_beta.to_churchRosser

end Cslib.LambdaCalculus.Unscoped.Untyped
