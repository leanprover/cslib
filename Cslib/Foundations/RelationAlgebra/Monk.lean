/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Cslib.Foundations.RelationAlgebra.FirstOrder
public import Cslib.Foundations.RelationAlgebra.Monk.Atoms
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Restriction
import Cslib.Foundations.RelationAlgebra.Monk.Ultraproduct
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Monk's theorem on representable relation algebras

We prove the ordinary representability case of [Monk1964], Theorem 2. Even among models
of the finite relation algebra theory `theory`, no finite set of additional first-order
sentences characterizes representability. By `model_theory_iff` we can state this directly
for types with a `RelationAlgebra` instance.

For each finite subset of `representableTheory`, `Monk.PrefixAlgebra.eventually_model` shows
that all sufficiently late members of a fixed family of algebras satisfy it.

We combine Monk's ultraproduct argument with the splitting construction of
[AndrekaMadduxNemeti1991], Example 6. In `Monk.PrefixAlgebra B n` the diversity atoms are
sequences over an alphabet `B` with at least two letters. We colour them by their first
`n + 2` letters, so every colour splits into infinitely many atoms. When `B` is finite,
a representation would give a finite cover of the off-diagonal pairs on an infinite base
by triangle-free relations, contradicting Ramsey's theorem.

As the lengths grow, any two distinct sequences eventually differ in colour.
Since the set of sequences has the same cardinality as its countable power,
`Monk.representable_of_separating` gives a representation of the complex algebra on the
ultraproduct atoms for every ultrafilter refining `atTop`. The ultraproduct of the
algebras embeds in it. Since `theory` is universal, the domain of this embedding is
itself a relation algebra. Restricting the representation along the embedding shows that
the ultraproduct models `representableTheory`. By Łoś's theorem, each finite subset holds
on a set in every such ultrafilter, hence eventually at `atTop`.

## References

* [J. D. Monk, *On representable relation algebras*][Monk1964], Theorem 2, p. 208
* [Andréka, Maddux and Németi, *Splitting in relation algebras*][AndrekaMadduxNemeti1991],
  Example 6, pp. 1092–1093
* [Maddux, *Nonfinite axiomatizability results for cylindric and relation algebras*][Maddux1989],
  Theorem 12(vi), pp. 962–963
-/

@[expose] public section

universe u

namespace Cslib.RelationAlgebra

open Filter FirstOrder.Language

namespace Monk

/-- Colour a sequence by its first `n + 2` letters, so every prefix includes positions 0 and 1. -/
abbrev prefixColour (α : Type u) (n : ℕ) : (ℕ → α) → Set.Iic (n + 1) → α :=
  Preorder.restrictLe (n + 1)

instance (α : Type u) [Nontrivial α] (n : ℕ) :
    LawfulAtomStructure (atoms (prefixColour α n)) := by
  apply lawful_atoms
  intro a b
  obtain ⟨x, hx⟩ := exists_ne (a 0)
  obtain ⟨y, hy⟩ := exists_ne (b 1)
  refine ⟨fun i => if i = 0 then x else y, ?_, ?_⟩
  · exact fun h => hx (congrFun h ⟨0, Nat.zero_le _⟩)
  · exact fun h => hy (congrFun h ⟨1, Nat.succ_pos _⟩)

/-- The complex algebra of sequences over `B` coloured by their first `n + 2` letters. -/
abbrev PrefixAlgebra (B : Type u) (n : ℕ) := Algebra (prefixColour B n)

namespace PrefixAlgebra

variable (B : Type u) [Nontrivial B]

/-- The identity is a single atom in every prefix algebra. -/
theorem isIntegral (n : ℕ) : IsIntegral (PrefixAlgebra B n) :=
  Monk.isIntegral _

/-- A finite alphabet gives finitely many colours but infinitely many diversity atoms. -/
theorem not_representable [Finite B] (n : ℕ) : ¬ Representable (PrefixAlgebra B n) :=
  Monk.not_representable _

/-- Two different sequences eventually have different prefixes. -/
private theorem prefixColour_separates {α : Type u} {U : Ultrafilter ℕ}
    (hU : (U : Filter ℕ) ≤ atTop) (x y : ℕ → α)
    (h : ∀ᶠ n in U, prefixColour α n x = prefixColour α n y) : x = y := by
  funext i
  obtain ⟨n, hn, hi⟩ := (h.and ((eventually_ge_atTop i).filter_mono hU)).exists
  exact congrFun hn ⟨i, Nat.le_succ_of_le hi⟩

open Cardinal in
/-- Every finite fragment of the theory of representable relation algebras holds in
`PrefixAlgebra B n` for all sufficiently large `n`. -/
theorem eventually_model {T : language.Theory} (hfin : T.Finite)
    (hT : T ⊆ representableTheory.{u}) : ∀ᶠ n in atTop, PrefixAlgebra B n ⊨ T := by
  apply Filter.mem_iff_ultrafilter.mpr
  intro U hU
  obtain ⟨_, hr⟩ := representable_of_separating U (prefixColour B)
    (by simp [← power_mul, mul_eq_self]) (prefixColour_separates hU)
  have h := representableTheory.model_of_embedding (embedding U (prefixColour B)) hr
  exact (Ultraproduct.model_iff_of_finite hfin).mp (h.mono hT)

end PrefixAlgebra

end Monk

/-- Monk's theorem. No finite first-order theory characterizes representability among
relation algebras. -/
theorem representable_not_finitely_axiomatizable :
    ¬ ∃ T : language.Theory, T.Finite ∧
      ∀ (α : Type u) [RelationAlgebra α], α ⊨ T ↔ Representable α := by
  rintro ⟨T, hfin, hT⟩
  have valid : T ⊆ representableTheory.{u} :=
    subset_representableTheory_iff.mpr fun α _ => (hT α).mpr
  let B := ULift.{u} Bool
  have : Nontrivial B := Equiv.ulift.nontrivial
  obtain ⟨n, hn⟩ := (Monk.PrefixAlgebra.eventually_model B hfin valid).exists
  exact Monk.PrefixAlgebra.not_representable B n ((hT _).mp hn)

end Cslib.RelationAlgebra
