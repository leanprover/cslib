/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Cslib.Foundations.RelationAlgebra.FirstOrder
public import Cslib.Foundations.RelationAlgebra.Representation
public import Mathlib.ModelTheory.Semantics
import Cslib.Foundations.RelationAlgebra.Monk.Ultraproduct
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Restriction
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Monk's theorem on representable relation algebras

We prove the ordinary representability case of [Monk1964], Theorem 2. The relation algebra
axioms are taken as given. The proposed additional axioms may be arbitrary first-order
sentences.

We combine Monk's ultraproduct argument with the splitting construction of
[AndrekaMadduxNemeti1991], Example 6. The diversity atoms are sequences over a finite
alphabet with at least two letters. In each factor we colour them by their prefixes of
a fixed length. Thus every colour splits into infinitely many atoms. A representation
would give a finite cover of the off-diagonal pairs on an infinite base by triangle-free
relations, contradicting Ramsey's theorem.

As the lengths grow, any two distinct sequences eventually differ in colour.
Since the set of sequences has the same cardinality as its countable power,
`Monk.representable_of_separating` gives a representation of the complex algebra on the
ultraproduct atoms. The ultraproduct of the algebras embeds in it. Łoś's theorem transfers
any finite proposed axiomatization back to a factor.

## References

* [J. D. Monk, *On representable relation algebras*][Monk1964], Theorem 2, p. 208
* [Andréka, Maddux and Németi, *Splitting in relation algebras*][AndrekaMadduxNemeti1991],
  Example 6, pp. 1092–1093
* [Maddux, *Nonfinite axiomatizability results for cylindric and relation algebras*][Maddux1989],
  Theorem 12(vi), pp. 962–963
-/

public section

universe u

namespace Cslib.RelationAlgebra

open Filter FirstOrder.Language

namespace Monk

/-- Colour a sequence by its first `n + 2` letters, so every prefix includes positions 0 and 1. -/
private abbrev prefixColour (α : Type u) (n : ℕ) : (ℕ → α) → Set.Iic (n + 1) → α :=
  Preorder.restrictLe (n + 1)

private instance (α : Type u) [Nontrivial α] (n : ℕ) :
    LawfulAtomStructure (atoms (prefixColour α n)) := by
  apply lawful_atoms
  intro a b
  obtain ⟨x, hx⟩ := exists_ne (a 0)
  obtain ⟨y, hy⟩ := exists_ne (b 1)
  refine ⟨fun i => if i = 0 then x else y, ?_, ?_⟩
  · exact fun h => hx (congrFun h ⟨0, Nat.zero_le _⟩)
  · exact fun h => hy (congrFun h ⟨1, Nat.succ_pos _⟩)

/-- Two different sequences eventually have different prefixes. -/
private theorem prefixColour_separates {α : Type u} (x y : ℕ → α)
    (h : ∀ᶠ n in hyperfilter ℕ, prefixColour α n x = prefixColour α n y) : x = y := by
  funext i
  obtain ⟨n, hn, hi⟩ := (h.and ((eventually_ge_atTop i).filter_mono
    Nat.hyperfilter_le_atTop)).exists
  exact congrFun hn ⟨i, Nat.le_succ_of_le hi⟩

end Monk

open Cardinal Monk

/-- Monk's theorem. No finite first-order theory characterizes representability among
relation algebras. -/
theorem representable_not_finitely_axiomatizable :
    ¬ ∃ T : language.Theory, T.Finite ∧
      ∀ (α : Type u) [RelationAlgebra α], α ⊨ T ↔ Representable α := by
  rintro ⟨T, hfin, hT⟩
  let B := ULift.{u} Bool
  have : Nontrivial B := Equiv.ulift.nontrivial
  let M := ProductAlgebra (hyperfilter ℕ) (prefixColour B)
  -- The first-order structure on the ultraproduct comes from a representable algebra.
  have h : M ⊨ T := by
    obtain ⟨_, hr⟩ := representable_of_separating (hyperfilter ℕ) (prefixColour B)
      (by simp [← power_mul, mul_eq_self]) prefixColour_separates
    let f := embedding (hyperfilter ℕ) (prefixColour B)
    rw [← instStructureLanguage_induced f]
    exact (hT (Induced f)).mpr
      (hr.of_injective (RelationAlgebraHom.ofEmbedding f) f.injective)
  -- Finiteness lets us choose a single factor satisfying every sentence of T.
  have ev : ∀ᶠ n in hyperfilter ℕ, Algebra (prefixColour B n) ⊨ T := by
    simpa only [M, ProductAlgebra, Theory.model_iff, hfin.eventually_all,
      Ultraproduct.sentence_realize] using h
  obtain ⟨n, hn⟩ := ev.exists
  exact not_representable (prefixColour B n) ((hT _).mp hn)

end Cslib.RelationAlgebra
