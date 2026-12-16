/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Cslib.Foundations.RelationAlgebra.FirstOrder
public import Cslib.Foundations.RelationAlgebra.Representation
public import Mathlib.ModelTheory.Semantics
import Cslib.Foundations.RelationAlgebra.Monk.Network
import Cslib.Foundations.RelationAlgebra.Monk.Ultraproduct
import Mathlib.Data.Nat.Pairing
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Monk's theorem on representable relation algebras

We prove the ordinary representability case of [Monk1964], Theorem 2. The relation algebra
axioms are taken as given. The proposed additional axioms may be arbitrary first-order
sentences.

We combine Monk's ultraproduct argument with the splitting construction of
[AndrekaMadduxNemeti1991], Example 6. In each factor the diversity atoms are binary
sequences, coloured by their initial segments of a fixed length. Thus every colour
splits into infinitely many atoms. A representation would give a finite cover of the
off-diagonal pairs on an infinite base by triangle-free relations, contradicting Ramsey's
theorem.

As the lengths grow, any two distinct binary sequences eventually differ in colour.
In the ultraproduct, constant sequences of atoms therefore supply enough distinct colours
to represent the complex algebra on the ultraproduct atoms. The ultraproduct of the algebras
embeds in it. Łoś's theorem transfers any finite proposed axiomatization back to a factor.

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

private abbrev Bits := ULift.{u} (ℕ → Bool)

private def initialSegment (n : ℕ) (a : Bits) : Fin (n + 2) → Bool := fun i => a.down i

private instance (n : ℕ) : LawfulAtomStructure (atoms (initialSegment.{u} n)) := by
  apply lawful_atoms
  intro a b
  refine ⟨⟨fun i => if i = 0 then !a.down 0 else !b.down 1⟩, ?_, ?_⟩
  · intro h
    simpa [initialSegment] using congrFun h 0
  · intro h
    simpa [initialSegment] using congrFun h 1

private abbrev Labels := Diversity (hyperfilter ℕ) Bits.{u}

private noncomputable def diagonal (x : Bits) : Labels := ↑(fun _ : ℕ => x)

/-- Two different binary sequences eventually have different initial segments. -/
private theorem colour_diagonal_injective :
    Function.Injective (colour (hyperfilter ℕ) initialSegment.{u} ∘ diagonal) := by
  intro x y h
  simp only [Function.comp_apply, diagonal, colour_mk] at h
  have he : ∀ᶠ n in hyperfilter ℕ, initialSegment n x = initialSegment n y := Quotient.exact h
  apply ULift.ext
  funext i
  obtain ⟨n, hn, hi⟩ := (he.and ((eventually_ge_atTop i).filter_mono
    Nat.hyperfilter_le_atTop)).exists
  exact congrFun hn ⟨i, by omega⟩

/-- A countable sequence of binary sequences can be coded by a single one. -/
private noncomputable def encode : Labels.{u} ↪ Bits.{u} where
  toFun x := ⟨fun n => (Quotient.out x n.unpair.1).down n.unpair.2⟩
  inj' x y h := by
    apply Quotient.out_injective
    funext i
    apply ULift.ext
    funext j
    simpa using congrArg (fun b : Bits => b.down (Nat.pair i j)) h

private instance : Infinite Labels.{u} :=
  Infinite.of_injective diagonal colour_diagonal_injective.of_comp

private instance : LawfulAtomStructure (atoms (colour (hyperfilter ℕ) initialSegment.{u})) := by
  classical
  apply lawful_atoms
  intro a b
  let c := colour (hyperfilter ℕ) initialSegment.{u}
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ :=
    (Set.infinite_range_of_injective colour_diagonal_injective).exists_notMem_finset {c a, c b}
  exact ⟨diagonal x, by simpa [c] using hx⟩

private theorem representable_limit :
    Representable (Algebra (colour (hyperfilter ℕ) initialSegment.{u})) :=
  representable _ (diagonal ∘ encode) (colour_diagonal_injective.comp encode.injective)

end Monk

open Monk

/-- Monk's theorem. No finite first-order theory characterizes representability among
relation algebras. -/
theorem representable_not_finitely_axiomatizable :
    ¬ ∃ T : language.Theory, T.Finite ∧
      ∀ (α : Type u) [RelationAlgebra α], α ⊨ T ↔ Representable α := by
  rintro ⟨T, hfin, hT⟩
  let M := ProductAlgebra (hyperfilter ℕ) initialSegment.{u}
  -- The first-order structure on the ultraproduct comes from a representable algebra.
  have h : M ⊨ T := by
    let f := embedding (hyperfilter ℕ) initialSegment.{u}
    have hf := f.injective
    obtain ⟨r, he, g, hg⟩ := exists_relationAlgebra_of_embedding f
    rw [he]
    exact (hT M).mpr (representable_limit.of_injective g (hg.symm ▸ hf))
  -- Finiteness lets us choose a single factor satisfying every sentence of T.
  have ev : ∀ᶠ n in hyperfilter ℕ, Algebra (initialSegment.{u} n) ⊨ T := by
    simpa only [M, ProductAlgebra, Theory.model_iff, hfin.eventually_all,
      Ultraproduct.sentence_realize] using h
  obtain ⟨n, hn⟩ := ev.exists
  exact not_representable (initialSegment.{u} n) ((hT _).mp hn)

end Cslib.RelationAlgebra
