/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Cslib.Foundations.RelationAlgebra.ColouredAtomStructure
public import Cslib.Foundations.RelationAlgebra.FirstOrder
public import Mathlib.ModelTheory.Ultraproducts
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Restriction
public import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# Non-finite axiomatizability of representable relation algebras

We prove the ordinary representability case of Monk's theorem [Monk1964], Theorem 2.
Even among models of the finite relation algebra theory `theory`, no finite set of
additional first-order sentences characterizes representability. By `model_theory_iff`
we can state this directly for types with a `RelationAlgebra` instance.

For each finite subset of `representableTheory`, `PrefixAlgebra.eventually_model` shows
that all sufficiently late members of a fixed family of algebras satisfy it.

We combine Monk's ultraproduct argument with the splitting construction of
[AndrekaMadduxNemeti1991], Example 6. In `PrefixAlgebra B n` the diversity atoms are
sequences over an alphabet `B` with at least two letters. We colour them by their first
`n + 2` letters, so every colour splits into infinitely many atoms. When `B` is finite,
a representation would give a finite cover of the off-diagonal pairs on an infinite base
by triangle-free relations, contradicting Ramsey's theorem.

As the lengths grow, any two distinct sequences eventually differ in colour.
Since the set of sequences has the same cardinality as its countable power,
`Coloured.representable_of_separating` gives a representation of the complex algebra on the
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

open Filter FirstOrder FirstOrder.Language

/-- Łoś's theorem for a finite theory. Finiteness lets us require all the sentences
to hold simultaneously on a single set in the ultrafilter. -/
theorem FirstOrder.Language.Ultraproduct.model_iff_of_finite
    {L : Language} {I : Type*} {u : Ultrafilter I} {M : I → Type*}
    [∀ i, L.Structure (M i)] [∀ i, Nonempty (M i)] {T : L.Theory} (hT : T.Finite) :
    (u : Filter I).Product M ⊨ T ↔ ∀ᶠ i in u, M i ⊨ T := by
  simp only [Theory.model_iff, hT.eventually_all, Ultraproduct.sentence_realize]

namespace Cslib.RelationAlgebra

/-!
## Ultraproducts of coloured atom structures

The ultraproduct of the complex algebras embeds into the complex algebra of the
ultraproduct of the atoms. An atom belongs to the image of an element exactly when
membership holds on a set in the ultrafilter. For composition we choose a pair of
witnesses in each factor where a factorization exists.
-/

namespace Coloured

variable {I A : Type*} {C : I → Type*} (u : Ultrafilter I) (c : ∀ i, A → C i)

private theorem eventually_out {B : I → Type*} (x : ∀ i, B i) :
    ∀ᶠ i in u, Quotient.out (↑x : (u : Filter I).Product B) i = x i :=
  Quotient.mk_out (s := (u : Filter I).productSetoid B) x

/-- Diversity atoms in the ultraproduct. -/
abbrev Diversity (u : Ultrafilter I) (A : Type*) := (u : Filter I).Product fun _ => A

/-- The colour of an ultraproduct atom is the class of its sequence of colours. -/
def colour : Diversity u A → (u : Filter I).Product C :=
  Quotient.map (fun x i => c i (x i)) fun _ _ h =>
    Eventually.mono h fun i e => congrArg (c i) e

@[simp]
theorem colour_mk (x : I → A) :
    colour u c (↑x) = ↑(fun i => c i (x i)) := rfl

/-- A representative sequence of atoms, taking the identity to the constant identity. -/
noncomputable def coord (a : Option (Diversity u A)) (i : I) : Option A :=
  a.map fun (x : Diversity u A) => Quotient.out x i

private theorem cycle_iff (a b d : Option (Diversity u A)) :
    Cycle (colour u c) a b d ↔
      ∀ᶠ i in u, Cycle (c i) (coord u a i) (coord u b i) (coord u d i) := by
  have eq (x y : Diversity u A) :
      x = y ↔ ∀ᶠ i in u, Quotient.out x i = Quotient.out y i := Quotient.out_equiv_out.symm
  have col (x y : Diversity u A) :
      colour u c x = colour u c y ↔
        ∀ᶠ i in u, c i (Quotient.out x i) = c i (Quotient.out y i) := by
    conv_lhs => rw [← Quotient.out_eq x, ← Quotient.out_eq y]
    exact Quotient.eq
  cases a <;> cases b <;> cases d <;>
    simp only [coord, Option.map_none, Option.map_some, Cycle, Option.some.injEq, eq, col,
      Ultrafilter.eventually_not, eventually_and] <;> simp [NeBot.ne]

/-- Lift a choice of witnesses through the ultrafilter. Either the identity works almost
everywhere, or we can choose diversity atoms almost everywhere. -/
private theorem exists_label [Nonempty A] {p : I → Option A → Prop} :
    (∀ᶠ i in u, ∃ a, p i a) ↔ ∃ a, ∀ᶠ i in u, p i (coord u a i) := by
  simp only [Option.exists, Ultrafilter.eventually_or]
  refine or_congr Iff.rfl ⟨fun h => ?_, ?_⟩
  · let f (i : I) := Classical.epsilon fun a => p i (some a)
    refine ⟨↑f, ?_⟩
    filter_upwards [h, eventually_out u f] with i hi he
    change p i (some (Quotient.out (↑f : Diversity u A) i))
    rw [he]
    exact Classical.epsilon_spec hi
  · rintro ⟨a, ha⟩
    exact ha.mono fun i hi => ⟨Quotient.out a i, hi⟩

private theorem forall_label [Nonempty A] {p : I → Option A → Prop} :
    (∀ᶠ i in u, ∀ a, p i a) ↔ ∀ a, ∀ᶠ i in u, p i (coord u a i) := by
  simp only [← not_exists_not, Ultrafilter.eventually_not, exists_label u]

/-- The first-order ultraproduct of the complex algebras. -/
abbrev ProductAlgebra := (u : Filter I).Product fun i => Algebra (c i)

/-- Interpret a class of sets of atoms as a set of classes of atoms. -/
noncomputable def image (x : ProductAlgebra u c) : Algebra (colour u c) :=
  ⟨{a | ∀ᶠ i in u, coord u a i ∈ Quotient.out x i}⟩

private theorem mem_image (x : ∀ i, Algebra (c i)) (a : Option (Diversity u A)) :
    a ∈ image u c (↑x) ↔ ∀ᶠ i in u, coord u a i ∈ x i :=
  eventually_congr ((eventually_out u x).mono fun i e => by rw [e])

theorem image_injective [Nonempty A] : Function.Injective (image u c) := by
  intro x y h
  apply Quotient.out_equiv_out.mp
  change ∀ᶠ i in u, Quotient.out x i = Quotient.out y i
  simp only [SetLike.ext_iff, forall_label u, iff_iff_implies_and_implies, eventually_and,
    Ultrafilter.eventually_imp]
  exact fun a => iff_iff_implies_and_implies.mp (SetLike.ext_iff.mp h a)

private theorem image_mul [Nonempty A] (x y : ∀ i, Algebra (c i)) :
    image u c (↑(fun i => x i * y i)) = image u c (↑x) * image u c (↑y) := by
  ext d
  simp only [mem_image, ComplexAlgebra.mem_mul, mem_cycles, cycle_iff]
  simp only [exists_label u, eventually_and]

/-- The canonical embedding of the ultraproduct into the complex algebra on its atoms. -/
noncomputable def ultraproductEmbedding [Nonempty A] [∀ i, LawfulAtomStructure (atoms (c i))]
    [LawfulAtomStructure (atoms (colour u c))] :
    ProductAlgebra u c ↪[language] Algebra (colour u c) where
  toFun := image u c
  inj' := image_injective u c
  map_fun' f v := by
    refine Quotient.induction_on_fintype_pi v fun w =>
      (congrArg (image u c) (Ultraproduct.funMap_cast f w)).trans ?_
    change _ = Structure.funMap f (fun j => image u c (↑(w j)))
    cases f <;> dsimp only [Structure.funMap]
    case mul => exact image_mul u c (w 0) (w 1)
    all_goals
      ext a
      rw [mem_image]
    case sup => simp only [ComplexAlgebra.mem_sup, mem_image, Ultrafilter.eventually_or]
    case inf =>
      exact eventually_and.trans
        (and_congr (mem_image u c (w 0) a).symm (mem_image u c (w 1) a).symm)
    case compl => simp only [ComplexAlgebra.mem_compl, mem_image, Ultrafilter.eventually_not]
    case star =>
      simp only [mem_image, ComplexAlgebra.mem_star]
      rfl
    case one =>
      change (∀ᶠ i in u, coord u a i = none) ↔ a = none
      cases a <;> simp [coord, NeBot.ne]
  map_rel' r := nomatch r

open Cardinal in
/-- Suppose each pair of distinct atoms has different colours almost everywhere, and
there are at most as many sequences of atoms as atoms. Then the constant sequences supply
enough distinct colours to represent the complex algebra on the ultraproduct atoms. -/
theorem representable_of_separating [Infinite A]
    (size : #(I → A) ≤ lift #A)
    (sep : ∀ x y, (∀ᶠ i in u, c i x = c i y) → x = y) :
    ∃ _ : LawfulAtomStructure (atoms (colour u c)), Representable (Algebra (colour u c)) := by
  classical
  let diagonal (x : A) : Diversity u A := ↑(fun _ : I => x)
  have hd : Function.Injective (colour u c ∘ diagonal) :=
    fun x y h => sep x y (Quotient.exact h)
  have : Infinite (Diversity u A) := Infinite.of_injective diagonal hd.of_comp
  have lawful : LawfulAtomStructure (atoms (colour u c)) := by
    apply lawful_atoms
    intro a b
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ :=
      (Set.infinite_range_of_injective hd).exists_notMem_finset {colour u c a, colour u c b}
    exact ⟨diagonal x, by simpa using hx⟩
  -- The ultraproduct is a quotient of the type of sequences.
  obtain ⟨e⟩ : Nonempty (Diversity u A ↪ A) := lift_mk_le'.mp (by
    rw [lift_id', lift_umax]
    exact mk_quotient_le.trans size)
  let colours : A ↪ Set.range (colour u c) :=
    ⟨Set.rangeFactorization _ ∘ diagonal, fun _ _ h => hd (congrArg Subtype.val h)⟩
  exact ⟨lawful, representable _ ⟨e.trans colours⟩⟩

end Coloured

/-! ## Prefix algebras and eventual satisfaction of finite fragments -/

/-- Colour a sequence by its first `n + 2` letters, so every prefix includes positions 0 and 1. -/
abbrev prefixColour (α : Type u) (n : ℕ) : (ℕ → α) → Set.Iic (n + 1) → α :=
  Preorder.restrictLe (n + 1)

instance (α : Type u) [Nontrivial α] (n : ℕ) :
    LawfulAtomStructure (Coloured.atoms (prefixColour α n)) := by
  apply Coloured.lawful_atoms
  intro a b
  obtain ⟨x, hx⟩ := exists_ne (a 0)
  obtain ⟨y, hy⟩ := exists_ne (b 1)
  refine ⟨fun i => if i = 0 then x else y, ?_, ?_⟩
  · exact fun h => hx (congrFun h ⟨0, Nat.zero_le _⟩)
  · exact fun h => hy (congrFun h ⟨1, Nat.succ_pos _⟩)

/-- The complex algebra of sequences over `B` coloured by their first `n + 2` letters. -/
abbrev PrefixAlgebra (B : Type u) (n : ℕ) := Coloured.Algebra (prefixColour B n)

namespace PrefixAlgebra

variable (B : Type u) [Nontrivial B]

/-- The identity is a single atom in every prefix algebra. -/
theorem isIntegral (n : ℕ) : IsIntegral (PrefixAlgebra B n) :=
  Coloured.isIntegral _

/-- A finite alphabet gives finitely many colours but infinitely many diversity atoms. -/
theorem not_representable [Finite B] (n : ℕ) : ¬ Representable (PrefixAlgebra B n) :=
  Coloured.not_representable _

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
  obtain ⟨_, hr⟩ := Coloured.representable_of_separating U (prefixColour B)
    (by simp [← power_mul, mul_eq_self]) (prefixColour_separates hU)
  have h := representableTheory.model_of_embedding
    (Coloured.ultraproductEmbedding U (prefixColour B)) hr
  exact (Ultraproduct.model_iff_of_finite hfin).mp (h.mono hT)

end PrefixAlgebra

/-! ## Monk's theorem -/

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
  obtain ⟨n, hn⟩ := (PrefixAlgebra.eventually_model B hfin valid).exists
  exact PrefixAlgebra.not_representable B n ((hT _).mp hn)

end Cslib.RelationAlgebra
