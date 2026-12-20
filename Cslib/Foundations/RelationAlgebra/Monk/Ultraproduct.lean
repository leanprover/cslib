/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Cslib.Foundations.RelationAlgebra.FirstOrder
public import Cslib.Foundations.RelationAlgebra.Monk.Atoms
public import Mathlib.ModelTheory.Ultraproducts
public import Mathlib.SetTheory.Cardinal.Basic
import Cslib.Foundations.RelationAlgebra.Monk.Network

/-!
# Ultraproducts of coloured atom structures

The ultraproduct of the complex algebras embeds into the complex algebra of the
ultraproduct of the atoms. An atom belongs to the image of an element exactly when
membership holds on a set in the ultrafilter. For composition we choose a pair of
witnesses in each factor where a factorization exists.

We also give sufficient conditions for the complex algebra on the ultraproduct atoms
to be representable in `representable_of_separating`.
-/

@[expose] public section

open Filter FirstOrder FirstOrder.Language

/-- Łoś's theorem for a finite theory. Finiteness lets us require all the sentences
to hold simultaneously on a single set in the ultrafilter. -/
theorem FirstOrder.Language.Ultraproduct.model_iff_of_finite
    {L : Language} {I : Type*} {u : Ultrafilter I} {M : I → Type*}
    [∀ i, L.Structure (M i)] [∀ i, Nonempty (M i)] {T : L.Theory} (hT : T.Finite) :
    (u : Filter I).Product M ⊨ T ↔ ∀ᶠ i in u, M i ⊨ T := by
  simp only [Theory.model_iff, hT.eventually_all, Ultraproduct.sentence_realize]

namespace Cslib.RelationAlgebra.Monk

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

section

variable [∀ i, LawfulAtomStructure (atoms (c i))] [LawfulAtomStructure (atoms (colour u c))]

private theorem map_symbol [Nonempty A] {n : ℕ} (f : language.Functions n)
    (v : Fin n → ∀ i, Algebra (c i)) :
    image u c (↑(fun i => Structure.funMap f fun j => v j i)) =
      Structure.funMap f (fun j => image u c (↑(v j))) := by
  cases f <;> dsimp only [Structure.funMap]
  case mul => exact image_mul u c (v 0) (v 1)
  all_goals
    ext a
    rw [mem_image]
  case sup => simp only [ComplexAlgebra.mem_sup, mem_image, Ultrafilter.eventually_or]
  case inf =>
    exact eventually_and.trans
      (and_congr (mem_image u c (v 0) a).symm (mem_image u c (v 1) a).symm)
  case compl => simp only [ComplexAlgebra.mem_compl, mem_image, Ultrafilter.eventually_not]
  case star =>
    simp only [mem_image, ComplexAlgebra.mem_star]
    rfl
  case one =>
    change (∀ᶠ i in u, coord u a i = none) ↔ a = none
    cases a <;> simp [coord, NeBot.ne]

/-- The canonical embedding of the ultraproduct into the complex algebra on its atoms. -/
noncomputable def embedding [Nonempty A] :
    ProductAlgebra u c ↪[language] Algebra (colour u c) where
  toFun := image u c
  inj' := image_injective u c
  map_fun' {n} f v := by
    let w (j : Fin n) : ∀ i, Algebra (c i) := Quotient.out (v j)
    have hv : v = fun j => (↑(w j) : ProductAlgebra u c) :=
      funext fun j => (Quotient.out_eq (v j)).symm
    rw [hv]
    exact (congrArg (image u c) (Ultraproduct.funMap_cast (u := u)
      (M := fun i => Algebra (c i)) f w)).trans (map_symbol u c f w)
  map_rel' r := nomatch r

end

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

end Cslib.RelationAlgebra.Monk
