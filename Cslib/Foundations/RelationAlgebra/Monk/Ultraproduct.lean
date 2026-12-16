/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Cslib.Foundations.RelationAlgebra.FirstOrder
public import Cslib.Foundations.RelationAlgebra.Monk.Atoms
public import Mathlib.ModelTheory.Ultraproducts

/-!
# Ultraproducts of coloured atom structures

The ultraproduct of the complex algebras embeds into the complex algebra of the
ultraproduct of the atoms. An atom belongs to the image of an element exactly when
membership holds on a set in the ultrafilter. For composition we choose a pair of
witnesses in each factor where a factorization exists.
-/

@[expose] public section

open Filter FirstOrder FirstOrder.Language

namespace Cslib.RelationAlgebra.Monk

variable {I A : Type*} {C : I → Type*} (u : Ultrafilter I) (c : ∀ i, A → C i)

/-- Diversity atoms in the ultraproduct. -/
abbrev Diversity (u : Ultrafilter I) (A : Type*) := (u : Filter I).Product fun _ => A

/-- The colour of an ultraproduct atom is the class of its sequence of colours. -/
noncomputable def colour (x : Diversity u A) : (u : Filter I).Product C :=
  ↑(fun i => c i (Quotient.out x i))

theorem colour_mk (x : I → A) :
    colour u c (↑x) = ↑(fun i => c i (x i)) := by
  apply Quotient.sound
  have h : ∀ᶠ i in u, Quotient.out (↑x : Diversity u A) i = x i :=
    Quotient.mk_out (s := (u : Filter I).productSetoid (fun _ => A)) x
  exact h.mono fun i e => congrArg (c i) e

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
        ∀ᶠ i in u, c i (Quotient.out x i) = c i (Quotient.out y i) := Quotient.eq
  cases a <;> cases b <;> cases d <;>
    simp only [coord, Option.map_none, Option.map_some, Cycle, Option.some.injEq, eq, col,
      Ultrafilter.eventually_not, eventually_and] <;> simp [NeBot.ne]

private theorem exists_coord [Nonempty A] (x : I → Option A) :
    ∃ a, ∀ᶠ i in u, coord u a i = x i := by
  by_cases h : ∀ᶠ i in u, x i = none
  · exact ⟨none, h.mono fun _ e => e.symm⟩
  let f (i : I) := (x i).getD (Classical.arbitrary A)
  have hf : ∀ᶠ i in u, Quotient.out (↑f : Diversity u A) i = f i :=
    Quotient.mk_out (s := (u : Filter I).productSetoid (fun _ => A)) f
  refine ⟨some (↑f), ?_⟩
  filter_upwards [hf, Ultrafilter.eventually_not.mpr h] with i he hn
  change some (Quotient.out (↑f : Diversity u A) i) = x i
  rw [he]
  unfold f
  cases e : x i <;> simp_all

private theorem exists_label [Nonempty A] {p : I → Option A → Prop} :
    (∀ᶠ i in u, ∃ a, p i a) ↔ ∃ a, ∀ᶠ i in u, p i (coord u a i) := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := exists_coord u fun i => Classical.epsilon (p i)
    refine ⟨a, ?_⟩
    filter_upwards [h, ha] with i hi he
    rw [he]
    exact Classical.epsilon_spec hi
  · rintro ⟨a, ha⟩
    exact ha.mono fun i hi => ⟨_, hi⟩

/-- The first-order ultraproduct of the complex algebras. -/
abbrev ProductAlgebra := (u : Filter I).Product fun i => Algebra (c i)

/-- Interpret a class of sets of atoms as a set of classes of atoms. -/
noncomputable def image (x : ProductAlgebra u c) : Algebra (colour u c) :=
  ⟨{a | ∀ᶠ i in u, coord u a i ∈ Quotient.out x i}⟩

private theorem mem_image (x : ∀ i, Algebra (c i)) (a : Option (Diversity u A)) :
    a ∈ image u c (↑x) ↔ ∀ᶠ i in u, coord u a i ∈ x i := by
  have h : ∀ᶠ i in u, Quotient.out (↑x : ProductAlgebra u c) i = x i :=
    Quotient.mk_out (s := (u : Filter I).productSetoid (fun i => Algebra (c i))) x
  exact eventually_congr (h.mono fun i e => by rw [e])

theorem image_injective [Nonempty A] : Function.Injective (image u c) := by
  intro x y h
  apply Quotient.out_equiv_out.mp
  change ∀ᶠ i in u, Quotient.out x i = Quotient.out y i
  by_contra he
  have diff : ∀ᶠ i in u, ∃ a, ¬ (a ∈ Quotient.out x i ↔ a ∈ Quotient.out y i) := by
    filter_upwards [Ultrafilter.eventually_not.mpr he] with i hi
    exact not_forall.mp fun e => hi (ComplexAlgebra.ext e)
  obtain ⟨a, ha⟩ := (exists_label u).mp diff
  have eq : a ∈ image u c x ↔ a ∈ image u c y := by rw [h]
  apply Ultrafilter.eventually_not.mp ha
  simp only [image, ComplexAlgebra.mem_mk, Set.mem_ofPred_eq] at eq
  simpa only [iff_iff_implies_and_implies, eventually_and, Ultrafilter.eventually_imp] using eq

private theorem image_mul [Nonempty A] (x y : ∀ i, Algebra (c i)) :
    image u c (↑(fun i => x i * y i)) = image u c (↑x) * image u c (↑y) := by
  ext d
  simp only [mem_image, ComplexAlgebra.mem_mul, mem_cycles, cycle_iff]
  simp only [exists_label u, eventually_and]

variable [∀ i, LawfulAtomStructure (atoms (c i))] [LawfulAtomStructure (atoms (colour u c))]

private theorem map_symbol [Nonempty A] {n : ℕ} (f : language.Functions n)
    (v : Fin n → ∀ i, Algebra (c i)) :
    image u c (↑(fun i => Structure.funMap f fun j => v j i)) =
      Structure.funMap f (fun j => image u c (↑(v j))) := by
  cases f with
  | sup =>
    change image u c (↑(fun i => v 0 i ⊔ v 1 i)) = image u c (↑(v 0)) ⊔ image u c (↑(v 1))
    ext a
    simp only [mem_image, ComplexAlgebra.mem_sup, Ultrafilter.eventually_or]
  | inf =>
    change image u c (↑(fun i => v 0 i ⊓ v 1 i)) = image u c (↑(v 0)) ⊓ image u c (↑(v 1))
    ext a
    rw [mem_image]
    exact eventually_and.trans (and_congr (mem_image u c (v 0) a).symm
      (mem_image u c (v 1) a).symm)
  | compl =>
    change image u c (↑(fun i => (v 0 i)ᶜ)) = (image u c (↑(v 0)))ᶜ
    ext a
    simp only [mem_image, ComplexAlgebra.mem_compl, Ultrafilter.eventually_not]
  | mul => exact image_mul u c (v 0) (v 1)
  | star =>
    change image u c (↑(fun i => star (v 0 i))) = star (image u c (↑(v 0)))
    ext a
    simp only [mem_image, ComplexAlgebra.mem_star]
    rfl
  | one =>
    change image u c (↑(fun i => (1 : Algebra (c i)))) = 1
    ext a
    rw [mem_image]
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

end Cslib.RelationAlgebra.Monk
