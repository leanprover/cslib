/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Cslib.Foundations.RelationAlgebra.ColouredAtomStructure
public import Cslib.Foundations.RelationAlgebra.FirstOrder
public import Mathlib.ModelTheory.Ultraproducts

/-!
TODO

## References

* [S. Givant, *Advanced Topics in Relation Algebras*][Givant2017b], Sections 18.5, 18.10 and 19.6

-/

@[expose] public section

open Filter FirstOrder FirstOrder.Language

namespace Cslib.RelationAlgebra

/-! TODO -/

namespace Coloured

variable {I A : Type*} {C : I → Type*} (u : Ultrafilter I) (c : ∀ i, A → C i)

private theorem eventually_out {B : I → Type*} (x : ∀ i, B i) :
    ∀ᶠ i in u, Quotient.out (↑x : (u : Filter I).Product B) i = x i :=
  Quotient.mk_out (s := (u : Filter I).productSetoid B) x

/-- TODO -/
abbrev Diversity (u : Ultrafilter I) (A : Type*) := (u : Filter I).Product fun _ => A

/-- TODO -/
def colour : Diversity u A → (u : Filter I).Product C :=
  Quotient.map (fun x i => c i (x i)) fun _ _ h =>
    Eventually.mono h fun i e => congrArg (c i) e

@[simp]
theorem colour_mk (x : I → A) :
    colour u c (↑x) = ↑(fun i => c i (x i)) := rfl

/-- TODO -/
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

/-- TODO -/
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

/-- TODO -/
abbrev ProductAlgebra := (u : Filter I).Product fun i => Algebra (c i)

/-- TODO -/
noncomputable def image (x : ProductAlgebra u c) : Algebra (colour u c) :=
  ⟨{a | ∀ᶠ i in u, coord u a i ∈ Quotient.out x i}⟩

private theorem mem_image (x : ∀ i, Algebra (c i)) (a : Option (Diversity u A)) :
    a ∈ image u c (↑x) ↔ ∀ᶠ i in u, coord u a i ∈ x i :=
  eventually_congr ((eventually_out u x).mono fun i e => by rw [e])

/-- TODO -/
theorem image_singleton (a : Option (Diversity u A)) :
    image u c (↑(fun i => ({coord u a i} : Algebra (c i)))) = {a} := by
  ext b
  rw [mem_image]
  -- TODO
  exact (cycle_iff u c none b a).symm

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

/-- TODO -/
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
    case star => simp only [star_trivial, mem_image]
    case one =>
      change (∀ᶠ i in u, coord u a i = none) ↔ a = none
      cases a <;> simp [coord, NeBot.ne]
  map_rel' r := nomatch r

end Coloured

end Cslib.RelationAlgebra
