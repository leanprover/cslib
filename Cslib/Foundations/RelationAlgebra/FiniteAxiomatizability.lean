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
TODO

## References

* [J. D. Monk, *On representable relation algebras*][Monk1964]
* [S. Givant, *Advanced Topics in Relation Algebras*][Givant2017b], Sections 18.5, 18.10 and 19.6
* [H. Andréka, R. D. Maddux and I. Németi, *Splitting in relation
  algebras*][AndrekaMadduxNemeti1991]
* [R. D. Maddux, *Nonfinite axiomatizability results for cylindric and relation
  algebras*][Maddux1989]

-/

@[expose] public section

universe u

open Filter FirstOrder FirstOrder.Language

/-- TODO -/
theorem FirstOrder.Language.Ultraproduct.model_iff_of_finite
    {L : Language} {I : Type*} {u : Ultrafilter I} {M : I → Type*}
    [∀ i, L.Structure (M i)] [∀ i, Nonempty (M i)] {T : L.Theory} (hT : T.Finite) :
    (u : Filter I).Product M ⊨ T ↔ ∀ᶠ i in u, M i ⊨ T := by
  simp only [Theory.model_iff, hT.eventually_all, Ultraproduct.sentence_realize]

/-- TODO -/
theorem FirstOrder.Language.Ultraproduct.eventually_model_iff_of_finite
    {L : Language} {I : Type*} {l : Filter I} {M : I → Type*}
    [∀ i, L.Structure (M i)] [∀ i, Nonempty (M i)] {T : L.Theory} (hT : T.Finite) :
    (∀ᶠ i in l, M i ⊨ T) ↔
      ∀ U : Ultrafilter I, (U : Filter I) ≤ l → (U : Filter I).Product M ⊨ T := by
  simp only [Ultraproduct.model_iff_of_finite hT]
  exact Filter.mem_iff_ultrafilter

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
    case compl => simp only [ComplexAlgebra.mem_compl, mem_image, Ultrafilter.eventually_not]
    case star => simp only [star_trivial, mem_image]
    case one =>
      change (∀ᶠ i in u, coord u a i = none) ↔ a = none
      cases a <;> simp [coord, NeBot.ne]
  map_rel' r := nomatch r

open Cardinal in
/-- TODO -/
theorem representable_of_separating [Infinite A]
    (size : #(I → A) ≤ lift #A)
    (sep : ∀ x y, (∀ᶠ i in u, c i x = c i y) → x = y) :
    ∃ _ : LawfulAtomStructure (atoms (colour u c)), Representable (Algebra (colour u c)) := by
  let diagonal (x : A) : Diversity u A := ↑(fun _ : I => x)
  have hd : Function.Injective (colour u c ∘ diagonal) :=
    fun x y h => sep x y (Quotient.exact h)
  have : Infinite (Diversity u A) := Infinite.of_injective diagonal hd.of_comp
  have lawful := lawful_of_infinite_range (colour u c)
    ((Set.infinite_range_of_injective hd).mono (Set.range_comp_subset_range _ _))
  -- TODO
  obtain ⟨e⟩ : Nonempty (Diversity u A ↪ A) := lift_mk_le'.mp (by
    rw [lift_id', lift_umax]
    exact mk_quotient_le.trans size)
  let colours : A ↪ Set.range (colour u c) :=
    ⟨Set.rangeFactorization _ ∘ diagonal, fun _ _ h => hd (congrArg Subtype.val h)⟩
  exact ⟨lawful, representable _ (e.trans colours)⟩

end Coloured

/-! TODO -/

/-- TODO -/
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

/-- TODO -/
abbrev PrefixAlgebra (B : Type u) (n : ℕ) := Coloured.Algebra (prefixColour B n)

namespace PrefixAlgebra

variable (B : Type u) [Nontrivial B]

/-- TODO -/
theorem isIntegral (n : ℕ) : IsIntegral (PrefixAlgebra B n) := inferInstance

/-- TODO -/
theorem not_representable [Finite B] (n : ℕ) : ¬ Representable (PrefixAlgebra B n) :=
  Coloured.not_representable _

/-- TODO -/
private theorem prefixColour_separates {α : Type u} {U : Ultrafilter ℕ}
    (hU : (U : Filter ℕ) ≤ atTop) (x y : ℕ → α)
    (h : ∀ᶠ n in U, prefixColour α n x = prefixColour α n y) : x = y := by
  funext i
  obtain ⟨n, hn, hi⟩ := (h.and ((eventually_ge_atTop i).filter_mono hU)).exists
  exact congrFun hn ⟨i, Nat.le_succ_of_le hi⟩

variable {T : language.Theory}

/-- TODO -/
private theorem model_of_embedding {M A : Type u} {C : Type*} {c : A → C}
    [language.Structure M] [LawfulAtomStructure (Coloured.atoms c)]
    (hT : ∀ (α : Type u) [RelationAlgebra α] [IsAtomic α] [TrivialStar α] [IsIntegral α],
      Representable α → α ⊨ T)
    (f : M ↪[language] Coloured.Algebra c) (h : ∀ a, ({a} : Coloured.Algebra c) ∈ Set.range f)
    (hr : Representable (Coloured.Algebra c)) : M ⊨ T := by
  obtain ⟨r, rfl⟩ := model_theory_iff.mp (Theory.IsUniversal.models_of_embedding f)
  let g := RelationAlgebraHom.ofFirstOrderHom f.toHom
  have := g.trivialStar_of_injective f.injective
  have := g.isIntegral_of_injective f.injective
  have : IsAtomic M := g.isAtomic_of_atoms_in_range f.injective fun b hb => by
    obtain ⟨a, rfl⟩ := ComplexAlgebra.isAtom_iff.mp hb
    exact h a
  exact hT M (hr.of_injective g f.injective)

open Cardinal in
/-- TODO -/
theorem eventually_model_of_atomic (hfin : T.Finite)
    (hT : ∀ (α : Type u) [RelationAlgebra α] [IsAtomic α] [TrivialStar α] [IsIntegral α],
      Representable α → α ⊨ T) :
    ∀ᶠ n in atTop, PrefixAlgebra B n ⊨ T := by
  apply (Ultraproduct.eventually_model_iff_of_finite hfin).mpr
  intro U hU
  obtain ⟨_, hr⟩ := Coloured.representable_of_separating U (prefixColour B)
    (by simp [← power_mul, mul_eq_self]) (prefixColour_separates hU)
  exact model_of_embedding hT (Coloured.ultraproductEmbedding U (prefixColour B))
    (fun a => ⟨_, Coloured.image_singleton U (prefixColour B) a⟩) hr

/-- TODO -/
theorem eventually_model (hfin : T.Finite)
    (hT : T ⊆ representableTheory.{u}) : ∀ᶠ n in atTop, PrefixAlgebra B n ⊨ T :=
  eventually_model_of_atomic B hfin fun α _ _ _ _ => subset_representableTheory_iff.mp hT α

end PrefixAlgebra

/-! TODO -/

/-- TODO -/
theorem representable_not_finitely_axiomatizable_of_atomic_symmetric_integral :
    ¬ ∃ T : language.Theory, T.Finite ∧
      ∀ (α : Type u) [RelationAlgebra α] [IsAtomic α] [TrivialStar α] [IsIntegral α],
        α ⊨ T ↔ Representable α := by
  rintro ⟨T, hfin, hT⟩
  let B := ULift.{u} Bool
  have : Nontrivial B := Equiv.ulift.nontrivial
  obtain ⟨n, hn⟩ := (PrefixAlgebra.eventually_model_of_atomic B hfin
    fun α _ _ _ _ => (hT α).mpr).exists
  exact PrefixAlgebra.not_representable B n ((hT _).mp hn)

/-- TODO -/
theorem representable_not_finitely_axiomatizable :
    ¬ ∃ T : language.Theory, T.Finite ∧
      ∀ (α : Type u) [RelationAlgebra α], α ⊨ T ↔ Representable α := by
  rintro ⟨T, hfin, hT⟩
  exact representable_not_finitely_axiomatizable_of_atomic_symmetric_integral.{u}
    ⟨T, hfin, fun α _ _ _ _ => hT α⟩

end Cslib.RelationAlgebra
