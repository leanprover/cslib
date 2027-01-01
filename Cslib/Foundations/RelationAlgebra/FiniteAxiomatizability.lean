/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Cslib.Foundations.RelationAlgebra.ColouredAtomStructure
public import Cslib.Foundations.RelationAlgebra.FirstOrder
public import Mathlib.ModelTheory.Satisfiability
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Restriction
import all Cslib.Foundations.RelationAlgebra.FirstOrder
import Mathlib.Order.Filter.AtTopBot.Finset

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

universe u v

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

/-- TODO -/
noncomputable def coord (a : Option (Diversity u A)) (i : I) : Option A :=
  a.map fun (x : Diversity u A) => Quotient.out x i

private theorem eventually_coord_eq (a b : Option (Diversity u A)) :
    (∀ᶠ i in u, coord u a i = coord u b i) ↔ a = b := by
  have eq (x y : Diversity u A) :
      (∀ᶠ i in u, Quotient.out x i = Quotient.out y i) ↔ x = y :=
    Quotient.out_equiv_out (x := x)
  cases a <;> cases b <;> simp [coord, NeBot.ne, eq]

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
    simp only [coord, Option.map_none, Option.map_some, cycle_none_left, cycle_none_right,
      cycle_none_last, cycle_some, Option.some.injEq, eq, col,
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

/-- TODO -/
noncomputable def ultraproductEquiv [Nonempty A] :
    (atoms (colour u c)).Equiv (AtomStructure.ultraproduct u fun i => atoms (c i)) where
  toEquiv := Equiv.ofBijective
    (fun a => (↑(coord u a) : (u : Filter I).Product fun _ => Option A)) (by
      refine ⟨fun a b h => (eventually_coord_eq u a b).mp (Quotient.exact h), ?_⟩
      rintro ⟨x⟩
      obtain ⟨a, ha⟩ :=
        (exists_label u (p := fun i a => a = x i)).mp (.of_forall fun i => ⟨x i, rfl⟩)
      exact ⟨a, Quotient.sound ha⟩)
  map_conv' _ := rfl
  map_mem_id' {a} := by
    exact (AtomStructure.mk_mem_ultraproduct_id u _).trans (eventually_coord_eq u a none)
  map_cycles' := by
    exact (AtomStructure.mk_mem_ultraproduct_cycles u _).trans (cycle_iff u c _ _ _).symm

instance [Nonempty A] [∀ i, LawfulAtomStructure (atoms (c i))] :
    LawfulAtomStructure (atoms (colour u c)) :=
  .of_equiv (ultraproductEquiv u c)

/-- TODO -/
noncomputable def ultraproductHom [Nonempty A] [∀ i, LawfulAtomStructure (atoms (c i))] :
    RelationAlgebraHom (ComplexAlgebra.Ultraproduct u fun i => atoms (c i))
      (Algebra (colour u c)) :=
  (ComplexAlgebra.comapEquiv (ultraproductEquiv u c)).toHom.comp
    (ComplexAlgebra.ultraproductHom u fun i => atoms (c i))

theorem ultraproductHom_injective [Nonempty A] [∀ i, LawfulAtomStructure (atoms (c i))] :
    Function.Injective (ultraproductHom u c) :=
  (ComplexAlgebra.comapEquiv (ultraproductEquiv u c)).toHom_injective.comp
    (ComplexAlgebra.ultraproductHom_injective u fun i => atoms (c i))

instance [Infinite A] : Infinite (Diversity u A) := by
  let d (a : A) : Diversity u A := ↑(fun _ : I => a)
  have hd : Function.Injective d := fun _ _ h => eventually_const.mp (Quotient.exact h)
  exact .of_injective d hd

open Cardinal in
/-- TODO -/
theorem representable_iff {B : Type*} (c : A → B) [Infinite A] [LawfulAtomStructure (atoms c)] :
    Representable (Algebra c) ↔ (Set.range c).Infinite := by
  classical
  constructor
  · intro hr hfin
    have := hfin.to_subtype
    exact not_representable c hr
  intro hc
  let u : Ultrafilter (Finset A) := Ultrafilter.of atTop
  let d := fun _ : Finset A => c
  let code (s : Finset A) : Set ↥s ↪ Set.range c :=
    (nonempty_embedding_nat _).some.trans hc.natEmbedding
  let encode (X : Set A) (s : Finset A) := Set.rangeSplitting c (code s {a | a.val ∈ X})
  let atom (X : Set A) : Diversity u A := ↑(encode X)
  have hinj : Function.Injective (colour u d ∘ atom) := by
    intro X Y h
    have he : ∀ᶠ s in u, c (encode X s) = c (encode Y s) := Quotient.exact h
    ext a
    have ha := (eventually_finset_mem_atTop a).filter_mono (Ultrafilter.of_le _)
    obtain ⟨s, hs, ha⟩ := (he.and ha).exists
    simp only [encode, Set.apply_rangeSplitting] at hs
    exact Set.ext_iff.mp ((code s).injective (Subtype.ext hs)) ⟨a, ha⟩
  -- TODO
  obtain ⟨e⟩ : Nonempty ((Finset A → A) ≃ Set A) := Cardinal.eq.mp (by
    simp [mk_set, mk_finset_of_infinite, power_self_eq (aleph0_le_mk A)])
  have hr := representable_of_injective_comp (colour u d) (g := atom ∘ e ∘ Quotient.out)
    (hinj.comp (e.injective.comp Quotient.out_injective))
  exact hr.of_injective ((ultraproductHom u d).comp (Ultraproduct.diagonal u (Algebra c)))
    ((ultraproductHom_injective u d).comp (Ultraproduct.diagonal_injective u (Algebra c)))

theorem representable_ultraproduct [Infinite A] [∀ i, LawfulAtomStructure (atoms (c i))]
    (h : (Set.range (colour u c)).Infinite) :
    Representable (ComplexAlgebra.Ultraproduct u fun i => atoms (c i)) :=
  ((representable_iff (colour u c)).mpr h).of_injective _ (ultraproductHom_injective u c)

end Coloured

section

variable {I : Type v} {l : Filter I} {M : I → Type (max u v)} [∀ i, RelationAlgebra (M i)]
  [∀ i, CompatibleRelationAlgebra (M i)] [∀ i, IsAtomic (M i)] [∀ i, TrivialStar (M i)]
  [∀ i, IsIntegral (M i)]

/-- TODO -/
theorem eventually_model_of_representable_ultraproduct {T : Language.relationAlgebra.Theory}
    (hM : ∀ U : Ultrafilter I, (U : Filter I) ≤ l → Representable ((U : Filter I).Product M))
    (hfin : T.Finite)
    (hT : ∀ (α : Type (max u v)) [RelationAlgebra α] [CompatibleRelationAlgebra α] [IsAtomic α]
      [TrivialStar α] [IsIntegral α], Representable α → α ⊨ T) :
    ∀ᶠ i in l, M i ⊨ T :=
  (Ultraproduct.eventually_model_iff_of_finite hfin).mpr fun U hU => hT _ (hM U hU)

theorem representable_not_finitely_axiomatizable_of_ultraproduct [l.NeBot]
    (hn : ∀ i, ¬ Representable (M i))
    (hM : ∀ U : Ultrafilter I, (U : Filter I) ≤ l → Representable ((U : Filter I).Product M)) :
    ¬ ∃ T : Language.relationAlgebra.Theory, T.Finite ∧
      ∀ (α : Type (max u v)) [RelationAlgebra α] [CompatibleRelationAlgebra α] [IsAtomic α]
        [TrivialStar α] [IsIntegral α], α ⊨ T ↔ Representable α := by
  rintro ⟨T, hfin, hT⟩
  obtain ⟨i, hi⟩ := (eventually_model_of_representable_ultraproduct hM hfin
    fun α _ _ _ _ _ => (hT α).mpr).exists
  exact hn i ((hT _).mp hi)

end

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
theorem not_representable [Finite B] (n : ℕ) : ¬ Representable (PrefixAlgebra B n) :=
  Coloured.not_representable _

/-- TODO -/
private theorem prefixColour_separates {α : Type u} {U : Ultrafilter ℕ}
    (hU : (U : Filter ℕ) ≤ atTop) (x y : ℕ → α)
    (h : ∀ᶠ n in U, prefixColour α n x = prefixColour α n y) : x = y := by
  funext i
  obtain ⟨n, hn, hi⟩ := (h.and ((eventually_ge_atTop i).filter_mono hU)).exists
  exact congrFun hn ⟨i, Nat.le_succ_of_le hi⟩

theorem representable_ultraproduct {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop) :
    Representable ((U : Filter ℕ).Product (PrefixAlgebra B)) := by
  let diagonal (x : ℕ → B) : Coloured.Diversity U (ℕ → B) := ↑(fun _ : ℕ => x)
  have hd : Function.Injective (Coloured.colour U (prefixColour B) ∘ diagonal) :=
    fun x y h => prefixColour_separates hU x y (Quotient.exact h)
  exact Coloured.representable_ultraproduct U (prefixColour B)
    ((Set.infinite_range_of_injective hd).mono (Set.range_comp_subset_range _ _))

end PrefixAlgebra

/-! TODO -/

/-- TODO -/
theorem representable_not_finitely_axiomatizable_of_atomic_symmetric_integral :
    ¬ ∃ T : Language.relationAlgebra.Theory, T.Finite ∧
      ∀ (α : Type u) [RelationAlgebra α] [CompatibleRelationAlgebra α] [IsAtomic α]
        [TrivialStar α] [IsIntegral α], α ⊨ T ↔ Representable α := by
  let B := ULift.{u} Bool
  have : Nontrivial B := Equiv.ulift.nontrivial
  exact representable_not_finitely_axiomatizable_of_ultraproduct (l := atTop)
    (PrefixAlgebra.not_representable B) fun _ => PrefixAlgebra.representable_ultraproduct B

/-- TODO -/
theorem representable_not_finitely_axiomatizable :
    ¬ ∃ T : Language.relationAlgebra.Theory, T.Finite ∧
      ∀ (α : Type u) [RelationAlgebra α] [CompatibleRelationAlgebra α],
        α ⊨ T ↔ Representable α := by
  rintro ⟨T, hfin, hT⟩
  exact representable_not_finitely_axiomatizable_of_atomic_symmetric_integral.{u}
    ⟨T, hfin, fun α _ _ _ _ _ => hT α⟩

theorem_wanted
    _root_.FirstOrder.Language.Theory.representableRelationAlgebra_not_finitely_axiomatizable :
    ¬ ∃ T : Language.relationAlgebra.Theory, T.Finite ∧
      ∀ φ : Language.relationAlgebra.Sentence,
        T ⊨ᵇ φ ↔ Theory.representableRelationAlgebra ⊨ᵇ φ := by
  rintro ⟨T, hfin, hT⟩
  refine representable_not_finitely_axiomatizable.{0}
    ⟨T, hfin, fun α _ _ => ⟨fun _ => ?_, fun h => ?_⟩⟩
  · have : α ⊨ Theory.representableRelationAlgebra := (Theory.model_iff _).mpr fun ψ hψ =>
      ((hT ψ).mpr (Theory.models_sentence_of_mem hψ)).realize_sentence α
    exact (❰representable_of_model_representableRelationAlgebra❱)
  · have : α ⊨ Theory.representableRelationAlgebra := ⟨fun _ hψ => hψ α h⟩
    exact (Theory.model_iff _).mpr fun ψ hψ =>
      ((hT ψ).mp (Theory.models_sentence_of_mem hψ)).realize_sentence α

end Cslib.RelationAlgebra
