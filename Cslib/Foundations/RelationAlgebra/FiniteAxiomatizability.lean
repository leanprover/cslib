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

namespace IntegralAtom

variable {I A : Type*} {C : I → Type*} (u : Ultrafilter I) (c : ∀ i, A → C i)

private theorem eventually_out {B : I → Type*} (x : ∀ i, B i) :
    ∀ᶠ i in u, Quotient.out (↑x : (u : Filter I).Product B) i = x i :=
  Quotient.mk_out (s := (u : Filter I).productSetoid B) x

/-- TODO -/
def ultraproductColouring : ((u : Filter I).Product fun _ => A) → (u : Filter I).Product C :=
  Quotient.map (fun x i => c i (x i)) fun _ _ h =>
    Eventually.mono h fun i e => congrArg (c i) e

/-- TODO -/
noncomputable def ultraproductCoord (a : IntegralAtom ((u : Filter I).Product fun _ => A) Empty)
    (i : I) : IntegralAtom A Empty :=
  match a with
  | one => one
  | symm x => symm (Quotient.out x i)

private theorem eventually_coord_eq
    (a b : IntegralAtom ((u : Filter I).Product fun _ => A) Empty) :
    (∀ᶠ i in u, ultraproductCoord u a i = ultraproductCoord u b i) ↔ a = b := by
  have eq (x y : (u : Filter I).Product fun _ => A) :
      (∀ᶠ i in u, Quotient.out x i = Quotient.out y i) ↔ x = y :=
    Quotient.out_equiv_out (x := x)
  rcases a with _ | _ | ⟨⟨⟩, _⟩ <;> rcases b with _ | _ | ⟨⟨⟩, _⟩ <;>
    simp [ultraproductCoord, NeBot.ne, eq]

private theorem cycle_iff (r s t : IntegralAtom ((u : Filter I).Product fun _ => A) Empty) :
    CycleClosure (colourCycles (ultraproductColouring u c)) (r, s, t) ↔
      ∀ᶠ i in u, CycleClosure (colourCycles (c i))
        (ultraproductCoord u r i, ultraproductCoord u s i, ultraproductCoord u t i) := by
  have eq (x y : (u : Filter I).Product fun _ => A) :
      x = y ↔ ∀ᶠ i in u, Quotient.out x i = Quotient.out y i := Quotient.out_equiv_out.symm
  have col (x y : (u : Filter I).Product fun _ => A) :
      ultraproductColouring u c x = ultraproductColouring u c y ↔
        ∀ᶠ i in u, c i (Quotient.out x i) = c i (Quotient.out y i) := by
    conv_lhs => rw [← Quotient.out_eq x, ← Quotient.out_eq y]
    exact Quotient.eq
  rcases r with _ | _ | ⟨⟨⟩, _⟩ <;> rcases s with _ | _ | ⟨⟨⟩, _⟩ <;>
    rcases t with _ | _ | ⟨⟨⟩, _⟩ <;>
    simp only [ultraproductCoord, cycleClosure_one_left, cycleClosure_one_right,
      cycleClosure_one_conv, cycleClosure_colourCycles, conv_one, conv_symm, symm.injEq, eq, col,
      Ultrafilter.eventually_not, eventually_and] <;> simp [NeBot.ne]

/-- TODO -/
private theorem exists_label [Nonempty A] {p : I → IntegralAtom A Empty → Prop} :
    (∀ᶠ i in u, ∃ a, p i a) ↔ ∃ a, ∀ᶠ i in u, p i (ultraproductCoord u a i) := by
  simp only [exists_iff_of_isEmpty, Ultrafilter.eventually_or]
  refine or_congr Iff.rfl ⟨fun h => ?_, ?_⟩
  · let f (i : I) := Classical.epsilon fun a => p i (symm a)
    refine ⟨↑f, ?_⟩
    filter_upwards [h, eventually_out u f] with i hi he
    change p i (symm (Quotient.out (↑f : (u : Filter I).Product fun _ => A) i))
    rw [he]
    exact Classical.epsilon_spec hi
  · rintro ⟨a, ha⟩
    exact ha.mono fun i hi => ⟨Quotient.out a i, hi⟩

/-- TODO -/
noncomputable def ofColouringEquivUltraproduct [Nonempty A] :
    (ofColouring (ultraproductColouring u c)).Equiv
      (AtomStructure.ultraproduct u fun i => ofColouring (c i)) where
  toEquiv := Equiv.ofBijective
    (fun a => (↑(ultraproductCoord u a) : (u : Filter I).Product fun _ => IntegralAtom A Empty)) (by
      refine ⟨fun a b h => (eventually_coord_eq u a b).mp (Quotient.exact h), ?_⟩
      rintro ⟨x⟩
      obtain ⟨a, ha⟩ :=
        (exists_label u (p := fun i a => a = x i)).mp (.of_forall fun i => ⟨x i, rfl⟩)
      exact ⟨a, Quotient.sound ha⟩)
  map_conv' a := by rcases a with _ | _ | ⟨⟨⟩, _⟩ <;> rfl
  map_mem_id' {a} := by
    exact (AtomStructure.mk_mem_ultraproduct_id u _).trans (eventually_coord_eq u a one)
  map_cycles' := by
    exact (AtomStructure.mk_mem_ultraproduct_cycles u _).trans (cycle_iff u c _ _ _).symm

instance [Nonempty A] [∀ i, LawfulAtomStructure (ofColouring (c i))] :
    LawfulAtomStructure (ofColouring (ultraproductColouring u c)) :=
  .of_equiv (ofColouringEquivUltraproduct u c)

/-- TODO -/
noncomputable def ofColouringUltraproductHom [Nonempty A]
    [∀ i, LawfulAtomStructure (ofColouring (c i))] :
    RelationAlgebraHom (ComplexAlgebra.Ultraproduct u fun i => ofColouring (c i))
      (ComplexAlgebra (ofColouring (ultraproductColouring u c))) :=
  (ComplexAlgebra.comapEquiv (ofColouringEquivUltraproduct u c)).toHom.comp
    (ComplexAlgebra.ultraproductHom u fun i => ofColouring (c i))

theorem ofColouringUltraproductHom_injective [Nonempty A]
    [∀ i, LawfulAtomStructure (ofColouring (c i))] :
    Function.Injective (ofColouringUltraproductHom u c) :=
  (ComplexAlgebra.comapEquiv (ofColouringEquivUltraproduct u c)).toHom_injective.comp
    (ComplexAlgebra.ultraproductHom_injective u fun i => ofColouring (c i))

instance [Infinite A] : Infinite ((u : Filter I).Product fun _ => A) := by
  let d (a : A) : (u : Filter I).Product fun _ => A := ↑(fun _ : I => a)
  have hd : Function.Injective d := fun _ _ h => eventually_const.mp (Quotient.exact h)
  exact .of_injective d hd

open Cardinal in
/-- TODO -/
theorem representable_ofColouring_iff {B : Type*} (c : A → B) [Infinite A]
    [LawfulAtomStructure (ofColouring c)] :
    Representable (ComplexAlgebra (ofColouring c)) ↔ (Set.range c).Infinite := by
  classical
  constructor
  · intro hr hfin
    have := hfin.to_subtype
    exact not_representable_ofColouring c hr
  intro hc
  let u : Ultrafilter (Finset A) := Ultrafilter.of atTop
  let d := fun _ : Finset A => c
  let code (s : Finset A) : Set ↥s ↪ Set.range c :=
    (nonempty_embedding_nat _).some.trans hc.natEmbedding
  let encode (X : Set A) (s : Finset A) := Set.rangeSplitting c (code s {a | a.val ∈ X})
  let atom (X : Set A) : (u : Filter (Finset A)).Product fun _ => A := ↑(encode X)
  have hinj : Function.Injective (ultraproductColouring u d ∘ atom) := by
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
  have hr := representable_ofColouring_of_injective_comp (ultraproductColouring u d)
    (g := atom ∘ e ∘ Quotient.out) (hinj.comp (e.injective.comp Quotient.out_injective))
  exact hr.of_injective
    ((ofColouringUltraproductHom u d).comp
      (Ultraproduct.diagonal u (ComplexAlgebra (ofColouring c))))
    ((ofColouringUltraproductHom_injective u d).comp
      (Ultraproduct.diagonal_injective u (ComplexAlgebra (ofColouring c))))

theorem representable_ultraproduct_ofColouring [Infinite A]
    [∀ i, LawfulAtomStructure (ofColouring (c i))]
    (h : (Set.range (ultraproductColouring u c)).Infinite) :
    Representable (ComplexAlgebra.Ultraproduct u fun i => ofColouring (c i)) :=
  ((representable_ofColouring_iff (ultraproductColouring u c)).mpr h).of_injective _
    (ofColouringUltraproductHom_injective u c)

end IntegralAtom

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

end

/-! TODO -/

/-- TODO -/
def minColouring (A : Type u) [Encodable A] (n : ℕ) (a : A) : Fin (n + 3) :=
  ⟨min (Encodable.encode a) (n + 2), by omega⟩

section

variable (A : Type u) [Denumerable A]

instance (n : ℕ) : LawfulAtomStructure (IntegralAtom.ofColouring (minColouring A n)) := by
  refine IntegralAtom.lawfulAtomStructure_ofColouring _ fun a b => ?_
  by_cases h₀ : minColouring A n (Denumerable.ofNat A 0) ≠ minColouring A n a ∧
      minColouring A n (Denumerable.ofNat A 0) ≠ minColouring A n b
  · exact ⟨_, h₀⟩
  by_cases h₁ : minColouring A n (Denumerable.ofNat A 1) ≠ minColouring A n a ∧
      minColouring A n (Denumerable.ofNat A 1) ≠ minColouring A n b
  · exact ⟨_, h₁⟩
  refine ⟨Denumerable.ofNat A 2, ?_⟩
  simp only [minColouring, ne_eq, Fin.mk.injEq, not_and_or, not_not,
    Denumerable.encode_ofNat] at *
  omega

/-- TODO -/
theorem not_representable_minColouring (n : ℕ) :
    ¬ Representable (ComplexAlgebra (IntegralAtom.ofColouring (minColouring A n))) :=
  IntegralAtom.not_representable_ofColouring _

theorem representable_ultraproduct_minColouring {U : Ultrafilter ℕ}
    (hU : (U : Filter ℕ) ≤ atTop) :
    Representable ((U : Filter ℕ).Product fun n =>
      ComplexAlgebra (IntegralAtom.ofColouring (minColouring A n))) := by
  let diagonal (x : A) : (U : Filter ℕ).Product fun _ => A := ↑(fun _ : ℕ => x)
  have hd : Function.Injective
      (IntegralAtom.ultraproductColouring U (minColouring A) ∘ diagonal) := by
    intro x y h
    have he : ∀ᶠ n in U, minColouring A n x = minColouring A n y := Quotient.exact h
    obtain ⟨n, hn, hx, hy⟩ := (he.and (((eventually_ge_atTop (Encodable.encode x)).and
      (eventually_ge_atTop (Encodable.encode y))).filter_mono hU)).exists
    have := congrArg Fin.val hn
    simp only [minColouring] at this
    exact Encodable.encode_injective (by omega)
  exact IntegralAtom.representable_ultraproduct_ofColouring U (minColouring A)
    ((Set.infinite_range_of_injective hd).mono (Set.range_comp_subset_range _ _))

theorem eventually_model_minColouring {T : Language.relationAlgebra.Theory} (hfin : T.Finite)
    (hT : ∀ (α : Type u) [RelationAlgebra α] [CompatibleRelationAlgebra α] [IsAtomic α]
      [TrivialStar α] [IsIntegral α], Representable α → α ⊨ T) :
    ∀ᶠ n in atTop, ComplexAlgebra (IntegralAtom.ofColouring (minColouring A n)) ⊨ T :=
  eventually_model_of_representable_ultraproduct
    (fun _ => representable_ultraproduct_minColouring A) hfin hT

end

/-! TODO -/

/-- TODO -/
theorem representable_not_finitely_axiomatizable_of_atomic_symmetric_integral :
    ¬ ∃ T : Language.relationAlgebra.Theory, T.Finite ∧
      ∀ (α : Type u) [RelationAlgebra α] [CompatibleRelationAlgebra α] [IsAtomic α]
        [TrivialStar α] [IsIntegral α], α ⊨ T ↔ Representable α := by
  rintro ⟨T, hfin, hT⟩
  obtain ⟨n, hn⟩ := (eventually_model_minColouring (ULift.{u} ℕ) hfin
    fun α _ _ _ _ _ => (hT α).mpr).exists
  exact not_representable_minColouring _ n ((hT _).mp hn)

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
