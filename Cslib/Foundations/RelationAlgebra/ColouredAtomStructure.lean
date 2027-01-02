/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Cslib.Foundations.RelationAlgebra.IntegralAtomStructure
public import Cslib.Foundations.RelationAlgebra.Representation
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
TODO

## References

* [H. Andréka, R. D. Maddux and I. Németi, *Splitting in relation
  algebras*][AndrekaMadduxNemeti1991]

-/

@[expose] public section

universe u

namespace Cslib.RelationAlgebra.IntegralAtom

variable {A : Type u} {C : Type*} (c : A → C)

/-- TODO -/
inductive ColourCycle : Cycle A Empty → Prop
  | left {x y z : A} : c x ≠ c y → ColourCycle (symm x, symm y, symm z)
  | right {x y z : A} : c y ≠ c z → ColourCycle (symm x, symm y, symm z)

@[simp]
theorem colourCycle_iff {x y z : A} :
    ColourCycle c (symm x, symm y, symm z) ↔ c x ≠ c y ∨ c y ≠ c z :=
  ⟨fun h => by cases h <;> simp_all, fun h => h.elim .left .right⟩

/-- TODO -/
def colourCycles : Set (Cycle A Empty) := {x | ColourCycle c x}

@[simp]
theorem cycleClosure_colourCycles {x y z : A} :
    CycleClosure (colourCycles c) (symm x, symm y, symm z) ↔ ¬ (c x = c y ∧ c y = c z) := by
  rw [cycleClosure_iff_of_isDiversity (by simp [Cycle.IsDiversity])]
  simp only [colourCycles, Cycle.left, Cycle.right, conv_symm, Set.mem_ofPred_eq, colourCycle_iff]
  grind

/-- TODO -/
abbrev ofColouring : AtomStructure (IntegralAtom A Empty) := ofCycles (colourCycles c)

/-- TODO -/
theorem lawfulAtomStructure_ofColouring (hc : ∀ x y, ∃ z, c z ≠ c x ∧ c z ≠ c y) :
    LawfulAtomStructure (ofColouring c) := by
  refine lawfulAtomStructure_ofCycles _ fun {r q p u t} hd h k => ?_
  match r, u, t, p, hd with
  | symm x, symm y, symm z, one, _ =>
    obtain rfl : q = symm x := by simpa using h
    exact ⟨symm z, by simp, by simp only [cycleClosure_colourCycles] at *; grind⟩
  | symm x, symm y, symm z, symm w, _ =>
    obtain ⟨f, hf, hg⟩ := hc x z
    exact ⟨symm f, by simp [hg], by simp only [cycleClosure_colourCycles]; grind⟩

/-! TODO -/

section FiniteColours

variable [LawfulAtomStructure (ofColouring c)]

/-- TODO -/
def colourBlock (b : C) : ComplexAlgebra (ofColouring c) := ⟨{t | ∃ a, c a = b ∧ symm a = t}⟩

/-- TODO -/
theorem colourBlock_mul_disjoint (b : C) :
    Disjoint (colourBlock c b * colourBlock c b) (colourBlock c b) := by
  apply disjoint_iff.mpr
  apply le_bot_iff.mp
  rintro t ⟨⟨r, ⟨x, hx, rfl⟩, s, ⟨y, hy, rfl⟩, h⟩, z, hz, rfl⟩
  exact ((cycleClosure_colourCycles c).mp h ⟨hx.trans hy.symm, hy.trans hz.symm⟩).elim

/-- TODO -/
theorem colourBlock_cover [Fintype (Set.range c)] :
    1ᶜ ≤ Finset.univ.sup (fun b : Set.range c => colourBlock c b) := by
  rintro (_ | a | ⟨⟨⟩, _⟩) h
  · exact (h rfl).elim
  · exact Finset.le_sup (f := fun b : Set.range c => colourBlock c b)
      (Finset.mem_univ ⟨c a, a, rfl⟩) ⟨a, rfl, rfl⟩

/-- TODO -/
theorem not_representable_ofColouring [Infinite A] [Finite (Set.range c)] :
    ¬ Representable (ComplexAlgebra (ofColouring c)) := by
  let _ := Fintype.ofFinite (Set.range c)
  intro h
  have : Infinite (ComplexAlgebra (ofColouring c)) :=
    Infinite.of_injective _
      ((ComplexAlgebra.singleton_injective (ofColouring c)).comp fun _ _ => symm.inj)
  exact (h.finite_of_finite_cover _ (colourBlock_cover c) fun b =>
    colourBlock_mul_disjoint c b).false

end FiniteColours

/-! TODO -/

/-- TODO -/
private def ConsistentAt {V : Type u} [LT V] (l : V → V → IntegralAtom A Empty) (z : V) : Prop :=
  ∀ x y, x < z → y < z → CycleClosure (colourCycles c) (l x z, l y z, l x y)

open Cardinal

/-- TODO -/
private theorem exists_filler [Infinite A] {V : Type u} (hv : #V = #A)
    {g : A → A} (hg : Function.Injective (c ∘ g)) (a b : A) :
    ∃ f : V → A, Function.Injective (c ∘ f) ∧ (∀ i, c (f i) ≠ c a) ∧ (∀ i, c (f i) ≠ c b) := by
  let bad := (c ∘ g) ⁻¹' {c a, c b}
  have hb : bad.Finite := ((Set.finite_singleton _).insert _).preimage hg.injOn
  obtain ⟨e⟩ : Nonempty (V ≃ ↥(badᶜ)) := Cardinal.eq.mp <| hv.trans
    (mk_compl_of_infinite bad (hb.mk_lt_aleph0.trans_le (aleph0_le_mk A))).symm
  refine ⟨fun i => g (e i), hg.comp (Subtype.val_injective.comp e.injective), ?_, ?_⟩
  · exact fun i h => (e i).prop (Or.inl h)
  · exact fun i h => (e i).prop (Or.inr h)

/-- TODO -/
private theorem exists_labelling [Infinite A] [LinearOrder A] {g : A → A}
    (hg : Function.Injective (c ∘ g)) :
    ∃ l : (ℕ ×ₗ A) → (ℕ ×ₗ A) → IntegralAtom A Empty, (∀ x y, l x y = l y x) ∧
      (∀ x y, l x y = one ↔ x = y) ∧
      ∀ x y a b, CycleClosure (colourCycles c) (symm a, symm b, l x y) →
        ∃ z : {z // ConsistentAt c l z}, l x z = symm a ∧ l z y = symm b := by
  let V := ℕ ×ₗ A
  have hv : #V = #A := by
    change #(ℕ × A) = #A
    simp [mk_prod]
  have mul := Cardinal.mul_eq_self (aleph0_le_mk A)
  obtain ⟨code⟩ : Nonempty (V × V × A × A ≃ A) := Cardinal.eq.mp (by simp [mk_prod, hv, mul])
  choose f hf ha hb using exists_filler c hv hg
  let row (z i : V) :=
    let (x, y, a, b) := code.symm (ofLex z).2
    if i = x then a else if i = y then b else f a b i
  let l (x y : V) : IntegralAtom A Empty :=
    if x = y then one else symm (if x < y then row y x else row x y)
  have sym (x y : V) : l x y = l y x := by
    unfold l
    split_ifs <;> grind
  have lt {x y : V} (h : x < y) : l x y = symm (row y x) := by simp [l, h.ne, h]
  refine ⟨l, sym, by simp [l], ?_⟩
  intro x y a b h
  let n := max (ofLex x).1 (ofLex y).1 + 1
  let z := toLex (n, code (x, y, a, b))
  have hr (i : V) : row z i = if i = x then a else if i = y then b else f a b i := by
    simp [row, z]
  have hx : x < z := Prod.Lex.lt_iff.mpr (.inl (Nat.lt_succ_of_le (le_max_left ..)))
  have hy : y < z := Prod.Lex.lt_iff.mpr (.inl (Nat.lt_succ_of_le (le_max_right ..)))
  refine ⟨⟨z, ?_⟩, by simp [lt hx, hr], ?_⟩
  · intro i j hi hj
    rw [lt hi, lt hj]
    by_cases hij : i = j
    · subst j; simp [l]
    by_cases he : c (row z i) = c (row z j)
    · have pair : i = x ∧ j = y ∨ i = y ∧ j = x := by
        have hne : c (f a b i) ≠ c (f a b j) := fun e => hij (hf a b e)
        grind
      rcases pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simpa [hr, Ne.symm hij] using h
      · rw [sym]
        simpa [hr, hij] using h.swap
    · simp [l, hij, he]
  · rw [sym, lt hy, hr]
    split
    · subst y; simpa [l, eq_comm] using h
    · simp

/-- TODO -/
theorem representable_ofColouring_of_injective_comp [Infinite A]
    [LawfulAtomStructure (ofColouring c)] {g : A → A} (hg : Function.Injective (c ∘ g)) :
    Representable (ComplexAlgebra (ofColouring c)) := by
  classical
  let _ : LinearOrder A := linearOrderOfSTO WellOrderingRel
  obtain ⟨l, sym, diag, extend⟩ := exists_labelling c hg
  let X := {z // ConsistentAt c l z}
  let a := Classical.arbitrary A
  let x := toLex (0, a)
  obtain ⟨z, _⟩ := extend x x a a (by simp [(diag x x).mpr rfl])
  have : Nonempty X := ⟨z⟩
  have apex (i j k : X) (hi : i < k) (hj : j < k) :
      CycleClosure (colourCycles c) (l i k, l j k, l i j) := k.prop i j hi hj
  have refl (i j : X) : CycleClosure (colourCycles c) (l i i, l i j, l i j) := by
    simp [(diag i i).mpr rfl]
  let f : (AtomStructure.pair X).BoundedHom (ofColouring c) :=
    { toFun := fun p => l p.1 p.2
      map_conv' := fun p => (sym _ _).trans (conv_eq_self _).symm
      map_mem_id' := ((diag _ _).trans Subtype.ext_iff.symm).mpr
      mem_id_of_map' := ((diag _ _).trans Subtype.ext_iff.symm).mp
      map_cycles' := by
        rintro ⟨x, z⟩ ⟨_, y⟩ ⟨_, _⟩ ⟨rfl, rfl, rfl⟩
        change CycleClosure (colourCycles c) (l x z, l z y, l x y)
        grind [CycleClosure.flip, CycleClosure.swap]
      exists_cycle' := by
        rintro r s ⟨x, y⟩ h
        match r, s with
        | one, s =>
          exact ⟨(x, x), (x, y), (diag x x).mpr rfl, cycleClosure_one_left.mp h, rfl, rfl, rfl⟩
        | symm a, one =>
          exact ⟨(x, y), (y, y), cycleClosure_one_right.mp h, (diag y y).mpr rfl, rfl, rfl, rfl⟩
        | symm a, symm b =>
          obtain ⟨z, hr, hs⟩ := extend x y a b h
          exact ⟨(x, z), (z, y), hr, hs, rfl, rfl, rfl⟩ }
  exact IsSimple.representable_of_hom ((ComplexAlgebra.pairEquiv X).toHom.comp
    (ComplexAlgebra.comap f))

end Cslib.RelationAlgebra.IntegralAtom
