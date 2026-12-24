/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Cslib.Foundations.RelationAlgebra.AtomStructure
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

namespace Cslib.RelationAlgebra.Coloured

variable {A : Type u} {C : Type*} (c : A → C)

/-- TODO -/
inductive Cycle : Option A → Option A → Option A → Prop
  | idLeft (a : Option A) : Cycle none a a
  | idRight (a : Option A) : Cycle a none a
  | idConv (a : Option A) : Cycle a a none
  | diversity {a b d : A} : ¬ (c a = c b ∧ c b = c d) → Cycle (some a) (some b) (some d)

/-- TODO -/
def atoms : AtomStructure (Option A) where
  conv := id
  id := {none}
  cycles := {(a, b, d) | Cycle c a b d}

@[simp]
theorem mem_cycles {a b d : Option A} : (a, b, d) ∈ (atoms c).cycles ↔ Cycle c a b d := .rfl

@[simp]
theorem cycle_none_left (a b : Option A) : Cycle c none a b ↔ a = b :=
  ⟨fun h => by cases h <;> rfl, fun h => h ▸ .idLeft a⟩

@[simp]
theorem cycle_none_right (a b : Option A) : Cycle c a none b ↔ a = b :=
  ⟨fun h => by cases h <;> rfl, fun h => h ▸ .idRight a⟩

@[simp]
theorem cycle_none_last (a b : Option A) : Cycle c a b none ↔ a = b :=
  ⟨fun h => by cases h <;> rfl, fun h => h ▸ .idConv a⟩

@[simp]
theorem cycle_some (a b d : A) :
    Cycle c (some a) (some b) (some d) ↔ ¬ (c a = c b ∧ c b = c d) :=
  ⟨fun h => by cases h; assumption, .diversity⟩

theorem Cycle.flip {c : A → C} {a b d} (h : Cycle c a b d) : Cycle c a d b := by
  cases h <;> simp
  grind

theorem Cycle.swap {c : A → C} {a b d} (h : Cycle c a b d) : Cycle c b a d := by
  cases h <;> simp
  grind

/-- TODO -/
theorem lawful_atoms (hc : ∀ a b, ∃ d, c d ≠ c a ∧ c d ≠ c b) :
    LawfulAtomStructure (atoms c) where
  assoc {r q p s t} h k := by
    simp only [mem_cycles] at *
    match r, s, t, p with
    | none, s, t, p => exact ⟨s, (cycle_none_left c q p).mp h ▸ k, by simp⟩
    | some a, none, t, p => exact ⟨some a, (cycle_none_left c t q).mp k ▸ h, by simp⟩
    | some a, some b, none, p =>
      exact ⟨p, by simp, (cycle_none_right c _ q).mp k ▸ h⟩
    | some a, some b, some d, none =>
      have : some a = q := (cycle_none_last c _ _).mp h
      exact ⟨some d, by simp, by subst q; simp only [cycle_some] at *; grind⟩
    | some a, some b, some d, some e =>
      obtain ⟨f, hf, hg⟩ := hc a d
      exact ⟨some f, by simp [hg], by simp only [cycle_some]; grind⟩
  id_cycle_right {s r p} hs h := by
    obtain rfl : s = none := hs
    exact ((cycle_none_right c r p).mp h).symm
  exists_id_cycle_right r := ⟨none, rfl, .idRight r⟩
  cycle_left h := Cycle.flip h

/-- TODO -/
theorem lawful_of_infinite_range (h : (Set.range c).Infinite) : LawfulAtomStructure (atoms c) := by
  classical
  apply lawful_atoms
  intro a b
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := h.exists_notMem_finset {c a, c b}
  exact ⟨x, by simpa using hx⟩

/-- TODO -/
abbrev Algebra := ComplexAlgebra (atoms c)

instance : TrivialStar (Algebra c) where
  star_trivial x := SetLike.coe_injective (Set.image_id x.carrier)

instance isIntegral [LawfulAtomStructure (atoms c)] : IsIntegral (Algebra c) :=
  (ComplexAlgebra.isIntegral_iff _).mpr ⟨none, rfl⟩

/-! TODO -/

section FiniteColours

variable [LawfulAtomStructure (atoms c)]

/-- TODO -/
def block (b : C) : Algebra c := ⟨{t | ∃ a, c a = b ∧ some a = t}⟩

/-- TODO -/
theorem block_mul_disjoint (b : C) : Disjoint (block c b * block c b) (block c b) := by
  apply disjoint_iff.mpr
  apply le_bot_iff.mp
  rintro t ⟨⟨r, ⟨a, ha, rfl⟩, s, ⟨d, hd, rfl⟩, h⟩, e, he, rfl⟩
  exact ((cycle_some c a d e).mp h ⟨ha.trans hd.symm, hd.trans he.symm⟩).elim

/-- TODO -/
theorem block_cover [Fintype (Set.range c)] :
    1ᶜ ≤ Finset.univ.sup (fun b : Set.range c => block c b) := by
  rintro (_ | a) h
  · exact (h rfl).elim
  · exact Finset.le_sup (f := fun b : Set.range c => block c b)
      (Finset.mem_univ ⟨c a, a, rfl⟩) ⟨a, rfl, rfl⟩

/-- TODO -/
theorem not_representable [Infinite A] [Finite (Set.range c)] : ¬ Representable (Algebra c) := by
  let _ := Fintype.ofFinite (Set.range c)
  intro h
  have : Infinite (Algebra c) :=
    Infinite.of_injective _ (ComplexAlgebra.singleton_injective (atoms c))
  exact (h.finite_of_finite_cover _ (block_cover c) fun b => block_mul_disjoint c b).false

end FiniteColours

/-! TODO -/

/-- TODO -/
private def ConsistentAt {V : Type u} [LT V] (l : V → V → Option A) (z : V) : Prop :=
  ∀ x y, x < z → y < z → Cycle c (l x z) (l y z) (l x y)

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
    ∃ l : (ℕ ×ₗ A) → (ℕ ×ₗ A) → Option A, (∀ x y, l x y = l y x) ∧
      (∀ x y, l x y = none ↔ x = y) ∧ ∀ x y a b, Cycle c (some a) (some b) (l x y) →
        ∃ z : {z // ConsistentAt c l z}, l x z = some a ∧ l z y = some b := by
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
  let l (x y : V) := if x = y then none else some (if x < y then row y x else row x y)
  have sym (x y : V) : l x y = l y x := by
    unfold l
    split_ifs <;> grind
  have lt {x y : V} (h : x < y) : l x y = some (row y x) := by simp [l, h.ne, h]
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
    · subst y; simpa [l] using h
    · simp

/-- TODO -/
theorem representable_of_injective_comp [Infinite A] [LawfulAtomStructure (atoms c)]
    {g : A → A} (hg : Function.Injective (c ∘ g)) : Representable (Algebra c) := by
  classical
  let _ : LinearOrder A := linearOrderOfSTO WellOrderingRel
  obtain ⟨l, sym, diag, extend⟩ := exists_labelling c hg
  let X := {z // ConsistentAt c l z}
  let a := Classical.arbitrary A
  let x := toLex (0, a)
  obtain ⟨z, _⟩ := extend x x a a (by simp [(diag x x).mpr rfl])
  have : Nonempty X := ⟨z⟩
  have apex (i j k : X) (hi : i < k) (hj : j < k) :
      Cycle c (l i k) (l j k) (l i j) := k.prop i j hi hj
  have refl (i j : X) : Cycle c (l i i) (l i j) (l i j) := by
    simp [(diag i i).mpr rfl]
  let f : (AtomStructure.pair X).BoundedHom (atoms c) :=
    { toFun := fun p => l p.1 p.2
      map_conv' := fun p => sym _ _
      map_mem_id' := ((diag _ _).trans Subtype.ext_iff.symm).mpr
      mem_id_of_map' := ((diag _ _).trans Subtype.ext_iff.symm).mp
      map_cycles' := by
        rintro ⟨x, z⟩ ⟨_, y⟩ ⟨_, _⟩ ⟨rfl, rfl, rfl⟩
        change Cycle c (l x z) (l z y) (l x y)
        grind [Cycle.flip, Cycle.swap]
      exists_cycle' := by
        rintro r s ⟨x, y⟩ h
        match r, s with
        | none, s =>
          exact ⟨(x, x), (x, y), (diag x x).mpr rfl, ((cycle_none_left c s _).mp h).symm,
            rfl, rfl, rfl⟩
        | some a, none =>
          exact ⟨(x, y), (y, y), ((cycle_none_right c _ _).mp h).symm, (diag y y).mpr rfl,
            rfl, rfl, rfl⟩
        | some a, some b =>
          obtain ⟨z, hr, hs⟩ := extend x y a b h
          exact ⟨(x, z), (z, y), hr, hs, rfl, rfl, rfl⟩ }
  exact IsSimple.representable_of_hom ((ComplexAlgebra.pairEquiv X).toHom.comp
    (ComplexAlgebra.comap f))

end Cslib.RelationAlgebra.Coloured
