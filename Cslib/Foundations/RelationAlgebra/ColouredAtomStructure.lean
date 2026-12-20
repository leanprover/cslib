/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Cslib.Foundations.RelationAlgebra.AtomStructure
public import Cslib.Foundations.RelationAlgebra.Representation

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
def Cycle : Option A → Option A → Option A → Prop
  | none, b, d => b = d
  | some a, none, d => some a = d
  | some a, some b, none => a = b
  | some a, some b, some d => ¬ (c a = c b ∧ c b = c d)

/-- TODO -/
def atoms : AtomStructure (Option A) where
  conv := id
  id := {none}
  cycles := {(a, b, d) | Cycle c a b d}

@[simp]
theorem mem_cycles {a b d : Option A} : (a, b, d) ∈ (atoms c).cycles ↔ Cycle c a b d := .rfl

@[simp]
theorem cycle_none_right (a b : Option A) : Cycle c a none b ↔ a = b := by
  cases a <;> rfl

@[simp]
theorem cycle_none_last (a b : Option A) : Cycle c a b none ↔ a = b := by
  cases a <;> cases b <;> simp [Cycle, eq_comm]

theorem Cycle.flip {c : A → C} {a b d} (h : Cycle c a b d) : Cycle c a d b := by
  cases a <;> cases b <;> cases d <;> simp [Cycle] at * <;> grind

theorem Cycle.swap {c : A → C} {a b d} (h : Cycle c a b d) : Cycle c b a d := by
  cases a <;> cases b <;> cases d <;> simp [Cycle] at * <;> grind

/-- TODO -/
theorem lawful_atoms (hc : ∀ a b, ∃ d, c d ≠ c a ∧ c d ≠ c b) :
    LawfulAtomStructure (atoms c) where
  assoc {r q p s t} h k := by
    simp only [mem_cycles] at *
    match r, s, t, p with
    | none, s, t, p => exact ⟨s, (show q = p from h) ▸ k, rfl⟩
    | some a, none, t, p => exact ⟨some a, (show t = q from k) ▸ h, rfl⟩
    | some a, some b, none, p =>
      exact ⟨p, by simp, (show some b = q from k) ▸ h⟩
    | some a, some b, some d, none =>
      have : some a = q := (cycle_none_last c _ _).mp h
      exact ⟨some d, by simp, by subst q; simp only [Cycle] at *; grind⟩
    | some a, some b, some d, some e =>
      obtain ⟨f, hf, hg⟩ := hc a d
      exact ⟨some f, by simp [Cycle, hg], by simp only [Cycle]; grind⟩
  id_cycle_right {s r p} hs h := by
    obtain rfl : s = none := hs
    exact ((cycle_none_right c r p).mp h).symm
  exists_id_cycle_right r := ⟨none, rfl, (cycle_none_right c r r).mpr rfl⟩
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
  exact (h ⟨ha.trans hd.symm, hd.trans he.symm⟩).elim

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

end Cslib.RelationAlgebra.Coloured
