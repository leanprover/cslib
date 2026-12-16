/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Cslib.Foundations.RelationAlgebra.AtomStructure
public import Cslib.Foundations.RelationAlgebra.Representation

/-!
# Coloured atom structures

The identity is `none`. Each diversity atom has a colour, and the forbidden diversity cycles
are exactly the monochromatic triangles. With at least three colours this defines a relation
algebra. If there are infinitely many atoms but only finitely many colours, the algebra cannot
be represented.

This is a variant of [Andréka, Maddux and Németi][AndrekaMadduxNemeti1991], Example 6.
We split every colour into infinitely many atoms in the factors, so the infinite Ramsey
argument suffices without a numerical bound.
-/

@[expose] public section

namespace Cslib.RelationAlgebra.Monk

variable {A C : Type*} (c : A → C)

/-- Allowed triangles for the colouring `c`. -/
def Cycle : Option A → Option A → Option A → Prop
  | none, b, d => b = d
  | some a, none, d => some a = d
  | some a, some b, none => a = b
  | some a, some b, some d => ¬ (c a = c b ∧ c b = c d)

/-- The symmetric atom structure forbidding monochromatic diversity triangles. -/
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

/-- Three colours suffice to fill the missing diagonal in the associativity axiom. -/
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

/-- The complex algebra on the coloured atoms. -/
abbrev Algebra := ComplexAlgebra (atoms c)

/-- A finite colouring of the ordered pairs of an infinite set has a monochromatic triangle. -/
theorem exists_triangle {X : Type*} [Infinite X] [Finite C] (f : X → X → C) :
    ∃ x y z, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ f x y = f y z ∧ f y z = f x z := by
  obtain ⟨_, x, y, z, xy, yz, xz, h, k, l⟩ :=
    exists_triangle_of_finite_cover (fun b x y => f x y = b) fun _ _ _ => ⟨_, rfl⟩
  exact ⟨x, y, z, xy, yz, xz, h.trans k.symm, k.trans l.symm⟩

variable [LawfulAtomStructure (atoms c)]

theorem isIntegral : IsIntegral (Algebra c) :=
  (ComplexAlgebra.isIntegral_iff _).mpr ⟨none, rfl⟩

/-- The diversity atoms of one colour. -/
def block (b : C) : Algebra c := ⟨{t | ∃ a, c a = b ∧ some a = t}⟩

/-- No triangle can have all three edges in the same block. -/
theorem block_mul_disjoint (b : C) : Disjoint (block c b * block c b) (block c b) := by
  apply disjoint_iff.mpr
  apply le_bot_iff.mp
  rintro t ⟨⟨r, ⟨a, ha, rfl⟩, s, ⟨d, hd, rfl⟩, h⟩, e, he, rfl⟩
  exact (h ⟨ha.trans hd.symm, hd.trans he.symm⟩).elim

/-- The colour blocks cover all diversity atoms. -/
theorem block_cover [Fintype C] : 1 ⊔ Finset.univ.sup (block c) = ⊤ := by
  apply top_unique
  rintro (_ | a) _
  · exact Or.inl rfl
  · exact Or.inr (Finset.le_sup (f := block c) (Finset.mem_univ (c a)) ⟨a, rfl, rfl⟩)

/-- Finitely many colours cannot accommodate infinitely many diversity atoms. -/
theorem not_representable [Infinite A] [Finite C] : ¬ Representable (Algebra c) := by
  let _ := Fintype.ofFinite C
  intro h
  have : Infinite (Algebra c) :=
    Infinite.of_injective _ (ComplexAlgebra.singleton_injective (atoms c))
  exact (h.finite_of_finite_cover (isIntegral c) (block c) (block_cover c)
    (block_mul_disjoint c)).false

end Cslib.RelationAlgebra.Monk
