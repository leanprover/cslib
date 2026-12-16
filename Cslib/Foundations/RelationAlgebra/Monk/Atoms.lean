/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Cslib.Foundations.RelationAlgebra.AtomStructure
public import Cslib.Foundations.RelationAlgebra.Representation
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Coloured atom structures

The identity is `none`. Each diversity atom has a colour, and the forbidden diversity cycles
are exactly the monochromatic triangles. With at least three colours this defines a relation
algebra. If there are infinitely many atoms but only finitely many colours, the algebra cannot
be represented.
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
  cycle_left {r s t} := by
    change Cycle c r s t → Cycle c r t s
    cases r <;> cases s <;> cases t <;> simp [Cycle] <;> grind

/-- The complex algebra on the coloured atoms. -/
abbrev Algebra := ComplexAlgebra (atoms c)

open Filter in
/-- A finite colouring of the ordered pairs of an infinite set has a monochromatic triangle.
The two applications of the ultrafilter pigeonhole principle first fix the colour of each
row, then find a large set of rows with the same colour. -/
theorem exists_triangle {X : Type*} [Infinite X] [Finite C] (f : X → X → C) :
    ∃ x y z, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ f x y = f y z ∧ f y z = f x z := by
  let u := hyperfilter X
  have row (x : X) : ∃ b, ∀ᶠ y in u, f x y = b :=
    Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall fun y => ⟨_, rfl⟩)
  choose b hb using row
  obtain ⟨a, ha⟩ : ∃ a, ∀ᶠ x in u, b x = a :=
    Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall fun x => ⟨_, rfl⟩)
  have ne (x : X) : ∀ᶠ y in u, x ≠ y :=
    ((eventually_cofinite_ne x).filter_mono hyperfilter_le_cofinite).mono fun _ h => h.symm
  obtain ⟨x, hx⟩ := ha.exists
  obtain ⟨y, hy, hxy, xy⟩ := (ha.and ((hb x).and (ne x))).exists
  obtain ⟨z, hxz, hyz, xz, yz⟩ := ((hb x).and ((hb y).and ((ne x).and (ne y)))).exists
  exact ⟨x, y, z, xy, yz, xz, by grind, by grind⟩

variable [LawfulAtomStructure (atoms c)] {X : Type*}

/-- All atoms with colours in `s`, excluding the identity. -/
def block (s : Set C) : Algebra c := ⟨some '' (c ⁻¹' s)⟩

private theorem cover (f : RelationAlgebraHom (Algebra c) (SetRel X X))
    (x y : X) (s : Set C) (hs : s.Finite) (h : (x, y) ∈ f (block c s)) :
    ∃ b, (x, y) ∈ f (block c {b}) := by
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    rw [show block c ∅ = ⊥ from by simp [block]; rfl,
      map_bot] at h
    exact False.elim h
  | @insert b s _ _ ih =>
    have eq : block c (insert b s) = block c {b} ⊔ block c s := by
      ext a
      cases a <;> simp [block]
    rw [eq, map_sup] at h
    exact Or.elim h (fun hb => ⟨b, hb⟩) ih

private theorem infinite_base [Infinite A] (f : RelationAlgebraHom (Algebra c) (SetRel X X))
    (x : X) : Infinite X := by
  have step (a : A) : ∃ y, (x, y) ∈ f {some a} := by
    have le : (1 : Algebra c) ≤ {some a} * {some a} := by
      intro t ht
      obtain rfl : t = none := ht
      exact ⟨_, rfl, _, rfl, show Cycle c (some a) (some a) none from rfl⟩
    have h := f.mono le
    rw [map_one, map_mul] at h
    obtain ⟨y, hy, _⟩ := SetRel.mem_mul.mp (h (SetRel.mem_one.mpr (rfl : x = x)))
    exact ⟨y, hy⟩
  choose g hg using step
  refine Infinite.of_injective g fun a b e => ?_
  by_contra ne
  have eq : ({some a} : Algebra c) ⊓ {some b} = ⊥ := by
    apply le_bot_iff.mp
    rintro t ⟨ha, hb⟩
    exact (ne (Option.some.inj ((show t = some a from ha).symm.trans hb))).elim
  have h : (x, g b) ∈ f ({some a} ⊓ {some b}) := by
    rw [map_inf]
    exact ⟨e ▸ hg a, hg b⟩
  rw [eq, map_bot] at h
  exact h

private theorem no_triangle [Infinite A] [Finite C]
    (f : RelationAlgebraHom (Algebra c) (SetRel X X)) (x : X) : False := by
  have := infinite_base c f x
  have edge (y z : X) : ∃ b, y ≠ z → (y, z) ∈ f (block c {b}) := by
    by_cases e : y = z
    · exact ⟨c (Classical.arbitrary A), fun h => (h e).elim⟩
    have eq : (1 : Algebra c) ⊔ block c Set.univ = ⊤ := by
      ext a
      apply iff_of_true _ (by trivial)
      cases a with
      | none => exact Or.inl rfl
      | some a => exact Or.inr ⟨a, trivial, rfl⟩
    have h : (y, z) ∈ f (1 ⊔ block c Set.univ) := by rw [eq, map_top]; trivial
    rw [map_sup, map_one] at h
    obtain ⟨b, hb⟩ := cover c f y z _ Set.finite_univ (Or.resolve_left h e)
    exact ⟨b, fun _ => hb⟩
  choose g hg using edge
  obtain ⟨u, v, w, uv, vw, uw, h₁, h₂⟩ := exists_triangle g
  let B := block c {g u w}
  have h : (u, w) ∈ f (B * B ⊓ B) := by
    rw [map_inf, map_mul]
    refine ⟨SetRel.mem_mul.mpr ⟨v, ?_, ?_⟩, hg u w uw⟩
    · simpa only [h₁, h₂] using hg u v uv
    · simpa only [h₂] using hg v w vw
  have eq : B * B ⊓ B = ⊥ := by
    apply le_bot_iff.mp
    rintro t ⟨⟨r, ⟨a, ha, rfl⟩, s, ⟨b, hb, rfl⟩, h⟩, d, hd, rfl⟩
    change c a = g u w at ha
    change c b = g u w at hb
    change c d = g u w at hd
    exact (h ⟨ha.trans hb.symm, hb.trans hd.symm⟩).elim
  rw [eq, map_bot] at h
  exact h

/-- Finitely many colours cannot accommodate infinitely many diversity atoms. -/
theorem not_representable [Infinite A] [Finite C] : ¬ Representable (Algebra c) := by
  rintro ⟨ι, β, ⟨r⟩⟩
  have eq : (1 : Algebra c) = ⊥ := by
    apply r.injective
    funext i
    ext ⟨x, y⟩
    let f := RelationAlgebraHom.eval (fun j => SetRel (β j) (β j)) i
    exact (no_triangle c (f.comp r.hom) x).elim
  have h : none ∈ (1 : Algebra c) := rfl
  rw [eq] at h
  exact h

end Cslib.RelationAlgebra.Monk
