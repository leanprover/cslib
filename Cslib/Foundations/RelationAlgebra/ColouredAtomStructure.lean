/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Cslib.Foundations.RelationAlgebra.AtomicNetwork
public import Cslib.Foundations.RelationAlgebra.Representation
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Coloured atom structures

A colouring `c : A → C` of the diversity atoms determines a symmetric atom structure
`Coloured.atoms c`. The identity is `none` and the forbidden diversity cycles are exactly
the monochromatic triangles. Three distinct realized colours suffice for the complex
algebra `Coloured.Algebra c` to be a relation algebra.

When `A` is infinite, the number of realized colours controls representability.

* `Coloured.not_representable` rules out a representation when the range of `c` is finite,
  by Ramsey's theorem.
* `Coloured.representable` constructs a representation via a saturated atomic network when
  there are as many realized colours as diversity atoms.

This is a variant of the splitting construction in
[Andréka, Maddux and Németi][AndrekaMadduxNemeti1991], Example 6.
-/

@[expose] public section

universe u

namespace Cslib.RelationAlgebra.Coloured

variable {A : Type u} {C : Type*} (c : A → C)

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

/-- With infinitely many realized colours there is always a third colour. -/
theorem lawful_of_infinite_range (h : (Set.range c).Infinite) : LawfulAtomStructure (atoms c) := by
  classical
  apply lawful_atoms
  intro a b
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := h.exists_notMem_finset {c a, c b}
  exact ⟨x, by simpa using hx⟩

/-- The complex algebra on the coloured atoms. -/
abbrev Algebra := ComplexAlgebra (atoms c)

instance : TrivialStar (Algebra c) where
  star_trivial x := SetLike.coe_injective (Set.image_id x.carrier)

instance isIntegral [LawfulAtomStructure (atoms c)] : IsIntegral (Algebra c) :=
  (ComplexAlgebra.isIntegral_iff _).mpr ⟨none, rfl⟩

/-! ## Nonrepresentability with finitely many colours -/

section FiniteColours

variable [LawfulAtomStructure (atoms c)]

/-- The diversity atoms of one colour. -/
def block (b : C) : Algebra c := ⟨{t | ∃ a, c a = b ∧ some a = t}⟩

/-- No triangle can have all three edges in the same block. -/
theorem block_mul_disjoint (b : C) : Disjoint (block c b * block c b) (block c b) := by
  apply disjoint_iff.mpr
  apply le_bot_iff.mp
  rintro t ⟨⟨r, ⟨a, ha, rfl⟩, s, ⟨d, hd, rfl⟩, h⟩, e, he, rfl⟩
  exact (h ⟨ha.trans hd.symm, hd.trans he.symm⟩).elim

/-- The colour blocks cover all diversity atoms. -/
theorem block_cover [Fintype (Set.range c)] :
    1 ⊔ Finset.univ.sup (fun b : Set.range c => block c b) = ⊤ := by
  apply top_unique
  rintro (_ | a) _
  · exact Or.inl rfl
  · exact Or.inr (Finset.le_sup (f := fun b : Set.range c => block c b)
      (Finset.mem_univ ⟨c a, a, rfl⟩) ⟨a, rfl, rfl⟩)

/-- Finitely many realized colours cannot accommodate infinitely many diversity atoms. -/
theorem not_representable [Infinite A] [Finite (Set.range c)] : ¬ Representable (Algebra c) := by
  let _ := Fintype.ofFinite (Set.range c)
  intro h
  have : Infinite (Algebra c) :=
    Infinite.of_injective _ (ComplexAlgebra.singleton_injective (atoms c))
  exact (h.finite_of_finite_cover _ (block_cover c) fun b => block_mul_disjoint c b).false

end FiniteColours

/-!
## Representation by a saturated atomic network

We build a saturated atomic network realizing every allowed factorization of each edge.
A potential vertex specifies two neighbours and the two labels it requests. Its other
edges to earlier vertices receive pairwise distinct colours avoiding both requests.
We keep only vertices whose requests are consistent with the edge between the neighbours.
Every triangle is then consistent by considering its greatest vertex.
-/

section Rows

variable {V : Type u} [LinearOrder V] (row : V → V → A)

private def label (x y : V) : Option A :=
  if x = y then none else some (row (max x y) (min x y))

private theorem label_symm (x y : V) : label row x y = label row y x := by
  simp only [label, eq_comm, max_comm, min_comm]

private theorem label_lt {x y : V} (h : x < y) : label row x y = some (row y x) := by
  simp [label, h.ne, max_eq_right h.le, min_eq_left h.le]

private def Good (z : V) : Prop :=
  ∀ x y, Cycle c (some (row z x)) (some (row z y)) (label row x y)

private theorem consistent {x y z : V} (hx : Good c row x) (hy : Good c row y)
    (hz : Good c row z) :
    Cycle c (label row x y) (label row y z) (label row x z) := by
  have apex {a b d : V} (hd : Good c row d) (ha : a ≤ d) (hb : b ≤ d) :
      Cycle c (label row a d) (label row b d) (label row a b) := by
    rcases ha.eq_or_lt with rfl | ha
    · rw [label_symm row b a]; simp [label, Cycle]
    rcases hb.eq_or_lt with rfl | hb
    · simp [label]
    rw [label_lt row ha, label_lt row hb]
    exact hd a b
  have : (x ≤ y ∧ z ≤ y) ∨ (y ≤ z ∧ x ≤ z) ∨ (y ≤ x ∧ z ≤ x) := by grind
  rcases this with ⟨h, k⟩ | ⟨h, k⟩ | ⟨h, k⟩
  · rw [label_symm row y z]
    exact apex hy h k
  · rw [label_symm row x y]
    exact (apex hz h k).flip.swap
  · rw [label_symm row x y, label_symm row x z]
    exact (apex hx h k).flip

/-- Each request has a later vertex whose row realizes it whenever it is consistent. -/
private def Extends : Prop :=
  ∀ (x y : V) (a b : A), Cycle c (some a) (some b) (label row x y) →
    ∃ z, Good c row z ∧ x < z ∧ y < z ∧ row z x = a ∧ row z y = b

private def network : AtomicNetwork (atoms c) {z // Good c row z} where
  label x y := label row x y
  label_mem_id := by simp [atoms, label, Subtype.ext_iff]
  conv_label x y := label_symm row x y
  label_mem_cycles x y z := consistent c row x.prop y.prop z.prop

private theorem saturated (h : Extends c row) : (network c row).Saturated := by
  intro x y a b hab
  change Cycle c a b (label row x y) at hab
  change ∃ z : {z // Good c row z}, label row x z = a ∧ label row z y = b
  match a, b with
  | none, b =>
    exact ⟨x, by simp [label], (show b = _ from hab).symm⟩
  | some a, none =>
    exact ⟨y, (show some a = _ from hab).symm, by simp [label]⟩
  | some a, some b =>
    obtain ⟨z, hz, hx, hy, ha, hb⟩ := h x y a b hab
    refine ⟨⟨z, hz⟩, (label_lt row hx).trans (congrArg some ha), ?_⟩
    exact (label_symm row z y).trans ((label_lt row hy).trans (congrArg some hb))

private theorem good_of_request (x y z : V) (a b : A) (f : V → A)
    (hf : Function.Injective (c ∘ f)) (ha : ∀ i, c (f i) ≠ c a) (hb : ∀ i, c (f i) ≠ c b)
    (hr : ∀ i, row z i = if i = x then a else if i = y then b else f i)
    (h : Cycle c (some a) (some b) (label row x y)) : Good c row z := by
  intro i j
  by_cases hij : i = j
  · subst j; simp [label, Cycle]
  by_cases hxy : i = x ∧ j = y
  · obtain ⟨rfl, rfl⟩ := hxy
    simpa [hr, Ne.symm hij] using h
  by_cases hyx : i = y ∧ j = x
  · obtain ⟨rfl, rfl⟩ := hyx
    rw [label_symm row]
    simpa [hr, hij] using h.swap
  have ne : c (row z i) ≠ c (row z j) := by
    have hne : c (f i) ≠ c (f j) := fun e => hij (hf e)
    rw [hr, hr]
    split_ifs <;> grind
  simp [label, hij, Cycle, ne]

end Rows

open Cardinal

/-- Removing the two requested colours still leaves enough colours for every other edge. -/
private theorem exists_filler [Infinite A] {V : Type u} (hv : #V = #A)
    (colours : A ↪ Set.range c) (a b : A) :
    ∃ f : V → A, Function.Injective (c ∘ f) ∧ (∀ i, c (f i) ≠ c a) ∧ (∀ i, c (f i) ≠ c b) := by
  let g := Set.rangeSplitting c ∘ colours
  have hg : Function.Injective (c ∘ g) := by
    rw [← Function.comp_assoc, Set.comp_rangeSplitting]
    exact Subtype.val_injective.comp colours.injective
  let bad := (c ∘ g) ⁻¹' {c a, c b}
  have hb : bad.Finite := ((Set.finite_singleton _).insert _).preimage hg.injOn
  obtain ⟨e⟩ : Nonempty (V ≃ ↥(badᶜ)) := Cardinal.eq.mp <| hv.trans
    (mk_compl_of_infinite bad (hb.mk_lt_aleph0.trans_le (aleph0_le_mk A))).symm
  refine ⟨fun i => g (e i), hg.comp (Subtype.val_injective.comp e.injective), ?_, ?_⟩
  · exact fun i h => (e i).prop (Or.inl h)
  · exact fun i h => (e i).prop (Or.inr h)

/-- The second coordinate encodes a request. The first lets us place its witness strictly
after both specified vertices, so its row determines both new edges. -/
private theorem exists_rows [Infinite A] [LinearOrder A] (colours : A ↪ Set.range c) :
    ∃ row : (ℕ ×ₗ A) → (ℕ ×ₗ A) → A, Extends c row := by
  let V := ℕ ×ₗ A
  have hv : #V = #A := by
    change #(ℕ × A) = #A
    simp [mk_prod]
  have mul := Cardinal.mul_eq_self (aleph0_le_mk A)
  obtain ⟨code⟩ : Nonempty (V × V × A × A ≃ A) := Cardinal.eq.mp (by simp [mk_prod, hv, mul])
  choose f hf ha hb using exists_filler c hv colours
  let row (z i : V) :=
    let (x, y, a, b) := code.symm (ofLex z).2
    if i = x then a else if i = y then b else f a b i
  refine ⟨row, ?_⟩
  intro x y a b h
  let n := max (ofLex x).1 (ofLex y).1 + 1
  let z := toLex (n, code (x, y, a, b))
  have hr (i : V) : row z i = if i = x then a else if i = y then b else f a b i := by
    simp [row, z]
  refine ⟨z, good_of_request c row x y z a b _ (hf a b) (ha a b) (hb a b) hr h,
    Prod.Lex.lt_iff.mpr (.inl (Nat.lt_succ_of_le (le_max_left ..))),
    Prod.Lex.lt_iff.mpr (.inl (Nat.lt_succ_of_le (le_max_right ..))), by simp [hr], ?_⟩
  by_cases he : y = x
  · subst y
    simp [label, Cycle] at h
    simp [hr, h]
  · simp [hr, he]

/-- If we can assign a distinct realized colour to each diversity atom, there is a saturated
atomic network on a nonempty set of nodes. -/
theorem exists_network [Infinite A] (hc : Nonempty (A ↪ Set.range c)) :
    ∃ (V : Type u) (N : AtomicNetwork (atoms c) V), Nonempty V ∧ N.Saturated := by
  classical
  let _ : LinearOrder A := linearOrderOfSTO WellOrderingRel
  obtain ⟨colours⟩ := hc
  obtain ⟨row, hr⟩ := exists_rows c colours
  let a := Classical.arbitrary A
  let x := toLex (0, a)
  obtain ⟨z, hz, _⟩ := hr x x a a (by simp [label, Cycle])
  exact ⟨_, network c row, ⟨⟨z, hz⟩⟩, saturated c row hr⟩

/-- An infinite algebra has a representation if there are as many realized colours
as diversity atoms. -/
theorem representable [Infinite A] [LawfulAtomStructure (atoms c)]
    (hc : Nonempty (A ↪ Set.range c)) : Representable (Algebra c) := by
  obtain ⟨V, N, hV, hN⟩ := exists_network c hc
  exact IsSimple.representable_iff.mpr ⟨V, hV, ⟨hN.hom⟩⟩

end Cslib.RelationAlgebra.Coloured
