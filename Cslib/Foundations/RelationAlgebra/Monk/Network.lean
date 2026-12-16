/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Cslib.Foundations.RelationAlgebra.Monk.Atoms
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Representing coloured atom structures

We build a complete labelled graph realizing every allowed factorization of each edge.
A potential vertex specifies two neighbours and the two labels it requests. Its other
edges to earlier vertices receive pairwise distinct colours avoiding both requests.
We keep only vertices whose requests are consistent with the edge between the neighbours.
Every triangle is then consistent by considering its greatest vertex.
-/

@[expose] public section

universe u

namespace Cslib.RelationAlgebra.Monk

variable {A : Type u} {C : Type*} (c : A → C)

/-- A complete labelled graph whose triangles are exactly the prescribed cycles locally
at each edge. -/
structure Network (V : Type*) where
  /-- Diversity labels on edges and identity on loops. -/
  edge : V → V → Option A
  symm (x y) : edge x y = edge y x
  loop (x y) : edge x y = none ↔ x = y
  triangle (x y z) : Cycle c (edge x y) (edge y z) (edge x z)
  witness {x y a b} : Cycle c a b (edge x y) → ∃ z, edge x z = a ∧ edge z y = b

namespace Network

variable {c} {V : Type u} [LawfulAtomStructure (atoms c)] (N : Network c V)

/-- Interpret an element as the set of edges carrying one of its labels. -/
def hom : RelationAlgebraHom (Algebra c) (SetRel V V) where
  toFun s := {(x, y) | N.edge x y ∈ s}
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl
  map_one' := by ext ⟨x, y⟩; exact N.loop x y
  map_star' s := by
    ext ⟨x, y⟩
    change N.edge x y ∈ star s ↔ N.edge y x ∈ s
    rw [ComplexAlgebra.mem_star, N.symm]
    rfl
  map_mul' s t := by
    ext ⟨x, y⟩
    change N.edge x y ∈ s * t ↔ ∃ z, N.edge x z ∈ s ∧ N.edge z y ∈ t
    constructor
    · rintro ⟨a, ha, b, hb, h⟩
      obtain ⟨z, hz, hz'⟩ := N.witness (x := x) (y := y) (a := a) (b := b) h
      exact ⟨z, hz.symm ▸ ha, hz'.symm ▸ hb⟩
    · rintro ⟨z, hs, ht⟩
      exact ⟨_, hs, _, ht, N.triangle x z y⟩

theorem hom_injective [Nonempty V] : Function.Injective N.hom := by
  intro s t e
  ext a
  let x := Classical.arbitrary V
  have h : Cycle c a a (N.edge x x) := by rw [(N.loop x x).mpr rfl]; simp
  obtain ⟨y, hy, _⟩ := N.witness h
  rw [← hy]
  exact show (x, y) ∈ N.hom s ↔ (x, y) ∈ N.hom t by rw [e]

theorem representable [Nonempty V] (N : Network c V) : Representable (Algebra c) :=
  ⟨PUnit, fun _ => V, ⟨.pi fun _ => N.hom, Function.const_injective.comp N.hom_injective⟩⟩

end Network

private theorem cycle_swap {a b d} (h : Cycle c a b d) : Cycle c b a d := by
  cases a <;> cases b <;> cases d <;> simp [Cycle] at * <;> grind

private theorem cycle_flip {a b d} (h : Cycle c a b d) : Cycle c a d b := by
  cases a <;> cases b <;> cases d <;> simp [Cycle] at * <;> grind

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
  have apex {a b d : V} (hd : Good c row d) (ha : a < d) (hb : b < d) :
      Cycle c (label row a d) (label row b d) (label row a b) := by
    rw [label_lt row ha, label_lt row hb]
    exact hd a b
  rcases lt_trichotomy x y with h | rfl | h
  · rcases lt_trichotomy y z with k | rfl | k
    · rw [label_symm row x y]
      exact cycle_swap c (cycle_flip c (apex hz k (h.trans k)))
    · simp [label]
    · rw [label_symm row y z]; exact apex hy h k
  · simp [label, Cycle]
  · rcases lt_trichotomy x z with k | rfl | k
    · rw [label_symm row x y]
      exact cycle_swap c (cycle_flip c (apex hz (h.trans k) k))
    · rw [label_symm row y x]; simp [label]
    · rw [label_symm row x y, label_symm row x z]
      exact cycle_flip c (apex hx h k)

/-- Each request has a later vertex whose row realizes it whenever it is consistent. -/
private def Extends : Prop :=
  ∀ (x y : V) (a b : A), Cycle c (some a) (some b) (label row x y) →
    ∃ z, Good c row z ∧ x < z ∧ y < z ∧ row z x = a ∧ row z y = b

private def network (h : Extends c row) : Network c {z // Good c row z} where
  edge x y := label row x y
  symm x y := label_symm row x y
  loop x y := by simp [label, Subtype.ext_iff]
  triangle x y z := consistent c row x.prop y.prop z.prop
  witness {x y a b} hab := by
    change Cycle c a b (label row x y) at hab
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
  have aux (u v : V) (hne : u ≠ v) (hu : u ≠ x) (hu' : u ≠ y) :
      c (row z u) ≠ c (row z v) := by
    rw [hr, hr, ite_eq_right hu, ite_eq_right hu']
    split_ifs
    · exact ha u
    · exact hb u
    · exact fun e => hne (hf e)
  by_cases e : i = x ∧ j = y
  · obtain ⟨rfl, rfl⟩ := e
    simpa [hr, Ne.symm hij] using h
  by_cases e' : i = y ∧ j = x
  · obtain ⟨rfl, rfl⟩ := e'
    rw [label_symm row, hr, hr, ite_eq_right hij, ite_eq_left rfl, ite_eq_left rfl]
    exact cycle_swap c h
  have ne : c (row z i) ≠ c (row z j) := by
    by_cases hi : i ≠ x ∧ i ≠ y
    · exact aux i j hij hi.1 hi.2
    · exact (aux j i (Ne.symm hij) (by grind) (by grind)).symm
  simp [label, hij, Cycle, ne]

end Rows

open Cardinal

/-- Split the available colours into disjoint families indexed by `A`. At most two families
contain a requested colour, so a single remaining family suffices for all the other edges. -/
private theorem exists_filler [Infinite A] {V : Type u} (e : V × A ≃ A)
    (g : A → A) (hg : Function.Injective (c ∘ g)) (a b : A) :
    ∃ f : V → A, Function.Injective (c ∘ f) ∧ (∀ i, c (f i) ≠ c a) ∧ (∀ i, c (f i) ≠ c b) := by
  classical
  let h := (c ∘ g) ∘ e
  have hi : Function.Injective h := hg.comp e.injective
  have : Nonempty (V × A) := ⟨e.symm a⟩
  let bad (d : A) := (Function.invFun h (c d)).2
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ({bad a, bad b} : Finset A)
  have avoid (d : A) (hd : t ≠ bad d) (i : V) : h (i, t) ≠ c d := by
    intro he
    apply hd
    unfold bad
    rw [← he, Function.leftInverse_invFun hi (i, t)]
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
  exact ⟨fun i => g (e (i, t)), fun _ _ he => congrArg Prod.fst (hi he),
    avoid a ht.1, avoid b ht.2⟩

/-- The second coordinate encodes a request. The first lets us place its witness strictly
after both specified vertices, so its row determines both new edges. -/
private theorem exists_rows [Infinite A] [LinearOrder A]
    (g : A → A) (hg : Function.Injective (c ∘ g)) :
    ∃ row : (ℕ ×ₗ A) → (ℕ ×ₗ A) → A, Extends c row := by
  let V := ℕ ×ₗ A
  have hv : #V = #A := by
    change #(ℕ × A) = #A
    simp [mk_prod]
  have mul := Cardinal.mul_eq_self (aleph0_le_mk A)
  obtain ⟨e⟩ : Nonempty (V × A ≃ A) := Cardinal.eq.mp (by simp [mk_prod, hv, mul])
  obtain ⟨code⟩ : Nonempty (V × V × A × A ≃ A) := Cardinal.eq.mp (by simp [mk_prod, hv, mul])
  choose f hf ha hb using exists_filler c e g hg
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

/-- If we can assign a distinct colour to each diversity atom, there is a nonempty
network realizing all allowed factorizations. -/
theorem exists_network [Infinite A] (g : A → A) (hg : Function.Injective (c ∘ g)) :
    ∃ V : Type u, Nonempty V ∧ Nonempty (Network c V) := by
  classical
  let _ : LinearOrder A := linearOrderOfSTO WellOrderingRel
  obtain ⟨row, hr⟩ := exists_rows c g hg
  let a := Classical.arbitrary A
  let x := toLex (0, a)
  obtain ⟨z, hz, _⟩ := hr x x a a (by simp [label, Cycle])
  exact ⟨{z // Good c row z}, ⟨⟨z, hz⟩⟩, ⟨network c row hr⟩⟩

/-- An infinite algebra has a representation if there are as many distinct colours
as diversity atoms. -/
theorem representable [Infinite A] [LawfulAtomStructure (atoms c)]
    (g : A → A) (hg : Function.Injective (c ∘ g)) : Representable (Algebra c) := by
  obtain ⟨V, _, ⟨N⟩⟩ := exists_network c g hg
  exact N.representable

end Cslib.RelationAlgebra.Monk
