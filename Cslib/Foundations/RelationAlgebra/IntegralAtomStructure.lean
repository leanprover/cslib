/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Cslib.Foundations.RelationAlgebra.AtomStructure

/-!
# Integral atom structures

This module abstractly defines the atoms of an integral relation algebra, along with a
characterization of its identity and non-identity cycles that form an atom structure when
shown to be associative.

## References

* [Steven Givant, *Introduction to Relation Algebras*][Givant2017a], Section 4.2
* [Steven Givant, *Advanced Topics in Relation Algebras*][Givant2017b], Section 19.3
* [Peter Jipsen, *Small relation algebras*](https://www1.chapman.edu/~jipsen/gap/ramaddux.html)

-/

@[expose] public section

namespace Cslib.RelationAlgebra

/--
The atoms of an integral atom structure: the identity atom, a type `α` of symmetric diversity atoms,
and a type `β` of pairs of nonsymmetric atoms.
-/
inductive IntegralAtom (α β : Type*) where
  /-- The identity atom. -/
  | one
  /-- A symmetric diversity atom. -/
  | symm (a : α)
  /-- A nonsymmetric atom. `nsymm b true` is the converse of `nsymm b false`. -/
  | nsymm (b : β) (conv : Bool)
  deriving DecidableEq

namespace IntegralAtom

variable {α β : Type*}

instance : Inhabited (IntegralAtom α β) := ⟨one⟩

/-- `IntegralAtom α β` as a sum. -/
def equivOptionSum : IntegralAtom α β ≃ Option (α ⊕ β × Bool) where
  toFun
    | one => none
    | symm a => some (.inl a)
    | nsymm b d => some (.inr (b, d))
  invFun
    | none => one
    | some (.inl a) => symm a
    | some (.inr (b, d)) => nsymm b d
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | ⟨_, _⟩) <;> rfl

instance [Fintype α] [Fintype β] : Fintype (IntegralAtom α β) := .ofEquiv _ equivOptionSum.symm

/-- The converse of an atom, where just nonsymmetric atoms are flipped. -/
def conv : IntegralAtom α β → IntegralAtom α β
  | one => one
  | symm a => symm a
  | nsymm b d => nsymm b (!d)

/-- An integral cycle is a triple of integral atoms. -/
abbrev Cycle (α β : Type*) := IntegralAtom α β × IntegralAtom α β × IntegralAtom α β

/-- The left cycle transformation: `t ≤ r * u` implies `u ≤ conv r * t` -/
def Cycle.left : Cycle α β → Cycle α β
  | (r, u, t) => (conv r, t, u)

/-- The right cycle transformation: `t ≤ r * u` implies `r ≤ t * conv u` -/
def Cycle.right : Cycle α β → Cycle α β
  | (r, u, t) => (t, conv u, r)

/-- A cycle without identity. -/
abbrev Cycle.IsDiversity : Cycle α β → Prop
  | (r, u, t) => r ≠ one ∧ u ≠ one ∧ t ≠ one

/-- The union of the Peircean orbits of the diversity generators and all identity cycles. -/
inductive CycleClosure (g : Set (Cycle α β)) : Cycle α β → Prop
  | of {c : Cycle α β} : c ∈ g → c.IsDiversity → CycleClosure g c
  | id (x : IntegralAtom α β) : CycleClosure g (x, one, x)
  | left {c : Cycle α β} : CycleClosure g c → CycleClosure g c.left
  | right {c : Cycle α β} : CycleClosure g c → CycleClosure g c.right

grind_pattern CycleClosure.of => c ∈ g
grind_pattern CycleClosure.id => CycleClosure g (x, one, x)

variable {g : Set (Cycle α β)} {c : Cycle α β} {r u t : IntegralAtom α β}

@[simp, grind =]
theorem conv_one : conv (one : IntegralAtom α β) = one := rfl

@[simp, grind =]
theorem conv_symm (a : α) : conv (symm a : IntegralAtom α β) = symm a := rfl

@[simp, grind =]
theorem conv_nsymm (b : β) (d : Bool) : conv (nsymm b d : IntegralAtom α β) = nsymm b !d := rfl

@[simp, grind =]
theorem conv_conv (x : IntegralAtom α β) : conv (conv x) = x := by
  cases x <;> simp

@[simp, grind =]
theorem conv_eq_one_iff {x : IntegralAtom α β} : conv x = one ↔ x = one := by
  cases x <;> simp

@[simp]
theorem conv_eq_self [IsEmpty β] (x : IntegralAtom α β) : conv x = x := by
  cases x with
  | nsymm b => exact isEmptyElim b
  | _ => rfl

theorem exists_iff_of_isEmpty [IsEmpty β] {p : IntegralAtom α β → Prop} :
    (∃ x, p x) ↔ p one ∨ ∃ a, p (symm a) := by
  refine ⟨?_, by grind⟩
  rintro ⟨_ | a | ⟨b, _⟩, h⟩
  exacts [.inl h, .inr ⟨a, h⟩, isEmptyElim b]

@[simp, grind =]
theorem Cycle.left_left (c : Cycle α β) : c.left.left = c := by simp [Cycle.left]

@[simp, grind =]
theorem Cycle.right_right (c : Cycle α β) : c.right.right = c := by simp [Cycle.right]

theorem Cycle.right_left_right (c : Cycle α β) :
    c.right.left.right = c.left.right.left := by simp [Cycle.left, Cycle.right]

@[simp, grind =]
theorem cycleClosure_left : CycleClosure g c.left ↔ CycleClosure g c :=
  ⟨fun h => by simpa using h.left, .left⟩

@[simp, grind =]
theorem cycleClosure_right : CycleClosure g c.right ↔ CycleClosure g c :=
  ⟨fun h => by simpa using h.right, .right⟩

theorem CycleClosure.flip [IsEmpty β] (h : CycleClosure g (r, u, t)) :
    CycleClosure g (r, t, u) := by
  simpa only [Cycle.left, conv_eq_self] using h.left

theorem CycleClosure.swap [IsEmpty β] (h : CycleClosure g (r, u, t)) :
    CycleClosure g (u, r, t) := by
  simpa only [Cycle.left, Cycle.right, conv_eq_self] using h.left.right.left

@[grind =]
theorem Cycle.isDiversity_left : c.left.IsDiversity ↔ c.IsDiversity := by
  grind [Cycle.left]

@[grind =]
theorem Cycle.isDiversity_right : c.right.IsDiversity ↔ c.IsDiversity := by
  grind [Cycle.right]

theorem cycleClosure_iff_of_isDiversity (hc : c.IsDiversity) :
    CycleClosure g c ↔ c ∈ g ∨ c.left ∈ g ∨ c.right ∈ g ∨ c.right.left ∈ g ∨ c.left.right ∈ g ∨
      c.left.right.left ∈ g := by
  refine ⟨fun h => ?_, by grind⟩
  induction h <;> grind [Cycle.right_left_right]

private theorem CycleClosure.id_cycle_aux (h : CycleClosure g (r, u, t)) :
    (r = one → t = u) ∧ (u = one → t = r) ∧ (t = one → u = conv r) := by
  generalize hc : (r, u, t) = c at h
  induction h generalizing r u t <;> grind [Cycle.left, Cycle.right, conv_conv]

@[simp]
theorem cycleClosure_one_left : CycleClosure g (one, u, t) ↔ t = u := by
  grind [→ CycleClosure.id_cycle_aux, =_ cycleClosure_left, =_ cycleClosure_right, Cycle.left,
    Cycle.right]

@[simp]
theorem cycleClosure_one_right : CycleClosure g (r, one, t) ↔ t = r := by
  grind [→ CycleClosure.id_cycle_aux]

@[simp]
theorem cycleClosure_one_conv : CycleClosure g (r, u, one) ↔ u = conv r := by
  grind [→ CycleClosure.id_cycle_aux, =_ cycleClosure_left, =_ cycleClosure_right, Cycle.left,
    Cycle.right]

/-- Construct an `AtomStructure` from diversity cycle generators. Non-diversity cycles in `g` are
ignored. -/
def ofCycles (g : Set (Cycle α β)) : AtomStructure (IntegralAtom α β) where
  conv := conv
  id := {one}
  cycles := {c : Cycle α β | CycleClosure g c}

@[simp]
theorem ofCycles_conv (g : Set (Cycle α β)) (x : IntegralAtom α β) :
    (ofCycles g).conv x = conv x := rfl

@[simp]
theorem mem_ofCycles_id {x : IntegralAtom α β} : x ∈ (ofCycles g).id ↔ x = one := .rfl

instance [DecidableEq α] [DecidableEq β] {x : IntegralAtom α β} : Decidable (x ∈ (ofCycles g).id) :=
  inferInstanceAs (Decidable (x = one))

@[simp]
theorem mem_ofCycles_cycles : c ∈ (ofCycles g).cycles ↔ CycleClosure g c := .rfl

theorem lawfulAtomStructure_ofCycles (g : Set (Cycle α β))
    (hassoc : ∀ {r q p u t}, Cycle.IsDiversity (r, u, t) →
      CycleClosure g (r, q, p) → CycleClosure g (u, t, q) →
      ∃ q', CycleClosure g (q', t, p) ∧ CycleClosure g (r, u, q')) :
    LawfulAtomStructure (ofCycles g) where
  assoc {r q p u t} hrq hut := by
    by_cases hd : Cycle.IsDiversity (r, u, t)
    · exact hassoc hd hrq hut
    · grind [mem_ofCycles_cycles, cycleClosure_one_left, cycleClosure_one_right]
  id_cycle_right hs h := by simp_all
  exists_id_cycle_right r := ⟨one, rfl, .id r⟩
  cycle_left := .left

/-- The complex algebra constructed from diversity cycles is integral. -/
instance isIntegral_ofCycles (g : Set (Cycle α β)) [LawfulAtomStructure (ofCycles g)] :
    IsIntegral (ComplexAlgebra (ofCycles g)) :=
  (ComplexAlgebra.isIntegral_iff _).mpr ⟨one, rfl⟩

instance [IsEmpty β] (g : Set (Cycle α β)) : TrivialStar (ComplexAlgebra (ofCycles g)) where
  star_trivial _ :=
    SetLike.coe_injective ((Set.image_congr fun a _ => conv_eq_self a).trans (Set.image_id' _))

/-- TODO -/
def ofSymmLabel [IsEmpty β] {X : Type*} (l : X → X → IntegralAtom α β)
    (sym : ∀ x y, l x y = l y x) (diag : ∀ x y, l x y = one ↔ x = y)
    (cycle : ∀ x y z, CycleClosure g (l x z, l z y, l x y))
    (extend : ∀ x y a b, CycleClosure g (symm a, symm b, l x y) →
      ∃ z, l x z = symm a ∧ l z y = symm b) :
    (AtomStructure.pair X).BoundedHom (ofCycles g) :=
  .ofLabel l (fun _ _ => (sym _ _).trans (conv_eq_self _).symm) diag cycle (by
    rintro x y (_ | a | ⟨b, _⟩) s h
    · exact ⟨x, (diag x x).mpr rfl, cycleClosure_one_left.mp h⟩
    · rcases s with _ | b | ⟨b, _⟩
      · exact ⟨y, cycleClosure_one_right.mp h, (diag y y).mpr rfl⟩
      · exact extend x y a b h
      · exact isEmptyElim b
    · exact isEmptyElim b)

theorem preimage_singleton_symmetricDiversityAtoms (g : Set (Cycle α β))
    [LawfulAtomStructure (ofCycles g)] :
    singleton ⁻¹' symmetricDiversityAtoms (ComplexAlgebra (ofCycles g)) = Set.range symm := by
  ext x
  cases x <;> simp

theorem preimage_singleton_nonsymmetricDiversityAtoms (g : Set (Cycle α β))
    [LawfulAtomStructure (ofCycles g)] :
    singleton ⁻¹' nonsymmetricDiversityAtoms (ComplexAlgebra (ofCycles g)) =
      Set.range (Function.uncurry nsymm) := by
  ext x
  cases x <;> simp

theorem ncard_symmetricDiversityAtoms_ofCycles (g : Set (Cycle α β))
    [LawfulAtomStructure (ofCycles g)] :
    (symmetricDiversityAtoms (ComplexAlgebra (ofCycles g))).ncard = Nat.card α := by
  rw [← ComplexAlgebra.ncard_preimage_singleton fun _ => And.left,
    preimage_singleton_symmetricDiversityAtoms,
    Set.ncard_range_of_injective fun _ _ => symm.inj]

theorem ncard_nonsymmetricDiversityAtoms_ofCycles (g : Set (Cycle α β))
    [LawfulAtomStructure (ofCycles g)] :
    (nonsymmetricDiversityAtoms (ComplexAlgebra (ofCycles g))).ncard = 2 * Nat.card β := by
  rw [← ComplexAlgebra.ncard_preimage_singleton fun _ => And.left,
    preimage_singleton_nonsymmetricDiversityAtoms,
    Set.ncard_range_of_injective (by simp [Function.Injective])]
  simp [mul_comm, Nat.card_eq_fintype_card]

instance (g : {g : Set (Cycle α β) // LawfulAtomStructure (ofCycles g)}) :
    LawfulAtomStructure (ofCycles g.val) := g.property

instance setoid (α β : Type*) :
    Setoid {g : Set (Cycle α β) // LawfulAtomStructure (ofCycles g)} where
  r g₁ g₂ := Nonempty (RelationAlgebraEquiv (ComplexAlgebra (ofCycles g₁.val))
    (ComplexAlgebra (ofCycles g₂.val)))
  iseqv := ⟨fun _ => ⟨.refl _⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

theorem_wanted exists_ofCycles_of_isIntegral {A : Type*} [RelationAlgebra A] [Finite A]
    [IsIntegral A] {s n : ℕ} (hs : (symmetricDiversityAtoms A).ncard = s)
    (hn : (nonsymmetricDiversityAtoms A).ncard = 2 * n) :
    ∃ (g : Set (Cycle (Fin s) (Fin n))) (_ : LawfulAtomStructure (ofCycles g)),
      Nonempty (RelationAlgebraEquiv A (ComplexAlgebra (ofCycles g)))

namespace IsoClass

/-- The set of isomorphism classes with `s` symmetric diversity atoms and `n` pairs of nonsymmetric
atoms. This is an abbrev for the convenience of matching the usual convention without making proofs
more complicated. -/
abbrev ofSymmNsymm (s n : ℕ) : Type := Quotient (setoid (Fin s) (Fin n))

/-- The set of isomorphism classes with `k` atoms. -/
abbrev ofAtoms (k : ℕ) : Type := Σ s, Σ n : {n // 1 + s + 2 * n = k}, ofSymmNsymm s n

theorem isEmpty_ofAtoms_zero : IsEmpty (ofAtoms 0) :=
  ⟨fun ⟨_, n, _⟩ => by lia⟩

theorem card_ofAtoms_succ_eq_sum_ofSymmNsymm (k : ℕ) :
    Nat.card (ofAtoms (k + 1)) =
      ∑ n ∈ Finset.range (k / 2 + 1), Nat.card (ofSymmNsymm (k - 2 * n) n) := by
  rw [← Finset.sum_coe_sort, ← Nat.card_sigma, eq_comm]
  apply Nat.card_eq_of_bijective (fun ⟨n, q⟩ => ⟨k - 2 * n, ⟨n, by grind⟩, q⟩)
  constructor
  · rintro ⟨n, q⟩ ⟨n', q'⟩ h
    obtain rfl : n = n' := by grind
    grind
  · rintro ⟨s, ⟨n, h⟩, q⟩
    obtain rfl : s = k - 2 * n := by lia
    exact ⟨⟨⟨n, by grind⟩, q⟩, rfl⟩

/-!
### Counts of isomorphism classes

The following statements are all of the known counts of isomorphism classes of finite integral
relation algebras, by symmetric and nonsymmetric atoms as well as overall.

They will certainly be too computationally expensive to prove here, but we
provide their statements as a reference. Proofs of the `ofAtoms` statements can start with
`simp [card_ofAtoms_succ_eq_sum_ofSymmNsymm, Finset.sum_range_succ]` and then use each of
the `ofSymmNsymm` results.
-/

theorem_wanted card_ofSymmNsymm_zero_zero : Nat.card (ofSymmNsymm 0 0) = 1

theorem_wanted card_ofAtoms_one : Nat.card (ofAtoms 1) = 1 := by
  simpa [card_ofAtoms_succ_eq_sum_ofSymmNsymm] using (❰card_ofSymmNsymm_zero_zero❱)

theorem_wanted card_ofSymmNsymm_one_zero : Nat.card (ofSymmNsymm 1 0) = 2

theorem_wanted card_ofAtoms_two : Nat.card (ofAtoms 2) = 2 := by
  simpa [card_ofAtoms_succ_eq_sum_ofSymmNsymm] using (❰card_ofSymmNsymm_one_zero❱)

theorem_wanted card_ofSymmNsymm_zero_one : Nat.card (ofSymmNsymm 0 1) = 3

theorem_wanted card_ofSymmNsymm_two_zero : Nat.card (ofSymmNsymm 2 0) = 7

theorem_wanted card_ofAtoms_three : Nat.card (ofAtoms 3) = 10 := by
  simpa [card_ofAtoms_succ_eq_sum_ofSymmNsymm, Finset.sum_range_succ] using
    congr($(❰card_ofSymmNsymm_two_zero❱) + $(❰card_ofSymmNsymm_zero_one❱))

theorem_wanted card_ofSymmNsymm_one_one : Nat.card (ofSymmNsymm 1 1) = 37

theorem_wanted card_ofSymmNsymm_three_zero : Nat.card (ofSymmNsymm 3 0) = 65

theorem_wanted card_ofAtoms_four : Nat.card (ofAtoms 4) = 102 := by
  simpa [card_ofAtoms_succ_eq_sum_ofSymmNsymm, Finset.sum_range_succ] using
    congr($(❰card_ofSymmNsymm_three_zero❱) + $(❰card_ofSymmNsymm_one_one❱))

theorem_wanted card_ofSymmNsymm_zero_two : Nat.card (ofSymmNsymm 0 2) = 83

theorem_wanted card_ofSymmNsymm_two_one : Nat.card (ofSymmNsymm 2 1) = 1316

theorem_wanted card_ofSymmNsymm_four_zero : Nat.card (ofSymmNsymm 4 0) = 3013

theorem_wanted card_ofAtoms_five : Nat.card (ofAtoms 5) = 4412 := by
  simpa [card_ofAtoms_succ_eq_sum_ofSymmNsymm, Finset.sum_range_succ] using
    congr($(❰card_ofSymmNsymm_four_zero❱) + $(❰card_ofSymmNsymm_two_one❱) +
      $(❰card_ofSymmNsymm_zero_two❱))

theorem_wanted card_ofSymmNsymm_one_two : Nat.card (ofSymmNsymm 1 2) = 47965

theorem_wanted card_ofSymmNsymm_three_one : Nat.card (ofSymmNsymm 3 1) = 988464

theorem_wanted card_ofSymmNsymm_five_zero : Nat.card (ofSymmNsymm 5 0) = 3849920

theorem_wanted card_ofAtoms_six : Nat.card (ofAtoms 6) = 4886349 := by
  simpa [card_ofAtoms_succ_eq_sum_ofSymmNsymm, Finset.sum_range_succ] using
    congr($(❰card_ofSymmNsymm_five_zero❱) + $(❰card_ofSymmNsymm_three_one❱) +
      $(❰card_ofSymmNsymm_one_two❱))

theorem_wanted card_ofSymmNsymm_zero_three : Nat.card (ofSymmNsymm 0 3) = 4492953

theorem_wanted card_ofSymmNsymm_two_two : Nat.card (ofSymmNsymm 2 2) = 2186435732

theorem_wanted card_ofSymmNsymm_four_one : Nat.card (ofSymmNsymm 4 1) = 50265788140

theorem_wanted card_ofSymmNsymm_six_zero : Nat.card (ofSymmNsymm 6 0) = 292352449486

theorem_wanted card_ofAtoms_seven : Nat.card (ofAtoms 7) = 344809166311 := by
  simpa [card_ofAtoms_succ_eq_sum_ofSymmNsymm, Finset.sum_range_succ] using
    congr($(❰card_ofSymmNsymm_six_zero❱) + $(❰card_ofSymmNsymm_four_one❱) +
      $(❰card_ofSymmNsymm_two_two❱) + $(❰card_ofSymmNsymm_zero_three❱))

theorem_wanted card_ofSymmNsymm_one_three : Nat.card (ofSymmNsymm 1 3) = 52506245239168

end IsoClass

end IntegralAtom

end Cslib.RelationAlgebra
