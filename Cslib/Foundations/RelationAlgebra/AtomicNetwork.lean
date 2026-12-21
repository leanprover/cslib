/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Cslib.Foundations.RelationAlgebra.AtomStructure

/-!
TODO

## References

* [R. Hirsch and I. Hodkinson, *Step by step — building representations in algebraic
  logic*][HirschHodkinson1997], Sections 3.4, 4.1 and 5
* [R. Hirsch and I. Hodkinson, *Representability is not decidable for finite relation
  algebras*][HirschHodkinson2001], Section 2.1

-/

public section

namespace Cslib.RelationAlgebra

variable {α D D' : Type*}

/-- TODO -/
structure AtomicNetwork (F : AtomStructure α) (D : Type*) where
  /-- TODO -/
  label : D → D → α
  /-- TODO -/
  label_mem_id {d e : D} : label d e ∈ F.id ↔ d = e
  /-- TODO -/
  conv_label (d e : D) : F.conv (label d e) = label e d
  /-- TODO -/
  label_mem_cycles (d e f : D) : (label d e, label e f, label d f) ∈ F.cycles

namespace AtomicNetwork

variable {F : AtomStructure α}

instance : CoeFun (AtomicNetwork F D) fun _ => D → D → α := ⟨label⟩

@[ext]
theorem ext {N M : AtomicNetwork F D} (h : ∀ d e, N d e = M d e) : N = M := by
  cases N
  cases M
  congr
  exact funext₂ h

/-- TODO -/
@[expose, simps]
def comap (N : AtomicNetwork F D) (f : D' ↪ D) : AtomicNetwork F D' where
  label d e := N (f d) (f e)
  label_mem_id := N.label_mem_id.trans f.injective.eq_iff
  conv_label _ _ := N.conv_label _ _
  label_mem_cycles _ _ _ := N.label_mem_cycles _ _ _

/-- TODO -/
@[expose]
def Saturated (N : AtomicNetwork F D) : Prop :=
  ∀ ⦃m n a b⦄, (a, b, N m n) ∈ F.cycles → ∃ p, N m p = a ∧ N p n = b

/-- TODO -/
theorem Saturated.comap {N : AtomicNetwork F D} (h : N.Saturated) (e : D' ≃ D) :
    (N.comap e.toEmbedding).Saturated := fun m n _ _ hab =>
  let ⟨p, hp⟩ := h (m := e m) (n := e n) hab
  ⟨e.symm p, by simpa using hp⟩

variable {A : AtomStructure α} [LawfulAtomStructure A] {N : AtomicNetwork A D}

/-- TODO -/
def Saturated.hom (h : N.Saturated) : RelationAlgebraHom (ComplexAlgebra A) (SetRel D D) where
  toFun x := {e | N e.1 e.2 ∈ x}
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl
  map_one' := by
    ext ⟨m, n⟩
    exact N.label_mem_id
  map_mul' x y := by
    ext ⟨m, n⟩
    constructor
    · rintro ⟨r, hr, s, hs, hrs⟩
      obtain ⟨p, rfl, rfl⟩ := h hrs
      exact ⟨p, hr, hs⟩
    · rintro ⟨p, hp, hq⟩
      exact ⟨_, hp, _, hq, N.label_mem_cycles m p n⟩
  map_star' x := by
    ext ⟨m, n⟩
    exact (ComplexAlgebra.mem_star.trans (by rw [← N.conv_label m n]) :
      N m n ∈ star x ↔ N n m ∈ x)

@[simp]
theorem Saturated.mem_hom (h : N.Saturated) {x : ComplexAlgebra A} {m n : D} :
    (m, n) ∈ h.hom x ↔ N m n ∈ x := .rfl

end AtomicNetwork

end Cslib.RelationAlgebra

namespace Cslib.RelationAlgebraHom

open RelationAlgebra

variable {α X : Type*} {A : AtomStructure α} [LawfulAtomStructure A]

/-- TODO -/
theorem exists_saturated [Finite α] (f : RelationAlgebraHom (ComplexAlgebra A) (SetRel X X)) :
    ∃ N : AtomicNetwork A X, N.Saturated ∧ ∀ x m n, (m, n) ∈ f x ↔ N m n ∈ x := by
  have atom (m n : X) : ∃ a, (m, n) ∈ f ⟨{a}⟩ := by
    have key (s : Set α) : (m, n) ∈ f ⟨s⟩ → ∃ a, (m, n) ∈ f ⟨{a}⟩ := by
      induction s, s.toFinite using Set.Finite.induction_on with
      | empty => exact fun h => ((map_bot f).le h).elim
      | @insert a s _ _ ih =>
        intro h
        rw [show (⟨insert a s⟩ : ComplexAlgebra A) = ⟨{a}⟩ ⊔ ⟨s⟩ from rfl, map_sup] at h
        exact h.elim (fun h => ⟨a, h⟩) ih
    exact key Set.univ ((map_top f).ge trivial)
  choose label hlabel using atom
  have mem (x : ComplexAlgebra A) (m n : X) : (m, n) ∈ f x ↔ label m n ∈ x := by
    refine ⟨fun h => by_contra fun hx => ?_, fun h => ?_⟩
    · have : (m, n) ∈ f (⟨{label m n}⟩ ⊓ x) := by
        rw [map_inf]
        exact ⟨hlabel m n, h⟩
      rw [show ⟨{label m n}⟩ ⊓ x = ⊥ from ComplexAlgebra.ext fun a =>
        ⟨fun ⟨ha, hax⟩ => hx (ha ▸ hax), False.elim⟩, map_bot] at this
      exact this
    · exact OrderHomClass.mono f (show (⟨{label m n}⟩ : ComplexAlgebra A) ≤ x from
        fun a ha => ha ▸ h) (hlabel m n)
  have mul (m n : X) (a b : α) :
      (a, b, label m n) ∈ A.cycles ↔ ∃ p, label m p = a ∧ label p n = b := by
    have := mem (⟨{a}⟩ * ⟨{b}⟩) m n
    rw [map_mul] at this
    refine Iff.trans ⟨fun h => ⟨a, rfl, b, rfl, h⟩, ?_⟩ (this.symm.trans ?_)
    · rintro ⟨_, rfl, _, rfl, h⟩
      exact h
    · exact exists_congr fun p => and_congr (mem _ m p) (mem _ p n)
  refine ⟨⟨label, fun {d e} => ?_, fun d e => ?_, fun d e g => ?_⟩, fun m n a b => (mul m n a b).mp,
    mem⟩
  · rw [← SetRel.mem_one, ← map_one f]
    exact (mem 1 d e).symm
  · have := (mem (star ⟨{label e d}⟩) d e).mp (by rw [map_star]; exact hlabel e d)
    exact ComplexAlgebra.mem_star.mp this
  · exact (mul d g _ _).mpr ⟨e, rfl, rfl⟩

end Cslib.RelationAlgebraHom
