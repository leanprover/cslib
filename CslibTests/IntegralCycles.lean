/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Cslib.Foundations.RelationAlgebra.IntegralCycles
public import Cslib.Foundations.RelationAlgebra.Representation

/-! Tests for the `integral_cycles%` elaborator and its diagnostics. -/

public section

namespace CslibTests

open Cslib.RelationAlgebra

-- Names are indexed in declaration order within each list.
open IntegralAtom in
example : (integral_cycles% (symm := [a, b]) (nsymm := [x, y]) (b, y~, x) (a, x, y~)) =
    ofCycles (↑({(.symm 1, .nsymm 1 true, .nsymm 0 false),
      (.symm 0, .nsymm 0 false, .nsymm 1 true)} : Finset (Cycle (Fin 2) (Fin 2)))) := by
  with_reducible rfl

-- the error is reported at the second occurrence
/--
@ +1:97...98
error: duplicate atom name 'a'
-/
#guard_msgs (positions := true) in
example : AtomStructure (IntegralAtom (Fin 1) (Fin 1)) := integral_cycles% (symm := a) (nsymm := a)

/-- error: expected an atom name -/
#guard_msgs in
example : AtomStructure (IntegralAtom (Fin 2) (Fin 0)) := integral_cycles% (symm := [a, 1])

/-- error: expected an atom name or a list of atom names -/
#guard_msgs in
example : AtomStructure (IntegralAtom (Fin 1) (Fin 0)) := integral_cycles% (symm := #[`a])

/-- error: undeclared atom 'b' -/
#guard_msgs in
example : AtomStructure (IntegralAtom (Fin 0) (Fin 1)) := integral_cycles% (nsymm := a) (a, b~, a)

-- the error is reported at the `~`
/--
@ +1:92...93
error: symmetric atom 'a' cannot be marked with `~`
-/
#guard_msgs (positions := true) in
example : AtomStructure (IntegralAtom (Fin 1) (Fin 0)) := integral_cycles% (symm := a) (a, a~, a)

-- works in macros
local macro "withSymmetricAtom% " x:ident : term =>
  `(integral_cycles% (symm := a) (nsymm := [$x]) (a, $x, $x~))

private abbrev mixedAtoms := withSymmetricAtom% a

example : mixedAtoms = (integral_cycles% (symm := s) (nsymm := n) (s, n, n~)) := rfl

private instance : LawfulAtomStructure mixedAtoms := by integral_cycles_lawful

private abbrev identityOnly := integral_cycles%

-- the term elaborator has no side effects, so it can be used in a theorem body
private theorem lawful_in_theorem : True := by
  have : LawfulAtomStructure (integral_cycles% (symm := a) (a, a, a)) := by integral_cycles_lawful
  trivial

-- a structure that is not associative still elaborates, but is not lawful
/--
error: Tactic `decide` proved that the proposition
  LawfulAtomStructure (IntegralAtom.ofCycles ↑∅)
is false
-/
#guard_msgs in
example : LawfulAtomStructure (integral_cycles% (symm := [a, b])) := by integral_cycles_lawful

-- a more "real" example from the literature
-- some API is suboptimal, but this is good as a reference point

/-- The atom structure of the integral relation algebra $14_{37}$. This is the first example
(by size, not historically) of a non-representable RA. -/
abbrev ra14 : AtomStructure (IntegralAtom (Fin 1) (Fin 1)) :=
  integral_cycles% (symm := a) (nsymm := r) (r, r, r) (a, r, r) (r, a, r) (r, a, a)

instance : LawfulAtomStructure ra14 := by integral_cycles_lawful

open SetRel in
theorem not_representable_ra14 : ¬ Representable (ComplexAlgebra ra14) := by
  rintro ⟨ι, β, ⟨f, hf⟩⟩
  -- TODO: make atom names automatically from `integral_cycles%`?
  let a : ComplexAlgebra ra14 := {.symm 0}
  let r : ComplexAlgebra ra14 := {.nsymm 0 false}
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (map_bot f ▸ hf.ne (by decide : r ≠ ⊥))
  let g := (Cslib.RelationAlgebraHom.eval _ i).comp f
  obtain ⟨⟨x, y⟩, hxy⟩ : (g r).Nonempty := Set.ne_empty_iff_nonempty.mp hi
  have : IsRelSymm a := ⟨by decide⟩
  have : IsRelTrans r := ⟨by decide⟩
  have : (g a).IsSymm := (SetRel.isSymm_iff_isRelSymm _).mpr inferInstance
  have : (g r).IsTrans := (SetRel.isTrans_iff_isRelTrans _).mpr inferInstance
  have h₁ : g r ≤ g a * g a := by simpa using g.mono (by decide : r ≤ a * a)
  have h₂ : g r ≤ g a * g r := by simpa using g.mono (by decide : r ≤ a * r)
  have h₃ : g a * g a ≤ 1 ⊔ (g r ⊔ star (g r)) := by
    simpa [map_star] using g.mono (by decide : a * a ≤ 1 ⊔ (r ⊔ star r))
  have h₄ : Disjoint (g a) (g r) := .map g (by decide)
  have h₅ {x y z} (h : x ~[g a] y) (h' : y ~[g a] z) : x = z ∨ x ~[g r] z ∨ z ~[g r] x :=
    h₃ (SetRel.prodMk_mem_comp h h')
  obtain ⟨z, hxz, hzy⟩ := h₁ hxy
  obtain ⟨w, hxw, hwy⟩ := h₂ hxy
  obtain ⟨v, hwv, hvy⟩ := h₁ hwy
  grind [Set.disjoint_left.mp h₄, SetRel.symm (g a), SetRel.trans (g r)]

end CslibTests
