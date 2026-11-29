/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

import Cslib.Foundations.RelationAlgebra.IntegralCycles

/-! Tests for the `integral_cycles%` elaborator and its diagnostics. -/

namespace CslibTests

open Cslib.RelationAlgebra

-- Names are indexed in declaration order within each list.
open IntegralAtom in
example : (integral_cycles% (symm := [a, b]) (nsymm := [x, y]) (b~, y~, x) (a, x, y~)) =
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

-- works in macros
local macro "withSymmetricAtom% " x:ident : term =>
  `(integral_cycles% (symm := a) (nsymm := [$x]) (a, $x, $x~))

private abbrev mixedAtoms := withSymmetricAtom% a

example : mixedAtoms = (integral_cycles% (symm := s) (nsymm := n) (s, n, n~)) := rfl

private instance : LawfulAtomStructure mixedAtoms := by integral_cycles_lawful

private abbrev identityOnly := integral_cycles%

-- the term elaborator does *not* register the typeclass
example : LawfulAtomStructure identityOnly := by
  fail_if_success infer_instance
  integral_cycles_lawful

-- the term elaborator has no side effects, so it can be used in a theorem body
private theorem lawful_in_theorem : True := by
  have : LawfulAtomStructure (integral_cycles% (symm := a) (a, a, a)) := by integral_cycles_lawful
  trivial

-- a structure that is not associative still elaborates, but is not lawful
/--
error: Tactic `decide` proved that the proposition
  IntegralAtom.checkAssoc ∅ = true
is false
-/
#guard_msgs in
example : LawfulAtomStructure (integral_cycles% (symm := [a, b])) := by integral_cycles_lawful

-- check that we can overwrite the macro
local macro_rules
  | `(tactic| integral_cycles_lawful) => `(tactic| (trace "reusing mixedAtoms"; infer_instance))

/-- info: reusing mixedAtoms -/
#guard_msgs in
example : LawfulAtomStructure (integral_cycles% (symm := a) (nsymm := b) (a, b, b~)) := by
  integral_cycles_lawful

end CslibTests
