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
example : (integral_cycles% -lawful (symm := [a, b]) (nsymm := [x, y]) (b~, y~, x) (a, x, y~)) =
    ofCycles (↑({(.symm 1, .nsymm 1 true, .nsymm 0 false),
      (.symm 0, .nsymm 0 false, .nsymm 1 true)} : Finset (Cycle (Fin 2) (Fin 2)))) := rfl

/-- error: duplicate atom name 'a' -/
#guard_msgs in
example : AtomStructure (IntegralAtom (Fin 1) (Fin 1)) := integral_cycles% (symm := a) (nsymm := a)

/-- error: expected an atom name -/
#guard_msgs in
example : AtomStructure (IntegralAtom (Fin 2) (Fin 0)) := integral_cycles% (symm := [a, 1])

/-- error: undeclared atom 'b' -/
#guard_msgs in
example : AtomStructure (IntegralAtom (Fin 0) (Fin 1)) := integral_cycles% (nsymm := a) (a, b~, a)

-- works in macros
local macro "withSymmetricAtom% " x:ident : term =>
  `(integral_cycles% (symm := a) (nsymm := [$x]) (a, $x, $x~))

private abbrev mixedAtoms := withSymmetricAtom% a

example : mixedAtoms = (integral_cycles% -lawful (symm := s) (nsymm := n) (s, n, n~)) := rfl

-- typeclass was registered
example : LawfulAtomStructure mixedAtoms := inferInstance

private abbrev identityOnly := integral_cycles% -lawful

-- typeclass was *not* registered
example : LawfulAtomStructure identityOnly := by
  fail_if_success infer_instance
  integral_cycles_lawful

#guard_msgs (drop info) in
#check_failure (integral_cycles% (symm := [a, b]))

example : AtomStructure (IntegralAtom (Fin 2) (Fin 0)) := integral_cycles% -lawful (symm := [a, b])

open IntegralAtom in
example :
    let g := {c : Cycle ℕ Empty | c.1 = .symm 0}
    CycleClosure g (.symm 1, one, .symm 0) ∧ ¬ CycleClosure g (.symm 1, one, .symm 2) := by
  decide

-- check that we can overwrite the macro
local macro_rules
  | `(tactic| integral_cycles_lawful) => `(tactic| (trace "reusing mixedAtoms"; infer_instance))

/-- info: reusing mixedAtoms -/
#guard_msgs in
example := integral_cycles% (symm := a) (nsymm := b) (a, b, b~)

end CslibTests
