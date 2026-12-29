/-
Copyright (c) 2026 Ido Ram & Roi Tiefenbrunn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ido Ram & Roi Tiefenbrunn
-/

module

public import Cslib.Computability.Automata.DA.Basic
public import Cslib.Computability.Automata.DetOneCounterNet.Basic

/-! # Translation of Deterministic Automata into Deterministic One Counter Nets -/

@[expose] public section

namespace Cslib.Automata.DA.FinAcc
open Acceptor
open Cslib.Automata.DA

variable {State Symbol : Type*}

section DetOneCounterNet

/-- `DA.FinAcc` is a special case of `DetOneCounterNet.FinAcc`. -/
@[scoped grind =]
def toDetOneCounterNet (a : DA.FinAcc State Symbol) : DetOneCounterNet.FinAcc State Symbol := {
  tr := fun q σ => (a.tr q σ, SignType.zero)
  start := a.start
  accept := a.accept
}

/-- The `DetOneCounterNet.FinAcc` constructed from a `DA.FinAcc` has the same language. -/
@[simp]
theorem toDetOneCounterNet_language_eq {a : DA.FinAcc State Symbol}
    : language a.toDetOneCounterNet = language a := by
  ext xs
  have equiv_states
      : a.toDetOneCounterNet.toNatFLTS.mtr (some (a.start, 0)) xs = some (a.mtr a.start xs, 0) := by
    induction xs using List.reverseRecOn with
    | nil => simp
    | append_singleton head tail ih =>
      simp only [FLTS.mtr_concat_eq, ih]
      exact Option.mem_def.mp rfl
  simp [Accepts]
  grind

end DetOneCounterNet

end Cslib.Automata.DA.FinAcc
