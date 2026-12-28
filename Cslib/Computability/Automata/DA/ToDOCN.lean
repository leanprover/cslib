/-
Copyright (c) 2026 Ido Ram & Roi Tiefenbrunn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ido Ram & Roi Tiefenbrunn
-/

module

public import Cslib.Computability.Automata.DA.Basic
public import Cslib.Computability.Automata.DOCN.Basic

/-! # Translation of Deterministic Automata into Deterministic One Counter Nets -/

@[expose] public section

namespace Cslib.Automata.DA

variable {State Symbol : Type*}

section DOCN

/-- `DA` is a special case of `DOCN`. -/
@[scoped grind =]
def toDOCN (a : DA State Symbol) : DOCN State Symbol := {
  tr := fun q σ => (a.tr q σ, SignType.zero)
  start := a.start
}

instance : Coe (DA State Symbol) (DOCN State Symbol) where
  coe := toDOCN

namespace FinAcc

/-- `DA.FinAcc` is a special case of `DOCN.FinAcc`. -/
@[scoped grind =]
def toDOCNFinAcc (a : DA.FinAcc State Symbol) : DOCN.FinAcc State Symbol := {
  a.toDOCN with
  accept := a.accept
}

open Acceptor in
/-- The `DOCN.FinAcc` constructed from a `DA.FinAcc` has the same language. -/
@[simp, scoped grind _=_]
theorem toDOCNFinAcc_language_eq {a : DA.FinAcc State Symbol}
    : language a.toDOCNFinAcc = language a := by
  ext xs
  have equiv_states
      : a.toDOCNFinAcc.toNatFLTS.mtr (some (a.start, 0)) xs = some (a.mtr a.start xs, 0) := by
    induction xs using List.reverseRecOn with
    | nil => simp
    | append_singleton head tail ih =>
      simp only [FLTS.mtr_concat_eq, ih]
      exact Option.mem_def.mp rfl
  simp [Accepts]
  grind

end FinAcc
end DOCN

end Cslib.Automata.DA
