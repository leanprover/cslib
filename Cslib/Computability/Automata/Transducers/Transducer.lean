/-
Copyright (c) 2026 Fabrizio Montesi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Montesi
-/

module

public import Cslib.Init

/-! # Transducers -/

@[expose] public section

namespace Cslib.Automata

/-- A `Transducer` is an automaton that translates strings (lists of symbols, from an input to an
output alphabet). -/
class Transducer (A : Type u) (InSymbol OutSymbol : outParam (Type v)) where
  /-- The string `xs` can be translated into `ys` by `a`, written `xs [a]↦ ys`. -/
  Translates (a : A) (xs : List InSymbol) (ys : List OutSymbol) : Prop

@[inherit_doc]
scoped notation:50 xs:51 " [" a "]↦ " ys:51 => Transducer.Translates a xs ys

end Cslib.Automata
