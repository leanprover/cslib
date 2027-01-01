/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module

public import Cslib.Computability.Machines.Turing.MultiTape.Combinators.Id
public import Cslib.Computability.Machines.Turing.MultiTape.Combinators.TransduceOutput

/-!
# Turing machine simulation of finite sequential and subsequential transducers

A function on Boolean words computed by a finite sequential or
subsequential transducer is computable by a multitape Turing machine in zero work space
and at most one step per input and output symbol, plus one step to halt.

The construction reads the input with the identity machine and transduces its output.
Sequential transducers use the same construction with empty final output.
-/

public section

namespace Turing.MultiTapeTM

open Cslib.Automata

/-- A function on binary words realized by a finite subsequential transducer is computable
in time linear in the input and output lengths and in zero work space. -/
theorem computableInTimeAndSpace_of_subsequential {State : Type} [Finite State]
    (transducer : SubsequentialTransducer State Bool Bool) (f : List Bool → List Bool)
    (h : ∀ w, transducer.eval w = f w) :
    ComputableInTimeAndSpace f (Function.Embedding.refl _) (Function.Embedding.refl _)
      (fun w => w.length + (f w).length + 1) (fun _ => 0) := by
  simpa only [Function.Embedding.coe_refl, id_eq, Nat.add_right_comm] using
    (computableInTimeAndSpace_id (enc := Function.Embedding.refl _)).transduceOutput_length
      transducer (encOut' := Function.Embedding.refl _) h

/-- A function realized by a finite sequential transducer has the same time and space bounds
as its subsequential extension with empty final output. -/
theorem computableInTimeAndSpace_of_sequential {State : Type} [Finite State]
    (transducer : SequentialTransducer State Bool Bool) (f : List Bool → List Bool)
    (h : ∀ w, transducer.eval w = f w) :
    ComputableInTimeAndSpace f (Function.Embedding.refl _) (Function.Embedding.refl _)
      (fun w => w.length + (f w).length + 1) (fun _ => 0) :=
  computableInTimeAndSpace_of_subsequential transducer.toSubsequential f h

end Turing.MultiTapeTM
