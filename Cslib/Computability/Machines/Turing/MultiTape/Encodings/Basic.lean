/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module

public import Cslib.Computability.Encoding.Basic
public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic

/-!
# Machines on encoded values

Machines see only code words, and the machines for the default encodings of `Cslib.Encoding`
usually do not depend on the encodings of the components of a value. The complexity of a function
on encoded values is therefore obtained in two steps: a machine computes a function on Boolean
words, and this function realizes the function on values in the sense of `Cslib.Encoding.Realizes`.

## Main results

* `Turing.MultiTapeTM.ComputesFunInTimeAndSpace.of_realizes`: a machine that computes a function
  on Boolean words computes every function realized by it, within the same bounds.
* `Turing.MultiTapeTM.ComputableInTimeAndSpace.of_realizes`: a function realized by a computable
  function on Boolean words is computable within the same bounds.
-/

public section

namespace Turing.MultiTapeTM

open Cslib.Encoding

variable {α β : Type*} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}

variable {f : α → β} {g : List Bool → List Bool} {t s : List Bool → ℕ}

/-- A machine that computes a function `g` on Boolean words computes every function on encoded
values that `g` realizes, within the bounds of `g` taken at the code word of the input. -/
theorem ComputesFunInTimeAndSpace.of_realizes {k : ℕ} {State : Type*}
    {tm : MultiTapeTM k Bool State} (hg : tm.ComputesFunInTimeAndSpace encBits encBits g t s)
    (h : Realizes g f encIn encOut) :
    tm.ComputesFunInTimeAndSpace encIn encOut f (fun a => t (encIn a)) (fun a => s (encIn a)) :=
  fun a => by rw [← h a]; exact hg (encIn a)

/-- A function on encoded values that is realized by a computable function `g` on Boolean words is
computable within the bounds of `g`, taken at the code word of the input. -/
theorem ComputableInTimeAndSpace.of_realizes (hg : ComputableInTimeAndSpace g encBits encBits t s)
    (h : Realizes g f encIn encOut) :
    ComputableInTimeAndSpace f encIn encOut (fun a => t (encIn a)) (fun a => s (encIn a)) := by
  obtain ⟨k, State, hfinite, tm, htm⟩ := hg
  exact ⟨k, State, hfinite, tm, htm.of_realizes h⟩

end Turing.MultiTapeTM
