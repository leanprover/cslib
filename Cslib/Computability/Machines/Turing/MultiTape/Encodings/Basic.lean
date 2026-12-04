/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module

public import Cslib.Computability.Encoding.Basic
public import Cslib.Computability.Machines.Turing.MultiTape.Combinators.AlmostConstant
public import Cslib.Computability.Machines.Turing.MultiTape.Transducer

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
* `Turing.MultiTapeTM.ComputesFunInTimeAndSpace.congr_out`,
  `Turing.MultiTapeTM.ComputableInTimeAndSpace.congr_out`: the output type and encoding of a
  computable function can be replaced by ones that yield the same code words.
* `Turing.MultiTapeTM.computableInTimeAndSpace_const`: constant functions are computable in
  constant time and zero space.
-/

public section

namespace Turing.MultiTapeTM

open Cslib.Encoding

variable {α β γ : Type*} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}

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

/-- A machine that computes `f` computes every `f'` whose values have the same code words,
possibly with another output type and encoding, within the same bounds. -/
theorem ComputesFunInTimeAndSpace.congr_out {k : ℕ} {Symbol State : Type*}
    {tm : MultiTapeTM k Symbol State} {encIn : α ↪ List Symbol} {encOut : β ↪ List Symbol}
    {encOut' : γ ↪ List Symbol} {f : α → β} {f' : α → γ} {t s : α → ℕ}
    (h : tm.ComputesFunInTimeAndSpace encIn encOut f t s)
    (henc : ∀ a, encOut' (f' a) = encOut (f a)) :
    tm.ComputesFunInTimeAndSpace encIn encOut' f' t s :=
  fun a => by rw [henc a]; exact h a

/-- If `f` is computable, then so is every `f'` whose values have the same code words, possibly
with another output type and encoding, within the same bounds. -/
theorem ComputableInTimeAndSpace.congr_out {f : α → β} {f' : α → γ} {encOut' : γ ↪ List Bool}
    {t s : α → ℕ} (h : ComputableInTimeAndSpace f encIn encOut t s)
    (henc : ∀ a, encOut' (f' a) = encOut (f a)) :
    ComputableInTimeAndSpace f' encIn encOut' t s := by
  obtain ⟨k, State, hfinite, tm, htm⟩ := h
  exact ⟨k, State, hfinite, tm, htm.congr_out henc⟩

/-- A constant function is computable in the length of the code of its value plus two steps, and
in zero space, relative to every input encoding. -/
theorem computableInTimeAndSpace_const (b : β) :
    ComputableInTimeAndSpace (fun _ : α => b) encIn encOut (fun _ => (encOut b).length + 2)
      (fun _ => 0) :=
  (computableInTimeAndSpace_almostConstTime _ ∅ (encOut b) (by simp)).mono
    (fun _ => by simp only [almostConstTime, Finset.sup_empty, bot_eq_zero]; lia) fun _ => le_rfl

end Turing.MultiTapeTM
