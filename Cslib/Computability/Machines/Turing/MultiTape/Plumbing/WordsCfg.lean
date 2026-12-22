/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module

public import Cslib.Computability.Machines.Turing.MultiTape.Configuration

/-!
# Tapes holding words

The normal form in which "tape transformer" machines (cf. `TransformsTapes.lean`) start and finish:
every work tape holds a word in the cells `0, 1, …` and is blank everywhere else, with every head
at the start.

## Main definitions

* `Turing.tapeOfList`: the tape holding exactly a given word.
* `Turing.Tapes.words`: the tapes holding given words, with every head at the start.
-/

@[expose] public section

namespace Turing

variable {k : ℕ} {State Symbol : Type*}

/-- A tape containing exactly the symbols of `xs` at positions `0, ..., xs.length - 1`. -/
def tapeOfList (xs : List Symbol) : ℤ → Option Symbol
  | .ofNat n => xs[n]?
  | .negSucc _ => none

@[simp]
lemma tapeOfList_ofNat (xs : List Symbol) (n : ℕ) : tapeOfList xs n = xs[n]? := rfl

@[simp]
lemma tapeOfList_negSucc (xs : List Symbol) (n : ℕ) :
    tapeOfList xs (.negSucc n) = none := rfl

/-- Appending one symbol writes precisely the cell after the existing word. -/
lemma tapeOfList_append_single (xs : List Symbol) (x : Symbol) :
    tapeOfList (xs ++ [x]) = Function.update (tapeOfList xs) (xs.length : ℤ) (some x) := by
  funext z
  cases z with
  | negSucc n => simp [tapeOfList]
  | ofNat n => grind [tapeOfList]

/-- A cell of `tapeOfList xs` is blank exactly outside the positions `0, …, xs.length - 1`. -/
lemma tapeOfList_eq_none_iff (xs : List Symbol) (z : ℤ) :
    tapeOfList xs z = none ↔ z < 0 ∨ (xs.length : ℤ) ≤ z := by
  cases z <;> simp

/-- The blank tape holds the empty word. -/
@[simp]
lemma tapeOfList_nil : tapeOfList ([] : List Symbol) = fun _ => none := by
  funext z
  cases z <;> simp

/-- The cell at position `0` holds the first symbol of the word. -/
lemma tapeOfList_zero (xs : List Symbol) : tapeOfList xs 0 = xs.head? := by
  have h : (0 : ℤ) = ((0 : ℕ) : ℤ) := rfl
  rw [h, tapeOfList_ofNat]
  cases xs <;> rfl

/-- `Tapes.words input ws out` are the tapes on which work tape `i` holds exactly the word `ws i`
with its head at the start, the input head is at the start of the input and the output is `out`. -/
@[simps -fullyApplied]
def Tapes.words (input : List Symbol) (ws : Fin k → List Symbol) (out : List Symbol) :
    Tapes k Symbol input :=
  ⟨1, fun i => tapeOfList (ws i), fun _ => 0, out⟩

end Turing
