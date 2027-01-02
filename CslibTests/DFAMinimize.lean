/-
Copyright (c) 2026 Coleman Maher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Coleman Maher
-/

import Cslib.Computability.Automata.DA.Minimize

namespace CslibTests.DFAMinimize

open Cslib.Automata Acceptor

/-! Two DFAs recognizing the language of `Bool` lists with an odd number of `true`s:
`oddCompact` has 2 states (minimal), while `oddRedundant` has 4 states (counting mod 4, with
states 1 and 3 both accepting, and states 0 and 2 equivalent). -/

private def oddCompact : DA.FinAcc Bool Bool where
  tr q b := xor q b
  start := false
  accept := {true}

private def oddRedundant : DA.FinAcc (Fin 4) Bool where
  tr q b := if b then q + 1 else q
  start := 0
  accept := {1, 3}

/-- Computable decision procedure verifies that the 2-state and 4-state DFAs recognize the same
language via Moore's bound (`2 + 4 - 2 = 4`). -/
example : language oddCompact = language oddRedundant := by
  let : DecidablePred (· ∈ oddCompact.accept) := fun b =>
    inferInstanceAs (Decidable (b = true))
  let : DecidablePred (· ∈ oddRedundant.accept) := fun q =>
    inferInstanceAs (Decidable (q = 1 ∨ q = 3))
  let := oddCompact.decidableLanguageEq oddRedundant
  decide

/-- States `0` and `2` of `oddRedundant` are state-equivalent, while `0` and `1` are not. -/
example : oddRedundant.StateEquiv 0 2 ∧ ¬ oddRedundant.StateEquiv 0 1 := by
  let : DecidablePred (· ∈ oddRedundant.accept) := fun q =>
    inferInstanceAs (Decidable (q = 1 ∨ q = 3))
  let := oddRedundant.decidableStateEquiv
  decide

/-- `oddCompact` is reachable and observable, hence minimal by the structural characterization. -/
example : oddCompact.IsMinimalAutomaton (language oddCompact) := by
  rw [oddCompact.isMinimalAutomaton_iff_isReachable_and_isObservable]
  refine ⟨?_, ?_⟩
  · intro b
    cases b with
    | false => exact ⟨[], rfl⟩
    | true => exact ⟨[true], rfl⟩
  · intro b₁ b₂ h
    have h0 := h []
    cases b₁ <;> cases b₂ <;> simp [oddCompact] at h0 ⊢

/-- Quotient minimization of `oddRedundant` produces a minimal DFA for `language oddRedundant`. -/
example : oddRedundant.minimize.IsMinimalAutomaton (language oddRedundant) :=
  oddRedundant.minimize_isMinimalAutomaton

/-- Brzozowski minimization of `oddRedundant` produces a minimal DFA for `language oddRedundant`. -/
example : oddRedundant.brzozowski.IsMinimalAutomaton (language oddRedundant) :=
  oddRedundant.brzozowski_isMinimalAutomaton

/-! Nondeterministic automaton for words ending in `true`: Brzozowski's algorithm turns this NFA
directly into a minimal DFA for the same language. -/

private def endsWithTrueNFA : NA.FinAcc Bool Bool where
  Tr
    | false, _, false => True
    | false, true, true => True
    | _, _, _ => False
  start := {false}
  accept := {true}

example : endsWithTrueNFA.brzozowski.IsMinimalAutomaton (language endsWithTrueNFA) :=
  endsWithTrueNFA.brzozowski_isMinimalAutomaton

/-! Sharpness of Moore's `n - 2` bound: a 4-state chain over `Unit` whose only accepting state is
`3`. States `0` and `1` are `1`-equivalent (`4 - 2 - 1 = 1`) and distinguished by `[(), ()]` of
length `2 = 4 - 2`. -/

private def chain4 : DA.FinAcc (Fin 4) Unit where
  tr q _ := match q with
    | 0 => 1
    | 1 => 2
    | 2 => 3
    | 3 => 3
  start := 0
  accept := {3}

example : chain4.StateEquivUpTo 1 0 1 ∧ ¬ chain4.StateEquivUpTo 2 0 1 := by
  let : DecidablePred (· ∈ chain4.accept) := fun q =>
    inferInstanceAs (Decidable (q = 3))
  let := chain4.decidableStateEquivUpTo 1
  let := chain4.decidableStateEquivUpTo 2
  decide

end CslibTests.DFAMinimize
