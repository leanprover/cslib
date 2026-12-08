/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Aviv Bar Natan
-/

module

public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.TransformsTapes

/-!
# Repeating a machine until a tape goes blank

`repeatUntilBlank i tm` runs `tm` repeatedly. After each round it reads the cell under the head of
work tape `i` and halts if that cell is blank. Each round of a `Turing.MultiTapeTM.TransformsTapes`
specification ends with every head on the first cell of its word, so the loop halts exactly when
the word on tape `i` is empty. The body always runs at least once.

## Main results

* `Turing.MultiTapeTM.transformsTapes_repeatUntilBlank`: a loop invariant preserved by every round
  gives a specification of `repeatUntilBlank i tm`, with time bound `(rounds + 1) * (t + 1)` and
  space bound `2 * k * s + k`.
-/

namespace Turing.MultiTapeTM

variable {k : ℕ} {Symbol State : Type*} {input : List Symbol}

/-- The test of tape `i`: it halts if the cell under the head of tape `i` is blank and otherwise
stays in its only state, moving no head. -/
public def RepeatUntilBlank.blankTest (i : Fin k) : MultiTapeTM k Symbol Unit :=
  ofTr () fun _ _ work =>
    { inputTape := 0, workTapes := fun _ => (none, 0), output := none,
      state := (work i).map fun _ => () }

/-- `tm` combined with the test of tape `i`: halting of `tm` goes to the test, which halts the loop
if the cell under the head of tape `i` is blank and otherwise restarts `tm`. -/
public noncomputable abbrev repeatUntilBlank (i : Fin k) (tm : MultiTapeTM k Symbol State) :
    MultiTapeTM k Symbol (State ⊕ Unit) :=
  combine tm (RepeatUntilBlank.blankTest i) (handOver ()) (Option.map fun _ => .inl tm.q₀)
    (.inl tm.q₀)

namespace RepeatUntilBlank

variable {i : Fin k} {tm : MultiTapeTM k Symbol State}

/-- From the test on tapes holding words, the machine halts if the word on tape `i` is empty and
otherwise restarts `tm`, leaving the words unchanged. -/
lemma step_check (ws : Fin k → List Symbol) (out : List Symbol) :
    (repeatUntilBlank i tm).step ((Tapes.words input ws out).cfg (some (.inr ()))) =
      (Tapes.words input ws out).cfg (if ws i = [] then none else some (.inl tm.q₀)) := by
  rw [step_of_state rfl]
  refine Cfg.ext ?_ ?_ ?_ ?_ ?_ <;> cases h : ws i <;>
    simp [repeatUntilBlank, combine, adaptedTr, blankTest, Cfg.workTapeSymbols, tapeOfList_zero,
      Tapes.words, Tapes.cfg, Action.apply, SignType.cast, h]

/-- One round of the loop. If `tm` transforms words satisfying `P` within `t` steps and the cells
`S`, then from `tm`'s initial state on such words `w` the loop runs in at most `t + 1` steps within
`S` to the words `w'` that `tm` leaves: the running steps of `tm`, and then reading tape `i`,
which halts the loop if `w' i` is empty and otherwise starts the next round. -/
lemma exists_round {P : (input : List Symbol) → (Fin k → List Symbol) → Prop}
    {Q : (input : List Symbol) → (Fin k → List Symbol) → (Fin k → List Symbol) →
      List Symbol → Prop} {t : ℕ} {S : Fin k → Finset ℤ}
    (h : TransformsTapes tm P Q t S) {w : Fin k → List Symbol} (out : List Symbol)
    (hP : P input w) :
    ∃ w' e, Q input w w' e ∧ (repeatUntilBlank i tm).RunsWithin
      ((Tapes.words input w out).cfg (some (.inl tm.q₀)))
      ((Tapes.words input w' (out ++ e)).cfg (if w' i = [] then none else some (.inl tm.q₀)))
      (t + 1) {c | ∀ i, c.workTapePos i ∈ S i} := by
  obtain ⟨w', e, hQ, h⟩ := h input w out hP
  -- reading tape `i` moves no head
  exact ⟨w', e, hQ, (h.mapRunning (combineLeftHom (handOver_some _)) rfl fun _ h => h).trans
    (.single (mem_stepRel_iff.mpr (step_check w' (out ++ e))) h.last_mem h.last_mem)⟩

end RepeatUntilBlank

open RepeatUntilBlank in
/-- Let `P n` be a loop invariant after `n` rounds, on the words on the tapes and the word emitted
so far. If each round `n < rounds` takes `P n` to `P (n + 1)` and leaves tape `i` non-empty, and
the round after that takes `P rounds` to `R` and empties tape `i`, then `repeatUntilBlank i tm`
takes `P 0` to `R`.

Each of the `rounds + 1` rounds takes at most `t + 1` steps, and the heads stay within the cells
of a round. -/
public theorem transformsTapes_repeatUntilBlank (i : Fin k) {tm : MultiTapeTM k Symbol State}
    {P : ℕ → (input : List Symbol) → (Fin k → List Symbol) → List Symbol → Prop}
    {R : (input : List Symbol) → (Fin k → List Symbol) → List Symbol → Prop} {rounds t : ℕ}
    {S : Fin k → Finset ℤ}
    (hround : ∀ n < rounds, ∀ emitted, TransformsTapes tm (fun input ws => P n input ws emitted)
      (fun input _ ws' e => P (n + 1) input ws' (emitted ++ e) ∧ ws' i ≠ []) t S)
    (hstop : ∀ emitted, TransformsTapes tm (fun input ws => P rounds input ws emitted)
      (fun input _ ws' e => R input ws' (emitted ++ e) ∧ ws' i = []) t S) :
    TransformsTapes (repeatUntilBlank i tm) (fun input ws => P 0 input ws [])
      (fun input _ ws' emitted => R input ws' emitted)
      ((rounds + 1) * (t + 1)) S := by
  intro input ws out hP0
  -- from `P n`, the remaining rounds end the loop
  suffices h : ∀ m n, n + m = rounds → ∀ wsn acc, P n input wsn acc → ∃ ws' e,
      R input ws' (acc ++ e) ∧ (repeatUntilBlank i tm).RunsWithin
        ((Tapes.words input wsn (out ++ acc)).cfg (some (.inl tm.q₀)))
        ((Tapes.words input ws' (out ++ acc ++ e)).cfg none) ((m + 1) * (t + 1))
        {c | ∀ i, c.workTapePos i ∈ S i} by
    obtain ⟨ws', e, hR, h⟩ := h rounds 0 (by lia) ws [] hP0
    rw [List.append_nil] at h
    exact ⟨ws', e, hR, h⟩
  intro m
  induction m with
  | zero =>
    rintro n rfl wsn acc hPn
    obtain ⟨ws', e, hQ, h⟩ := exists_round (hstop acc) (out ++ acc) hPn
    rw [ite_eq_left hQ.2] at h
    exact ⟨ws', e, hQ.1, by simpa using h⟩
  | succ m ih =>
    intro n hn wsn acc hPn
    obtain ⟨w', e, hQ, h⟩ := exists_round (hround n (by lia) acc) (out ++ acc) hPn
    rw [ite_eq_right hQ.2, List.append_assoc] at h
    obtain ⟨ws', e', hR, h'⟩ := ih (n + 1) (by lia) w' (acc ++ e) hQ.1
    exact ⟨ws', e ++ e', by simpa using hR,
      by simpa using (h.trans h').mono (by rw [Nat.succ_mul (m + 1)]; lia) subset_rfl⟩

end Turing.MultiTapeTM
