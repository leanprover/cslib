/-
Copyright (c) 2026 Aviv Bar Natan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan
-/

module

public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
public import Cslib.Foundations.Data.Fin.Tuple

/-!
# Helper tapes

A machine with `k + k` work tapes can use the last `k` as *helper tapes* of the first `k`: the head
of helper tape `i` moves together with the head of work tape `i`, so the helper tape can record
something about each cell of the work tape, for instance that its head has visited the cell.

Work tape `i` is tape `Fin.castAdd k i` and its helper tape is tape `Fin.natAdd k i`.

## Main definitions

* `Turing.Tapes.withHelpers` and `Turing.Cfg.withHelpers`: tapes, and a configuration, with a
  helper tape for each work tape.
* `Turing.Action.withHelpers`: an action that also writes on the helper tapes and moves their heads
  with the heads of the work tapes.
* `Turing.Tapes.pair` and `Turing.pairAction`: the tapes of one work tape with its helper tape, and
  an action on them.

## Main results

* `Turing.Action.apply_withHelpers`: such an action acts on such a configuration as the action acts
  on the configuration, and it writes on the helper cells under the heads.
* `Turing.Tapes.init_withHelpers`: the initial tapes with blank helper tapes are the initial tapes
  on `k + k` work tapes.
* `Turing.pairAction_apply` and `Turing.MultiTapeTM.step_pair`: the effect of a pair action, and
  the step of a machine on one work tape with its helper tape.
-/

@[expose] public section

namespace Turing

variable {k : ℕ} {Symbol State : Type*} {input : List Symbol}

/-- The tapes `d` with a helper tape for each work tape: helper tape `i` holds `helpers i` and its
head is where the head of work tape `i` is. -/
@[simps -fullyApplied]
def Tapes.withHelpers (d : Tapes k Symbol input) (helpers : Fin k → ℤ → Option Symbol) :
    Tapes (k + k) Symbol input :=
  ⟨d.inputPos, Fin.append d.workTapes helpers, Fin.append d.workTapePos d.workTapePos, d.output⟩

/-- The configuration `c` with a helper tape for each work tape. -/
@[simps! -fullyApplied]
def Cfg.withHelpers (c : Cfg k Symbol State input) (helpers : Fin k → ℤ → Option Symbol) :
    Cfg (k + k) Symbol State input :=
  (c.tapes.withHelpers helpers).cfg c.state

/-- The action `a` with helper tapes: it also performs `write i` on helper tape `i` and moves its
head as `a` moves the head of work tape `i`. -/
@[simps -fullyApplied]
def Action.withHelpers (a : Action k Symbol State) (write : Fin k → Option (Option Symbol)) :
    Action (k + k) Symbol State :=
  ⟨a.inputTape, Fin.append a.workTapes fun i => (write i, (a.workTapes i).2), a.output, a.state⟩

variable {c : Cfg k Symbol State input} {helpers : Fin k → ℤ → Option Symbol}

/-- The input symbol does not depend on the helper tapes. -/
@[simp]
lemma Cfg.inputSymbol_withHelpers : (c.withHelpers helpers).inputSymbol = c.inputSymbol :=
  rfl

/-- The heads read the symbols of `c` on the work tapes, and on each helper tape the cell under the
head of its work tape. -/
lemma Cfg.workTapeSymbols_withHelpers : (c.withHelpers helpers).workTapeSymbols =
    Fin.append c.workTapeSymbols fun i => helpers i (c.workTapePos i) := by
  funext l
  cases l using Fin.addCases <;> simp [Cfg.workTapeSymbols]

/-- The initial tapes with blank helper tapes are the initial tapes on `k + k` work tapes. -/
lemma Tapes.init_withHelpers (k : ℕ) (input : List Symbol) :
    (Tapes.init k input).withHelpers (fun _ _ => none) = Tapes.init (k + k) input := by
  refine Tapes.ext rfl ?_ ?_ rfl <;> funext l <;> cases l using Fin.addCases <;> simp

/-- An action with helper tapes acts on a configuration with helper tapes as the action acts on the
configuration, and it writes on the helper cells under the heads. -/
lemma Action.apply_withHelpers (a : Action k Symbol State) (write : Fin k → Option (Option Symbol))
    (c : Cfg k Symbol State input) (helpers : Fin k → ℤ → Option Symbol) :
    (a.withHelpers write).apply (c.withHelpers helpers) = (a.apply c).withHelpers fun i =>
      (write i).elim (helpers i) (Function.update (helpers i) (c.workTapePos i)) := by
  refine Cfg.ext rfl rfl ?_ ?_ rfl <;> funext l <;> cases l using Fin.addCases with
  | left i => simp [Action.apply]
  | right i => cases h : write i <;> simp [Action.apply, h]

/-! ### One work tape with its helper tape -/

section Pair

variable {q q' : Option State} {ip : Fin (input.length + 2)} {tape helper : ℤ → Option Symbol}
  {x : ℤ} {out : List Symbol}

/-- The tapes of one work tape with its helper tape: they hold `tape` and `helper`, both heads are
on cell `x`, the input head is at `ip` and the output is `out`. -/
def Tapes.pair (ip : Fin (input.length + 2)) (tape helper : ℤ → Option Symbol) (x : ℤ)
    (out : List Symbol) : Tapes (1 + 1) Symbol input :=
  Tapes.withHelpers ⟨ip, fun _ => tape, fun _ => x, out⟩ fun _ => helper

/-- The action on one work tape with its helper tape that writes `w` and `h` on the two cells under
the heads, moves both heads by `d` and goes to state `q`. It leaves the input head and the output
as they are. -/
def pairAction (w h : Option (Option Symbol)) (d : SignType) (q : Option State) :
    Action (1 + 1) Symbol State :=
  Action.withHelpers ⟨0, fun _ => (w, d), none, q⟩ fun _ => h

/-- The heads of a pair read cell `x` of the work tape and of the helper tape. -/
@[simp]
lemma workTapeSymbols_pair : ((Tapes.pair ip tape helper x out).cfg q).workTapeSymbols =
    Fin.append (fun _ => tape x) fun _ => helper x :=
  Cfg.workTapeSymbols_withHelpers (c := ⟨q, ip, fun _ => tape, fun _ => x, out⟩)
    (helpers := fun _ => helper)

/-- Both heads of a pair are on cell `x`. -/
@[simp]
lemma Tapes.pair_workTapePos (j : Fin (1 + 1)) :
    (Tapes.pair ip tape helper x out).workTapePos j = x := by
  simp [Tapes.pair]

/-- A pair action writes on the two cells under the heads and moves both heads. -/
@[simp]
lemma pairAction_apply {w h : Option (Option Symbol)} {d : SignType} :
    (pairAction w h d q').apply ((Tapes.pair ip tape helper x out).cfg q) =
      (Tapes.pair ip (w.elim tape (Function.update tape x))
        (h.elim helper (Function.update helper x)) (x + d) out).cfg q' := by
  refine (Action.apply_withHelpers _ _ ⟨q, ip, fun _ => tape, fun _ => x, out⟩
    fun _ => helper).trans ?_
  refine Cfg.ext rfl ?_ ?_ ?_ ?_ <;> cases w <;> simp [Action.apply, Tapes.pair]

/-- On one work tape with its helper tape, a machine steps by applying the action that its
transition function gives for the symbols on cell `x` of the two tapes. -/
@[simp]
theorem MultiTapeTM.step_pair (tm : MultiTapeTM (1 + 1) Symbol State) (q : State) :
    tm.step ((Tapes.pair ip tape helper x out).cfg (some q)) =
      (tm.tr q ((Tapes.pair ip tape helper x out).cfg (some q)).inputSymbol
        (Fin.append (fun _ => tape x) fun _ => helper x)).apply
        ((Tapes.pair ip tape helper x out).cfg (some q)) := by
  rw [MultiTapeTM.step_of_state rfl, workTapeSymbols_pair]

end Pair

end Turing
