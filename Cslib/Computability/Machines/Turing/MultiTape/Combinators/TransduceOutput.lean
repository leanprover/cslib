/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module

public import Cslib.Computability.Automata.DA.Transducer
public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Set.Finite.List

/-!
# Transducing the output of a machine

Composing a Turing machine with a subsequential transducer:
`tm.transduceOutput tr n` behaves like `tm`, but pipes its output through the subsequential
transducer `tr`. Each step of `tm` is performed together with emitting the first symbol of the
word that `tr` emits on the output of this step; the rest of the word is emitted one symbol per
step, with the tape heads standing still. The word still to be emitted is stored in the
state, and has to have a length of at most `n`: longer words are truncated. On the step where `tm`
halts, the final output of `tr` is output (symbol by symbol), and the machine halts with its last
symbol. A step of `tm` thus takes at most `max 1 m` steps, where `m` bounds the words emitted on
transitions, and the final output adds its length. If `l` bounds the final output, the capacity
`n = m + l` suffices.

## Main definitions

* `Turing.MultiTapeTM.transduceOutput`: the machine with transduced output.

## Main results

* `Turing.MultiTapeTM.ComputesInTimeAndSpace.transduceOutput`: if `tm` outputs `out` in time `t`
  and space `s`, and the words emitted by `tr` on transitions and at the end have length at most
  `m` and `l`, then `tm.transduceOutput tr (m + l)` outputs `tr.eval out` in time
  `max 1 m * t + l` and space `s`.
* `Turing.MultiTapeTM.ComputableInTimeAndSpace.transduceOutput`: the same bound for computable
  functions.
* `Turing.MultiTapeTM.ComputableInTimeAndSpace.transduceOutput_length`: an alternative bound
  that adds the new output length to the original running time.
* `Turing.MultiTapeTM.ComputableInTimeAndSpace.transduceOutput_add`: if each transition emits at
  most one symbol, only the final output adds to the time bound.
-/

public section

namespace Turing.MultiTapeTM

open Cslib.Automata

variable {k : ℕ} {Symbol State StateT : Type*} {input : List Symbol}

/-- The output of `tr` on `w` from state `q`, including the final output if and only if
`halted` holds. -/
def TransduceOutput.transduced (tr : SubsequentialTransducer StateT Symbol Symbol) :
    (halted : Bool) → StateT → List Symbol → List Symbol
  | true, q, w => tr.evalFrom q w
  | false, q, w => tr.toSequentialTransducer.evalFrom q w

attribute [simp] TransduceOutput.transduced.eq_1 TransduceOutput.transduced.eq_2

/-- A non-halting state of `tm.transduceOutput tr n`. -/
structure TransduceOutput.Control (State StateT Symbol : Type*) (n : ℕ) where
  /-- The state of `tm`, or `none` once `tm` has halted. -/
  tmState : Option State
  /-- The state of `tr`. -/
  trState : StateT
  /-- The word still to be emitted. -/
  pending : List Symbol
  length_pending_le : pending.length ≤ n

instance [Finite State] [Finite StateT] [Finite Symbol] {n : ℕ} :
    Finite (TransduceOutput.Control State StateT Symbol n) :=
  have := (List.finite_length_le Symbol n).to_subtype
  Finite.of_injective (fun c => (c.tmState, c.trState,
    (⟨c.pending, c.length_pending_le⟩ : {w : List Symbol // w.length ≤ n})))
    fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by simp_all

/-- The state of `tm.transduceOutput tr n` in which `w` is still to be emitted, where `s` is the
state of `tm` and `qT` the state of `tr`. If `tm` has halted and nothing is left to emit, this is
the halting state `none`. -/
def TransduceOutput.nextState {n : ℕ} (s : Option State) (qT : StateT) (w : List Symbol)
    (hw : w.length ≤ n) : Option (TransduceOutput.Control State StateT Symbol n) :=
  if s.isNone && w.isEmpty then none else some ⟨s, qT, w, hw⟩

open TransduceOutput in
/-- The machine that behaves like `tm`, but pipes its output through the subsequential
transducer `tr`. Its state `Control` consists of the state `tmState` of `tm` (`none` once `tm`
has halted), the state `trState` of `tr`, and the word `pending` still to be emitted, of length
at most `n`. If this word is nonempty, the machine emits its first symbol. Otherwise, it performs
the step of `tm`, computes the word that `tr` emits on the output of this step (including the
final output if `tm` halts), emits its first symbol and stores the rest. The machine halts as
soon as `tm` has halted and everything is emitted.

A word of length more than `n` is truncated to its first `n` symbols. The machine thus outputs
what `tr` emits only if `n` bounds the lengths of all these words. -/
noncomputable def transduceOutput (tm : MultiTapeTM k Symbol State)
    (tr : SubsequentialTransducer StateT Symbol Symbol) (n : ℕ) :
    MultiTapeTM k Symbol (Control State StateT Symbol n) :=
  ofTr ⟨some tm.q₀, tr.start, [], by simp⟩ fun st inp work =>
    match st with
    | ⟨s, qT, b :: w, hw⟩ => ⟨0, fun _ => (none, 0), some b, nextState s qT w (by grind)⟩
    -- This state is unreachable: `nextState` halts instead.
    | ⟨none, _, [], _⟩ => ⟨0, fun _ => (none, 0), none, none⟩
    | ⟨some q, qT, [], _⟩ =>
      let a := tm.tr q inp work
      let w := (transduced tr a.state.isNone qT a.output.toList).take n
      ⟨a.inputTape, a.workTapes, w.head?,
        nextState a.state (tr.mtr qT a.output.toList) w.tail (by grind)⟩

namespace TransduceOutput

variable (tr : SubsequentialTransducer StateT Symbol Symbol) {n : ℕ}
  {tm : MultiTapeTM k Symbol State}

/-- The word that `tr` emits on the output of a step of `tm` is short. -/
private lemma length_transduced_le {m l : ℕ} (hemit : ∀ q b, (tr.emit q b).length ≤ m)
    (hfinal : ∀ q, (tr.finalOut q).length ≤ l) (halted : Bool) (q : StateT) (b : Option Symbol) :
    (transduced tr halted q b.toList).length ≤ m + if halted then l else 0 := by
  rcases b <;> cases halted <;> simp <;> grind

private lemma transduced_append (halted : Bool) (q : StateT) (x y : List Symbol) :
    transduced tr halted q (x ++ y) =
      tr.toSequentialTransducer.evalFrom q x ++ transduced tr halted (tr.mtr q x) y := by
  cases halted <;> apply SubsequentialTransducer.evalFrom_append

/-- The configuration of `tm.transduceOutput tr n` with nothing to emit that simulates the
configuration `c` of `tm`. It is halted if `c` is. -/
private def cfg (c : Cfg k Symbol State input) :
    Cfg k Symbol (Control State StateT Symbol n) input :=
  ⟨nextState c.state (tr.mtr tr.start c.output) [] (by simp), c.inputPos, c.workTapes,
    c.workTapePos, transduced tr c.state.isNone tr.start c.output⟩

section Steps

variable {e : Cfg k Symbol (Control State StateT Symbol n) input}

/-- With a nonempty pending word, the machine emits its first symbol. -/
private lemma step_of_pending {s : Option State} {qT : StateT} {b : Symbol} {w : List Symbol}
    {hw : (b :: w).length ≤ n} (he : e.state = nextState s qT (b :: w) hw) :
    (tm.transduceOutput tr n).step e =
      { e with state := nextState s qT w (by grind), output := e.output ++ [b] } := by
  rw [step_of_state (q := ⟨s, qT, b :: w, hw⟩) (he.trans (by simp [nextState])), transduceOutput,
    tr_ofTr]
  ext <;> simp [Action.apply]

/-- With nothing pending, the machine performs the step `a` of `tm`, emits the first symbol of
the word `w` that `tr` emits on the output of `a`, and stores the rest. -/
private lemma step_of_running {q : State} {qT : StateT} {h0 : [].length ≤ n}
    (he : e.state = some ⟨some q, qT, [], h0⟩) {a : Action k Symbol State}
    (ha : tm.tr q e.inputSymbol e.workTapeSymbols = a) {w : List Symbol}
    (hw : transduced tr a.state.isNone qT a.output.toList = w) (hn : w.length ≤ n) :
    (tm.transduceOutput tr n).step e =
      Action.apply ⟨a.inputTape, a.workTapes, w.head?,
        nextState a.state (tr.mtr qT a.output.toList) w.tail (by grind)⟩ e := by
  rw [step_of_state he, transduceOutput, tr_ofTr]
  ext <;> simp [Action.apply, ha, hw, List.take_of_length_le hn]

/-- Emitting the pending word `w` takes `w.length` steps: after `i` of them, its first `i`
symbols are emitted, and nothing else has changed. -/
private lemma runFrom_of_pending {s : Option State} {qT : StateT} {w : List Symbol}
    {hw : w.length ≤ n} (he : e.state = nextState s qT w hw) {i : ℕ} (hi : i ≤ w.length) :
    (tm.transduceOutput tr n).runFrom e i =
      { e with state := nextState s qT (w.drop i) (by grind), output := e.output ++ w.take i } := by
  induction i generalizing e w with
  | zero => simp [runFrom, ← he]
  | succ i ih =>
    obtain ⟨b, w, rfl⟩ := List.exists_cons_of_length_pos (Nat.zero_lt_of_lt hi)
    have hs := step_of_pending tr (tm := tm) he
    rw [runFrom, Function.iterate_succ_apply, ← runFrom, ih (by rw [hs]) (by simpa using hi), hs]
    simp

end Steps

/-- A step of `tm` is simulated by a run path of at most `max 1 m` steps, plus `l` steps if `tm`
halts. It also takes at most one step plus the number of symbols added to the output.
Its work heads are those of `c` or of the successor of `c`. -/
private lemma exists_runPath_step {m l : ℕ} (hemit : ∀ q b, (tr.emit q b).length ≤ m)
    (hfinal : ∀ q, (tr.finalOut q).length ≤ l) {c : Cfg k Symbol State input} (hc : ¬c.Halted) :
    ∃ p : (tm.transduceOutput tr (m + l)).RunPath input, p.head = cfg tr c ∧
      p.last = cfg tr (tm.step c) ∧ p.length ≤ max 1 m + (if (tm.step c).Halted then l else 0) ∧
      p.length + (cfg (n := m + l) tr c).output.length ≤
        1 + (cfg (n := m + l) tr (tm.step c)).output.length ∧
      ∀ e ∈ p, e.workTapePos = c.workTapePos ∨ e.workTapePos = (tm.step c).workTapePos := by
  obtain ⟨_ | q, pos, tapes, heads, out⟩ := c
  · exact absurd rfl hc
  set c : Cfg k Symbol State input := ⟨some q, pos, tapes, heads, out⟩
  set a := tm.tr q c.inputSymbol c.workTapeSymbols
  set w := transduced tr a.state.isNone (tr.mtr tr.start out) a.output.toList
  have hw : w.length ≤ _ :=
    length_transduced_le tr hemit hfinal a.state.isNone (tr.mtr tr.start out) a.output
  have hs := step_of_running tr (tm := tm) (n := m + l) (e := cfg tr c) (a := a) (w := w) rfl rfl
    rfl (hw.trans (by split <;> lia))
  let next := (tm.transduceOutput tr (m + l)).step (cfg tr c)
  have hrun (i : ℕ) (hi : i ≤ w.tail.length) :
      (tm.transduceOutput tr (m + l)).runFrom (cfg tr c) (i + 1) =
        { next with
          state := nextState a.state (tr.mtr (tr.mtr tr.start out) a.output.toList)
            (w.tail.drop i) (by grind)
          output := next.output ++ w.tail.take i } := by
    rw [runFrom, Function.iterate_succ_apply, ← runFrom,
      runFrom_of_pending tr (by rw [hs]; rfl) hi]
  have hout : (cfg (n := m + l) tr (a.apply c)).output =
      (cfg (n := m + l) tr c).output ++ w := by
    simp [cfg, c, Action.apply, transduced_append, w]
  rw [show tm.step c = a.apply c from step_of_state rfl]
  refine ⟨.ofDeterministic _ (cfg tr c) (w.tail.length + 1), rfl, ?_, ?_, ?_, ?_⟩
  · change (tm.transduceOutput tr (m + l)).runFrom (cfg tr c) (w.tail.length + 1) = _
    rw [hrun _ le_rfl]
    dsimp only [next]
    rw [hs]
    simp only [List.drop_length, List.take_length]
    ext <;> simp [cfg, nextState, Action.apply, transduced_append, Cslib.FLTS.mtr_append_eq,
      ← List.take_one, ← List.drop_one, w, c]
  · change _ + 1 ≤ _
    simp only [List.length_tail, Cfg.Halted, Action.apply_state, ← Option.isNone_iff_eq_none]
    lia
  · change w.tail.length + 1 + _ ≤ 1 + _
    rw [hout, List.length_append, List.length_tail]
    omega
  · rintro _ ⟨⟨_ | i, hi⟩, rfl⟩
    · exact .inl rfl
    · refine .inr ?_
      change ((tm.transduceOutput tr (m + l)).runFrom (cfg tr c) (i + 1)).workTapePos = _
      change i + 1 < w.tail.length + 1 + 1 at hi
      rw [hrun i (by omega)]
      dsimp only [next]
      rw [hs]
      rfl

/-- A source run path is simulated with the same work-head positions, paying at most
`max 1 m` steps per source step plus `l` final steps. The number of output symbols added
also bounds the overhead. -/
private lemma exists_runPath {m l : ℕ} (hemit : ∀ q b, (tr.emit q b).length ≤ m)
    (hfinal : ∀ q, (tr.finalOut q).length ≤ l) (p : tm.RunPath input) :
    ∃ q : (tm.transduceOutput tr (m + l)).RunPath input, q.head = cfg tr p.head ∧
      q.last = cfg tr p.last ∧ q.length ≤ max 1 m * p.length + (if p.last.Halted then l else 0) ∧
      q.length + (cfg (n := m + l) tr p.head).output.length ≤
        p.length + (cfg (n := m + l) tr p.last).output.length ∧
      ∀ e ∈ q, ∃ d ∈ p, e.workTapePos = d.workTapePos := by
  induction p using RelSeries.inductionOn' with
  | singleton c =>
    exact ⟨.singleton _ (cfg tr c), rfl, rfl, by simp, by simp,
      fun _ ⟨_, h⟩ => ⟨c, ⟨0, rfl⟩, h ▸ rfl⟩⟩
  | snoc p c hc ih =>
    obtain ⟨q, hh, hl, hlen, hout, hmem⟩ := ih
    by_cases hhalt : p.last.Halted
    · have hlast : c = p.last := (MultiTapeNTM.step_of_halt hhalt).mp hc
      subst c
      refine ⟨q, by simpa using hh, by simpa using hl, ?_, ?_, ?_⟩
      · simp only [RelSeries.snoc_length, RelSeries.last_snoc, Nat.mul_succ]
        omega
      · simp only [RelSeries.head_snoc, RelSeries.last_snoc, RelSeries.snoc_length]
        omega
      · intro e he
        obtain ⟨d, hd, heq⟩ := hmem e he
        exact ⟨d, RelSeries.mem_snoc.mpr (.inl hd), heq⟩
    · obtain ⟨r, hrhead, hrlast, hrlen, hrout, hrmem⟩ := exists_runPath_step tr hemit hfinal hhalt
      rw [step_iff.mp hc] at hrlast hrlen hrout hrmem
      simp only [hhalt, ↓reduceIte] at hlen
      refine ⟨q.smash r (hl.trans hrhead.symm), by simp [hh], by simp [hrlast], ?_, ?_, ?_⟩
      · simp [Nat.mul_succ]; omega
      · simp; omega
      intro e he
      rcases RelSeries.mem_or_mem_of_mem_smash he with he | he
      · obtain ⟨d, hd, heq⟩ := hmem e he
        exact ⟨d, RelSeries.mem_snoc.mpr (.inl hd), heq⟩
      · exact (hrmem e he).elim
          (⟨p.last, RelSeries.mem_snoc.mpr (.inl p.last_mem), ·⟩)
          (⟨c, RelSeries.mem_snoc.mpr (.inr rfl), ·⟩)

end TransduceOutput

section MachineBounds

variable {tm : MultiTapeTM k Symbol State}

open TransduceOutput in
/-- If `tm` outputs `out` in time `t` and space `s`, and the words emitted by `tr` on its
transitions and at the end have length at most `m` and `l`, then `tm.transduceOutput tr (m + l)`
outputs `tr.eval out` in space `s`. Its time is bounded both by `max 1 m * t + l` and by
`t + (tr.eval out).length`. -/
private theorem ComputesInTimeAndSpace.transduceOutput_min
    (tr : SubsequentialTransducer StateT Symbol Symbol) {m l : ℕ}
    (hemit : ∀ q b, (tr.emit q b).length ≤ m) (hfinal : ∀ q, (tr.finalOut q).length ≤ l)
    {out : List Symbol} {t s : ℕ} (h : tm.ComputesInTimeAndSpace input out t s) :
    (tm.transduceOutput tr (m + l)).ComputesInTimeAndSpace input (tr.eval out)
      (min (max 1 m * t + l) (t + (tr.eval out).length)) s := by
  obtain ⟨p, hh, halt, rfl, ht, hs⟩ := computesInTimeAndSpace_iff_exists_runPath.mp h
  obtain ⟨q, hqh, hql, hlen, hout, hmem⟩ := exists_runPath tr hemit hfinal p
  simp only [eq_true halt, ↓reduceIte] at hlen
  refine computesInTimeAndSpace_iff_exists_runPath.mpr ⟨q, by rw [hqh, hh]; rfl,
    by rw [hql]; simp [cfg, nextState, halt], by rw [hql]; simp [cfg, halt],
    le_min (hlen.trans (by grw [ht])) ?_, ?_⟩
  · have hlast : (cfg (n := m + l) tr p.last).output = tr.eval p.last.output := by simp [cfg, halt]
    rw [hlast] at hout
    omega
  · refine (MultiTapeNTM.RunPath.space_le_sum_card _ (S := p.visitedByTapeHead)
      fun e he l => ?_).trans hs
    obtain ⟨d, hd, h⟩ := hmem e he
    exact p.mem_visitedByTapeHead.mpr ⟨d, hd, (congrFun h l).symm⟩

/-- If the words emitted by the transducer on transitions and at the end have length at most
`m` and `l`, transducing the output takes time `max 1 m * t + l` and preserves the space bound. -/
theorem ComputesInTimeAndSpace.transduceOutput
    (tr : SubsequentialTransducer StateT Symbol Symbol) {m l : ℕ}
    (hemit : ∀ q b, (tr.emit q b).length ≤ m) (hfinal : ∀ q, (tr.finalOut q).length ≤ l)
    {out : List Symbol} {t s : ℕ} (h : tm.ComputesInTimeAndSpace input out t s) :
    (tm.transduceOutput tr (m + l)).ComputesInTimeAndSpace input (tr.eval out)
      (max 1 m * t + l) s :=
  (h.transduceOutput_min tr hemit hfinal).mono (min_le_left ..) le_rfl

end MachineBounds

section ComputableBounds

variable {α β γ : Type*} {f : α → β} {f' : α → γ}
  {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} {encOut' : γ ↪ List Bool} {t s : α → ℕ}

/-- If `f` is computable in time `t` and space `s` with output encoding `encOut`, and the finite
subsequential transducer `tr` translates `encOut (f a)` to `encOut' (f' a)`, then `f'` is
computable in time `max 1 m * t + l` and space `s` with output encoding `encOut'`, where `m` and
`l` bound the lengths of the words emitted by `tr` on its transitions and at the end. -/
theorem ComputableInTimeAndSpace.transduceOutput
    {StateT : Type} [Finite StateT] (tr : SubsequentialTransducer StateT Bool Bool) {m l : ℕ}
    (hemit : ∀ q b, (tr.emit q b).length ≤ m) (hfinal : ∀ q, (tr.finalOut q).length ≤ l)
    (henc : ∀ a, tr.eval (encOut (f a)) = encOut' (f' a))
    (h : ComputableInTimeAndSpace f encIn encOut t s) :
    ComputableInTimeAndSpace f' encIn encOut' (fun a => max 1 m * t a + l) s := by
  obtain ⟨k, State, _, tm, htm⟩ := h
  exact ⟨k, _, inferInstance, tm.transduceOutput tr (m + l),
    fun a => henc a ▸ (htm a).transduceOutput tr hemit hfinal⟩

/-- Transducing the output of a computable function takes at most its running time plus the
length of the new output, in the same space. -/
theorem ComputableInTimeAndSpace.transduceOutput_length
    (h : ComputableInTimeAndSpace f encIn encOut t s)
    {StateT : Type} [Finite StateT] (tr : SubsequentialTransducer StateT Bool Bool)
    (henc : ∀ a, tr.eval (encOut (f a)) = encOut' (f' a)) :
    ComputableInTimeAndSpace f' encIn encOut' (fun a => t a + (encOut' (f' a)).length) s := by
  obtain ⟨k, State, _, tm, htm⟩ := h
  obtain ⟨m, hm⟩ := tr.exists_outputBoundedBy_of_finite
  refine ⟨k, _, inferInstance, tm.transduceOutput tr (m + m), fun a => ?_⟩
  have ha := (htm a).transduceOutput_min tr (fun q b => hm q (some b)) (fun q => hm q none)
  rw [henc a] at ha
  exact ha.mono (min_le_right ..) le_rfl

/-- If each transition emits at most one symbol, only the final output adds to the time bound. -/
theorem ComputableInTimeAndSpace.transduceOutput_add
    (h : ComputableInTimeAndSpace f encIn encOut t s)
    {StateT : Type} [Finite StateT] (tr : SubsequentialTransducer StateT Bool Bool) {l : ℕ}
    (hemit : ∀ q b, (tr.emit q b).length ≤ 1) (hfinal : ∀ q, (tr.finalOut q).length ≤ l)
    (henc : ∀ a, tr.eval (encOut (f a)) = encOut' (f' a)) :
    ComputableInTimeAndSpace f' encIn encOut' (fun a => t a + l) s := by
  simpa only [Nat.max_self, Nat.one_mul] using h.transduceOutput tr hemit hfinal henc

end ComputableBounds

end Turing.MultiTapeTM
