/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module

public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.RewindInput

import Cslib.Computability.Machines.Turing.MultiTape.Combinators.AlmostConstant
import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.Sequential
import Cslib.Foundations.Data.Fin.Tuple
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sigma
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Data.List.Infix
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range

/-!
# Finite dependent branching on the same input

This module gives time and space bounds for functions defined by case analysis on a
computable tag `tag : α → ι` with finitely many possible values. Each branch works on the
original input and needs to be correct only on inputs that select it.

## Main results

* `Turing.MultiTapeTM.ComputableInTimeAndSpace.matchOn`: case analysis on a computable finite
  tag is computable in time `2 * t + t' + 2` and space `s + s' + k`. Here `(t, s)` bound the
  tag, `(t', s')` bound the selected branch, and `k` is a constant.
* `Turing.MultiTapeTM.ComputableInTimeAndSpace.dite`,
  `Turing.MultiTapeTM.ComputableInTimeAndSpace.ite`: the Boolean special cases, with the same
  bounds.
* `Turing.MultiTapeTM.ComputableInTimeAndSpace.ite_of_forall`: `ite` with both branches
  computable on all of `α`.
* `Turing.MultiTapeTM.ComputableInTimeAndSpace.restrict`: computability is preserved by
  restriction to a subtype.

-/

namespace Turing.MultiTapeTM

open MultiTapeNTM

namespace Match

variable {ι : Type} [Fintype ι]

noncomputable section

/-!
### Recognising the tag in finite control

The combined machine does not write the tag machine's output to a tape. It feeds the output
into finite control instead. The output can be arbitrarily long, but only the finitely many
tag codes `enc i` matter. So the machine stores the output only while it is a prefix of some
tag code (an element of `encPrefixes enc Finset.univ`), and stores `none` once it is not. That
decision is final: appending more bits never turns a non-prefix back into a prefix
(`prefix_mem_encPrefixes`). When the tag machine halts, `decode` checks whether the stored word is
exactly a tag code. The check waits until then, so one tag code may be a prefix of another.
-/

section Prefixes

variable (enc : ι ↪ List Bool)

/-- The tag machine's output so far, if it is a prefix of some tag code, and `none` otherwise. -/
private abbrev Matcher := Option (encPrefixes enc Finset.univ)

open scoped Classical in
private def matchPrefix (word : List Bool) : Matcher enc :=
  if h : word ∈ encPrefixes enc Finset.univ then some ⟨word, h⟩ else none

private theorem matchPrefix_append (word bits : List Bool) :
    matchPrefix enc (word ++ bits) =
      (matchPrefix enc word).bind (fun w => matchPrefix enc (w.val ++ bits)) := by
  by_cases h : word ∈ encPrefixes enc Finset.univ
  · simp [matchPrefix, h]
  · have h' : word ++ bits ∉ encPrefixes enc Finset.univ :=
      fun h' => h (prefix_mem_encPrefixes h' (List.prefix_append _ _))
    simp [matchPrefix, h, h']

variable {enc} in
private def decode (state : Matcher enc) : Option ι :=
  state.bind fun w => Function.partialInv enc w.val

private theorem decode_matchPrefix (i : ι) :
    decode (matchPrefix enc (enc i)) = some i := by
  have h : enc i ∈ encPrefixes enc Finset.univ :=
    mem_encPrefixes (Finset.mem_univ i) List.prefix_rfl
  simp [decode, matchPrefix, h, Function.partialInv_left enc.injective]

end Prefixes

variable {k : ℕ} {Cond : Type*} {Branch : ι → Type*}

private abbrev State (enc : ι ↪ List Bool) (Cond : Type*) (Branch : ι → Type*) :=
  (Cond × Matcher enc) ⊕ Σ b, Branch b

section Dispatch

variable {enc : ι ↪ List Bool}
  (test : MultiTapeTM k Bool Cond) (branch : ∀ b, MultiTapeTM k Bool (Branch b))

private def branchState (b : ι) : Branch b → State enc Cond Branch :=
  fun q => .inr ⟨b, q⟩

private def testState (q : Option Cond) (m : Matcher enc) : Option (State enc Cond Branch) :=
  match q with
  | some q' => some (.inl (q', m))
  | none => (decode m).map fun i => branchState i (branch i).q₀

private def testCfg {input : List Bool} (c : Cfg k Bool Cond input) :
    Cfg k Bool (State enc Cond Branch) input :=
  ⟨testState branch c.state (matchPrefix enc c.output),
    c.inputPos, c.workTapes, c.workTapePos, []⟩

variable (enc)

/-- Run the condition with its output redirected into the matcher, then dispatch to a branch. -/
private def dispatch : MultiTapeTM k Bool (State enc Cond Branch) :=
  ofTr (.inl (test.q₀, matchPrefix enc [])) fun q inp work =>
    match q with
    | .inl (q, m) =>
      let a := test.tr q inp work
      ⟨a.inputTape, a.workTapes, none, testState branch a.state
        (m.bind fun w => matchPrefix enc (w.val ++ a.output.toList))⟩
    | .inr ⟨b, q⟩ => (branch b).adaptedTr (.mapState (Option.map (branchState b))) q inp work

private def testHom {input : List Bool} :
    (test.runningStepRel input).Hom ((dispatch enc test branch).stepRel input) where
  toFun := testCfg branch
  map_rel' := by
    intro c c' h
    change ¬c.Halted ∧ test.Step c c' at h
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp h.1
    have hc' := (step_iff.mp h.2).symm.trans (test.step_of_state hq)
    change (dispatch enc test branch).Step (testCfg branch c) (testCfg branch c')
    have hstate : (testCfg (enc := enc) branch c).state =
        some (.inl (q, matchPrefix enc c.output)) := by simp [testCfg, testState, hq]
    rw [step_iff, step_of_state hstate, hc']
    simp only [dispatch, tr_ofTr]
    refine Cfg.ext ?_ rfl rfl rfl rfl
    let a := test.tr q c.inputSymbol c.workTapeSymbols
    change _ = testState branch a.state (matchPrefix enc (a.apply c).output)
    rw [Action.apply_output, matchPrefix_append]
    rfl

@[simps! apply]
private def branchHom (b : ι) {input : List Bool} :
    ((branch b).stepRel input).Hom ((dispatch enc test branch).stepRel input) :=
  have hf : (dispatch enc test branch).Follows (branch b) (branchState b)
      (.mapState (Option.map (branchState b))) :=
    fun _ _ _ h => tr_iff.mp h ▸ rfl
  hf.stepHom (Cfg.mapState (Option.map (branchState b))) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl)

end Dispatch

variable {kc m : ℕ} {kb : ι → ℕ} (hkb : ∀ b, kb b ≤ m)

/-- The branches share the last group of tapes since at most one branch runs. -/
private def branchTapes (b : ι) : Fin (kb b) ↪ Fin (kc + m) :=
  (Fin.castLEEmb (hkb b)).trans (Fin.natAddEmb kc)

/-- Branch `b` preceded by rewinding the input head, which the tag computation may have moved.
The branch runs on its own group of tapes (see `branchTapes`), so it starts on blank work tapes
and leaves the tag machine's tapes untouched. -/
private abbrev rewound (branch : ∀ b, MultiTapeTM (kb b) Bool (Branch b))
    (b : ι) : MultiTapeTM (kc + m) Bool (RewindState ⊕ Branch b) :=
  ((rewindInput Bool).extendTapes (noTapes (kc + m))).seq
    ((branch b).extendTapes (branchTapes hkb b))

private theorem computes_dispatch {enc : ι ↪ List Bool} {input output : List Bool} {b : ι}
    {test : MultiTapeTM kc Bool Cond} {branch : ∀ b, MultiTapeTM (kb b) Bool (Branch b)}
    {t₁ s₁ t₂ s₂ : ℕ}
    (htest : test.ComputesInTimeAndSpace input (enc b) t₁ s₁)
    (hbranch : (branch b).ComputesInTimeAndSpace input output t₂ s₂) :
    ComputesInTimeAndSpace
      (dispatch enc (test.extendTapes (Fin.castAddEmb m)) (rewound hkb branch))
      input output (2 * t₁ + t₂ + 2) (s₁ + s₂ + 3 * (kc + m)) := by
  obtain ⟨p, hp, hhalt, hout, htime, hspace⟩ :=
    computesInTimeAndSpace_iff_exists_runPath.mp htest
  obtain ⟨q, hq, hhalt', hout', htime', hspace'⟩ :=
    computesInTimeAndSpace_iff_exists_runPath.mp hbranch
  let e := Fin.castAddEmb (n := kc) m
  let e' := branchTapes (kc := kc) hkb b
  let test' := test.extendTapes e
  let branch' := rewound (kc := kc) hkb branch
  obtain ⟨p', hp', hlast, htime₁, hspace₁⟩ :=
    exists_runPath_extendTapes e hp [] (tapes := fun _ _ => none) (heads := fun _ => 0)
      (fun _ => rfl) (fun _ => rfl)
  let c := p'.last
  have hc : c = embed e p.last (fun _ _ => none) (fun _ => 0) := by
    simpa [c, Cfg.prependOutput] using hlast
  have hdisjoint (j : Fin (kb b)) : e' j ∉ Set.range e := by
    rintro ⟨i, hi⟩
    exact Fin.castAdd_ne_natAdd i (Fin.castLE (hkb b) j) hi
  -- Start the selected branch with empty output, leaving the condition's work tapes as they are.
  obtain ⟨q', hq', hlast', htime₂, hspace₂⟩ :=
    exists_runPath_extendTapes e' hq [] (tapes := c.workTapes) (heads := c.workTapePos)
      (fun j => by rw [hc, embed_workTapes_of_notMem_range _ _ _ _ (hdisjoint j)])
      (fun j => by rw [hc, embed_workTapePos_of_notMem_range _ _ _ _ (hdisjoint j)])
  -- The rewinder must also start with empty output.
  let start := { c with output := [] }
  obtain ⟨rewind, hrewind, hrewindLast, hrewindTime, hrewindSpace⟩ :=
    exists_runPath_rewindInput start
  obtain ⟨branchRun, hbranchHead, hbranchLast, hbranchTime, hbranchSpace, -⟩ :=
    exists_runPath_seq (p₀ := rewind) (p₁ := q') (by rw [hrewindLast])
      (by rw [hq', hrewindLast]; rfl)
  have hstate : c.state = none := by simpa [hc, Cfg.Halted] using hhalt
  have hmatch : decode (matchPrefix enc c.output) = some b := by
    rw [hc, embed_output, hout, decode_matchPrefix]
  obtain ⟨run, hhead, hlastRun, ht, hs, -⟩ := exists_runPath_map_smash
    (testHom enc test' branch') (branchHom enc test' branch' b)
    (fun _ => rfl) (fun _ => rfl) (p₀ := p') (p₁ := branchRun) hstate (by
      rw [hbranchHead, hrewind]
      refine Cfg.ext ?_ rfl rfl rfl rfl
      change testState branch' c.state (matchPrefix enc c.output) =
        some (branchState b (branch' b).q₀)
      rw [hstate, testState, hmatch]
      rfl)
  have hpos : c.inputPos.val ≤ 1 + p'.length := by
    simpa [hp'] using test'.inputPos_last_runPath_le p'
  change rewind.length = c.inputPos.val - 1 + 2 at hrewindTime
  rw [hbranchLast, hlast'] at hlastRun
  apply computesInTimeAndSpace_iff_exists_runPath.mpr
  refine ⟨run, by rw [hhead, hp']; rfl, ?_, by rw [hlastRun]; exact hout', by omega, by omega⟩
  simpa [hlastRun, Cfg.Halted] using hhalt'

end

end Match

variable {α β : Type*} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}

/-- Branch on a computable finite tag. Each branch has access to the original input and
the proof that its tag was selected. Only the selected branch contributes to the bounds,
apart from a fixed space allowance for the machines' work tapes. Rewinding the input
takes at most the tag computation's runtime plus two steps. -/
public theorem ComputableInTimeAndSpace.matchOn {ι : Type*} [Finite ι]
    {encTag : ι ↪ List Bool} {tag : α → ι} {t s : α → ℕ}
    {f : (i : ι) → {x // tag x = i} → β}
    {tf sf : (i : ι) → {x // tag x = i} → ℕ}
    (htag : ComputableInTimeAndSpace tag encIn encTag t s)
    (h : ∀ i, ComputableInTimeAndSpace (f i)
      ((Function.Embedding.subtype (tag · = i)).trans encIn) encOut (tf i) (sf i)) :
    ∃ k, ComputableInTimeAndSpace (fun x => f (tag x) ⟨x, rfl⟩) encIn encOut
      (fun x => 2 * t x + tf (tag x) ⟨x, rfl⟩ + 2)
      (fun x => s x + sf (tag x) ⟨x, rfl⟩ + k) := by
  obtain ⟨kc, Cond, _, test, htest⟩ := htag
  -- Machine states live in Type, even when the tag type lives in a higher universe.
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  let enc := e.symm.toEmbedding.trans encTag
  have branches (i : Fin n) := h (e.symm i)
  unfold ComputableInTimeAndSpace at branches
  choose kb Branch finite branch hbranch using branches
  obtain ⟨m, hm⟩ := (Set.finite_range kb).bddAbove
  have hkb (i : Fin n) : kb i ≤ m := hm ⟨i, rfl⟩
  let tm := Match.dispatch enc (test.extendTapes (Fin.castAddEmb m))
    (Match.rewound hkb branch)
  refine ⟨3 * (kc + m), kc + m, _, inferInstance, tm, fun x => ?_⟩
  have run (i : ι) (hi : tag x = i) :
      tm.ComputesInTimeAndSpace (encIn x) (encOut (f i ⟨x, hi⟩))
        (2 * t x + tf i ⟨x, hi⟩ + 2) (s x + sf i ⟨x, hi⟩ + 3 * (kc + m)) := by
    obtain ⟨j, rfl⟩ := e.symm.surjective i
    have ht := htest x
    rw [hi] at ht
    exact Match.computes_dispatch hkb (enc := enc) (branch := branch) (b := j)
      ht (hbranch j ⟨x, hi⟩)
  exact run (tag x) rfl

/-- Restrict a computation to a subtype, keeping the input encoding and resource bounds. -/
public theorem ComputableInTimeAndSpace.restrict {f : α → β} {t s : α → ℕ}
    (h : ComputableInTimeAndSpace f encIn encOut t s) (P : α → Prop) :
    ComputableInTimeAndSpace (f ∘ Subtype.val) ((Function.Embedding.subtype P).trans encIn)
      encOut (t ∘ Subtype.val) (s ∘ Subtype.val) := by
  obtain ⟨k, State, _, tm, htm⟩ := h
  exact ⟨k, State, inferInstance, tm, fun x => htm x.val⟩

section Boolean

variable {encCond : Bool ↪ List Bool} {c : α → Bool} {tc sc : α → ℕ}
  (hc : ComputableInTimeAndSpace c encIn encCond tc sc)
include hc

/-- Boolean branching where each branch may use the proof that it was selected. -/
public theorem ComputableInTimeAndSpace.dite
    {f : {x // c x = true} → β} {g : {x // c x = false} → β}
    {tf sf : {x // c x = true} → ℕ} {tg sg : {x // c x = false} → ℕ}
    (hf : ComputableInTimeAndSpace f ((Function.Embedding.subtype (c · = true)).trans encIn)
      encOut tf sf)
    (hg : ComputableInTimeAndSpace g ((Function.Embedding.subtype (c · = false)).trans encIn)
      encOut tg sg) :
    ∃ k, ComputableInTimeAndSpace
      (fun x => if h : c x then f ⟨x, h⟩ else g ⟨x, Bool.eq_false_iff.mpr h⟩) encIn encOut
      (fun x => 2 * tc x + (if h : c x then tf ⟨x, h⟩ else tg ⟨x, Bool.eq_false_iff.mpr h⟩) + 2)
      (fun x => sc x + (if h : c x then sf ⟨x, h⟩ else sg ⟨x, Bool.eq_false_iff.mpr h⟩) + k) := by
  refine hc.matchOn
    (f := fun _ x => if h : c x then f ⟨x, h⟩ else g ⟨x, Bool.eq_false_iff.mpr h⟩)
    (tf := fun _ x => if h : c x then tf ⟨x, h⟩ else tg ⟨x, Bool.eq_false_iff.mpr h⟩)
    (sf := fun _ x => if h : c x then sf ⟨x, h⟩ else sg ⟨x, Bool.eq_false_iff.mpr h⟩) ?_
  intro b
  cases b
  · convert hg using 1 <;> funext x <;> simp [Bool.eq_false_iff.mp x.property]
  · convert hf using 1 <;> funext x <;> simp [x.property]

variable {f g : α → β} {tf sf tg sg : α → ℕ}

/-- Compute the condition, rewind the input head, and run the selected branch on blank work tapes.
Each branch needs a computation only on the inputs that select it. Rewinding takes at most the
condition's runtime plus two steps, and the extra space is a constant depending on the machines. -/
public theorem ComputableInTimeAndSpace.ite
    (hf : ComputableInTimeAndSpace (f ∘ Subtype.val)
      ((Function.Embedding.subtype (c · = true)).trans encIn) encOut
      (tf ∘ Subtype.val) (sf ∘ Subtype.val))
    (hg : ComputableInTimeAndSpace (g ∘ Subtype.val)
      ((Function.Embedding.subtype (c · = false)).trans encIn) encOut
      (tg ∘ Subtype.val) (sg ∘ Subtype.val)) :
    ∃ k, ComputableInTimeAndSpace (fun x => if c x then f x else g x) encIn encOut
      (fun x => 2 * tc x + (if c x then tf x else tg x) + 2)
      (fun x => sc x + (if c x then sf x else sg x) + k) := by
  simpa [Function.comp_def] using hc.dite hf hg

/-- Boolean branching with both computations available on the whole input type. -/
public theorem ComputableInTimeAndSpace.ite_of_forall
    (hf : ComputableInTimeAndSpace f encIn encOut tf sf)
    (hg : ComputableInTimeAndSpace g encIn encOut tg sg) :
    ∃ k, ComputableInTimeAndSpace (fun x => if c x then f x else g x) encIn encOut
      (fun x => 2 * tc x + (if c x then tf x else tg x) + 2)
      (fun x => sc x + (if c x then sf x else sg x) + k) :=
  hc.ite (hf.restrict _) (hg.restrict _)

end Boolean

end Turing.MultiTapeTM
