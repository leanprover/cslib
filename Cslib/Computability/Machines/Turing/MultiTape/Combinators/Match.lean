/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module

public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.RewindInput

import Cslib.Computability.Machines.Turing.MultiTape.Combinators.Prefixes
import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.Sequential
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sigma
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Data.List.Infix

/-!
# Finite dependent branching on the same input

This module gives time and space bounds for functions defined by case analysis on a
computable tag `tag : α → ι` with finitely many possible values. Each branch works on the
original input and needs to be correct only on inputs that select it.

## Main results

* `Turing.MultiTapeTM.ComputesFunInTimeAndSpace.matchOn` charges one extra cell for each
  unused branch tape. For branches with equal tape counts, the space bounds simply add.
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

/-- While testing, the machine tracks the tag output in finite control. Once it has
decoded the tag `b`, it runs the corresponding branch in a state of type `Branch b`. -/
private inductive State (enc : ι ↪ List Bool) (Cond : Type*) (Branch : ι → Type*) where
  | testing (q : Cond) (m : Matcher enc)
  | running (b : ι) (q : Branch b)

private instance {enc : ι ↪ List Bool} [Finite Cond] [∀ b, Finite (Branch b)] :
    Finite (State enc Cond Branch) := by
  let encode : State enc Cond Branch → (Cond × Matcher enc) ⊕ Σ b, Branch b
    | .testing q m => .inl (q, m)
    | .running b q => .inr ⟨b, q⟩
  apply Finite.of_injective encode
  intro x y
  cases x <;> cases y <;> simp [encode]

section Dispatch

variable {enc : ι ↪ List Bool}
  (test : MultiTapeTM k Bool Cond) (branch : ∀ b, MultiTapeTM k Bool (Branch b))

/-- When the tag machine halts, decode its output and start the chosen branch. -/
private def testState (q : Option Cond) (m : Matcher enc) : Option (State enc Cond Branch) :=
  match q with
  | some q' => some (.testing q' m)
  | none => (decode m).map fun i => .running i (branch i).q₀

private def testCfg {input : List Bool} (c : Cfg k Bool Cond input) :
    Cfg k Bool (State enc Cond Branch) input :=
  ⟨testState branch c.state (matchPrefix enc c.output),
    c.inputPos, c.workTapes, c.workTapePos, []⟩

variable (enc)

/-- Run the condition with its output redirected into the matcher, then dispatch to a branch. -/
private def dispatch : MultiTapeTM k Bool (State enc Cond Branch) :=
  ofTr (.testing test.q₀ (matchPrefix enc [])) fun q inp work =>
    match q with
    | .testing q m =>
      let a := test.tr q inp work
      ⟨a.inputTape, a.workTapes, none, testState branch a.state
        (m.bind fun w => matchPrefix enc (w.val ++ a.output.toList))⟩
    | .running b q => (branch b).adaptedTr (.mapState (Option.map (State.running b))) q inp work

/-- A live test step updates the matcher. After the test halts, its self-loops map to
identity steps because the selected branch may already be running. -/
private def testHom {input : List Bool} :
    (test.stepRel input).Hom (SetRel.id ∪ (dispatch enc test branch).stepRel input) where
  toFun := testCfg branch
  map_rel' := by
    intro c c' h
    obtain rfl := mem_stepRel_iff.mp h
    rcases c with ⟨_ | q, _, _, _, out⟩
    · exact .inl (congrArg (testCfg branch) (test.step_of_halt rfl).symm)
    · right
      rw [mem_stepRel_iff, step_of_state rfl, step_of_state rfl]
      simp only [dispatch, tr_ofTr]
      refine Cfg.ext ?_ rfl rfl rfl rfl
      exact congrArg (testState branch _) (matchPrefix_append enc out _).symm

@[simps! apply]
private def branchHom (b : ι) {input : List Bool} :
    ((branch b).stepRel input).Hom ((dispatch enc test branch).stepRel input) :=
  have hf : (dispatch enc test branch).Follows (branch b) (State.running b)
      (.mapState (Option.map (State.running b))) :=
    fun _ _ _ h => tr_iff.mp h ▸ rfl
  hf.stepHom (Cfg.mapState (Option.map (State.running b))) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl)

/-- The tag computation hands control to the selected branch with empty output. -/
private theorem transforms_dispatch {input : List Bool} {b : ι} {d d' : Tapes k Bool input}
    {t₁ t₂ : ℕ} {cells : Fin k → Finset ℤ}
    (htest : test.TransformsWithinCells (.init k input) d t₁ cells) (hout : d.output = enc b)
    (hbranch : (branch b).TransformsWithinCells { d with output := [] } d' t₂ cells) :
    (dispatch enc test branch).TransformsWithinCells (.init k input) d' (t₁ + t₂) cells := by
  refine (htest.mapRefl (testHom enc test branch) (fun _ hc => hc)).trans ?_
  simpa [testHom, testCfg, testState, hout, decode_matchPrefix, Tapes.cfg, Cfg.mapState] using
    hbranch.map (branchHom enc test branch b)
      (u := {c | ∀ i, c.workTapePos i ∈ cells i}) (fun _ hc => hc)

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

/-- The tag and the selected branch use disjoint tapes. Only the unused branch tapes
cost an extra cell each, and rewinding visits no additional work cells. -/
private theorem computes_dispatch {enc : ι ↪ List Bool} {input output : List Bool} {b : ι}
    {test : MultiTapeTM kc Bool Cond} {branch : ∀ b, MultiTapeTM (kb b) Bool (Branch b)}
    {t₁ s₁ t₂ s₂ : ℕ}
    (htest : test.ComputesInTimeAndSpace input (enc b) t₁ s₁)
    (hbranch : (branch b).ComputesInTimeAndSpace input output t₂ s₂) :
    ComputesInTimeAndSpace
      (dispatch enc (test.extendTapes (Fin.castAddEmb m)) (rewound hkb branch))
      input output (2 * t₁ + t₂ + 2) (s₁ + s₂ + (m - kb b)) := by
  obtain ⟨d₁, cells₁, r₁, hout, hs₁⟩ := computesInTimeAndSpace_iff_transformsWithinCells.mp htest
  obtain ⟨d₂, cells₂, r₂, rfl, hs₂⟩ := computesInTimeAndSpace_iff_transformsWithinCells.mp hbranch
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (hkb b)
  -- Each unused branch tape contributes only its initial cell.
  let cells := Fin.append cells₁ (Fin.append cells₂ fun _ : Fin l => {(0 : ℤ)})
  have h0 : ∀ i, (0 : ℤ) ∈ cells i := by
    simpa [cells, Fin.forall_fin_add] using And.intro r₁.head_mem r₂.head_mem
  let D : Tapes (kc + (kb b + l)) Bool input :=
    ⟨d₁.inputPos, Fin.append d₁.workTapes fun _ _ => none,
      Fin.append d₁.workTapePos fun _ => 0, d₁.output⟩
  have htag : (test.extendTapes (Fin.castAddEmb (kb b + l))).TransformsWithinCells
      (.init _ input) D t₁ cells :=
    .extendTapes _ (by simpa [Tapes.restrict, Tapes.init, D, cells] using r₁)
      (by simp [Fin.forall_fin_add, D, Tapes.init]) (fun i _ => h0 i)
  let e := (Fin.castAddEmb (n := kb b) l).trans (Fin.natAddEmb kc)
  have hrun : ((branch b).extendTapes e).TransformsWithinCells
      { D with inputPos := 1, output := [] }
      ⟨d₂.inputPos, Fin.append d₁.workTapes (Fin.append d₂.workTapes fun _ _ => none),
        Fin.append d₁.workTapePos (Fin.append d₂.workTapePos fun _ => 0), d₂.output⟩ t₂ cells :=
    .extendTapes _ (by simpa [Tapes.restrict, Tapes.init, D, cells, e] using r₂)
      (by simp [Fin.forall_fin_add, D, e]) (fun i _ => htag.last_mem i)
  have hin : d₁.inputPos.val ≤ 1 + t₁ := by
    obtain ⟨p, hh, hl, ht, -⟩ := SetRel.reachesWithin_iff.mp r₁
    simpa [hh, hl, Tapes.init] using (inputPos_last_runPath_le p).trans (Nat.add_le_add_left ht _)
  have hrewind := transformsWithinCells_rewindInput { D with output := [] }
    (cells := cells) htag.last_mem
  refine computesInTimeAndSpace_iff_transformsWithinCells.mpr ⟨_, cells,
    (transforms_dispatch enc _ (rewound hkb branch) htag (b := b) hout
      (hrewind.seq hrun)).mono ?_ le_rfl, rfl, ?_⟩
  · simp [D]; omega
  · simp [cells, Fin.sum_univ_add]; omega

end

end Match

variable {α β : Type*} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}

section MatchOn

variable {ι : Type*} [Finite ι] {encTag : ι ↪ List Bool} {tag : α → ι} {t s : α → ℕ}
    {f : (i : ι) → {x // tag x = i} → β}
    {tf sf : (i : ι) → {x // tag x = i} → ℕ}

/-- Branch on the output of a tag machine. The branches share `m` work tapes. When the
selected branch uses `kb i` tapes, the remaining `m - kb i` tapes each cost one initial cell.
Taking `kb := fun _ => m` gives the sum of the tag and branch space bounds. -/
public theorem ComputesFunInTimeAndSpace.matchOn
    {kc m : ℕ} {kb : ι → ℕ} {Cond : Type} [Finite Cond]
    {Branch : ι → Type} [∀ i, Finite (Branch i)]
    {test : MultiTapeTM kc Bool Cond} {branch : ∀ i, MultiTapeTM (kb i) Bool (Branch i)}
    (htag : test.ComputesFunInTimeAndSpace encIn encTag tag t s)
    (h : ∀ i, (branch i).ComputesFunInTimeAndSpace
      ((Function.Embedding.subtype (tag · = i)).trans encIn) encOut (f i) (tf i) (sf i))
    (hkb : ∀ i, kb i ≤ m) :
    ComputableInTimeAndSpace (fun x => f (tag x) ⟨x, rfl⟩) encIn encOut
      (fun x => 2 * t x + tf (tag x) ⟨x, rfl⟩ + 2)
      (fun x => s x + sf (tag x) ⟨x, rfl⟩ + (m - kb (tag x))) := by
  -- Machine states live in Type, even when the tag type lives in a higher universe.
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  let enc := e.symm.toEmbedding.trans encTag
  let branches (j : Fin n) := branch (e.symm j)
  have hkb' (j : Fin n) : kb (e.symm j) ≤ m := hkb _
  let tm := Match.dispatch enc (test.extendTapes (Fin.castAddEmb m))
    (Match.rewound hkb' branches)
  refine ⟨kc + m, _, inferInstance, tm, fun x => ?_⟩
  have run (i : ι) (hi : tag x = i) :
      tm.ComputesInTimeAndSpace (encIn x) (encOut (f i ⟨x, hi⟩))
        (2 * t x + tf i ⟨x, hi⟩ + 2) (s x + sf i ⟨x, hi⟩ + (m - kb i)) := by
    obtain ⟨j, rfl⟩ := e.symm.surjective i
    have ht := htag x
    rw [hi] at ht
    exact Match.computes_dispatch hkb' (enc := enc) (branch := branches) (b := j) ht (h _ ⟨x, hi⟩)
  exact run (tag x) rfl

/-- Branch on a computable finite tag. Each branch has access to the original input and
the proof that its tag was selected. Only the selected branch contributes to the bounds,
apart from a fixed allowance for unused branch tapes. Rewinding the input takes at most
the tag computation's runtime plus two steps. -/
public theorem ComputableInTimeAndSpace.matchOn
    (htag : ComputableInTimeAndSpace tag encIn encTag t s)
    (h : ∀ i, ComputableInTimeAndSpace (f i)
      ((Function.Embedding.subtype (tag · = i)).trans encIn) encOut (tf i) (sf i)) :
    ∃ k, ComputableInTimeAndSpace (fun x => f (tag x) ⟨x, rfl⟩) encIn encOut
      (fun x => 2 * t x + tf (tag x) ⟨x, rfl⟩ + 2)
      (fun x => s x + sf (tag x) ⟨x, rfl⟩ + k) := by
  obtain ⟨kc, Cond, _, test, htest⟩ := htag
  unfold ComputableInTimeAndSpace at h
  choose kb Branch finite branch hbranch using h
  let := Fintype.ofFinite ι
  let m := Finset.univ.sup kb
  have hkb (i : ι) : kb i ≤ m := Finset.le_sup (f := kb) (Finset.mem_univ i)
  refine ⟨Finset.univ.sup fun i => m - kb i, (htest.matchOn hbranch hkb).mono
    (fun _ => le_rfl) fun x => Nat.add_le_add_left ?_ _⟩
  exact Finset.le_sup (f := fun i => m - kb i) (Finset.mem_univ (tag x))

end MatchOn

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
