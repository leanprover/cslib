/-
Copyright (c) 2026 Aviv Bar Natan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger, Aviv Bar Natan
-/

module

public import Cslib.Computability.Machines.Turing.MultiTape.Nondeterministic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Data.Int.Interval

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Lattice.Nat

/-!
# Space usage of multi-tape Turing machines

Defines the space used by a run path of a multi-tape Turing machine. Space usage counts the
positions visited by each work-tape head along the path and sums over the tapes.

`MultiTapeNTM.RunPath.space_map_le` bounds the space of a run path mapped by `RunPath.map` through
the head positions of the original path.

## Design

The input tape is read-only with bounded head movement, and the output tape is write-only, so we
ignore both for space usage. A work-tape cell is visited when its head occupies that position in any
configuration of the path, including the initial and final configurations. Each cell counts once,
regardless of repeated visits.

Instead of considering the cells _visited_ by the work tape heads, some textbooks
(including [AroraBarak09]) only consider the number of cells that contain
a non-blank symbol at some point in the execution or the number of cells written to. This allows
work tape heads to freely move at no cost as long as they do not write. It is
important to note that this causes `DSPACE(1)` to include `DSPACE(log log n)`, a class that
contains e.g. the non-regular language `{0^n 1^n | n ∈ ℕ}` (it is accepted by a TM that writes a
single marker on the work tape and then counts the number of symbols by work tape head movement
without writing).
Defining space usage via "cells visited" thus yields the more fine-grained "complexity world" in
which `DSPACE(1)` is exactly the class of regular languages.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

@[expose] public section

namespace Turing

/-- The window `[-s, s]` of tape positions allotted to a tape that uses `s` cells. -/
@[scoped grind =]
def window (s : ℕ) : Finset ℤ := Finset.Icc (-(s : ℤ)) s

@[scoped grind =]
lemma mem_window {s : ℕ} {z : ℤ} : z ∈ window s ↔ z.natAbs ≤ s := by
  grind

@[simp]
lemma card_window (s : ℕ) : (window s).card = 2 * s + 1 := by
  grind [Int.card_Icc]

/-- The interval `0` is the single cell `0`. -/
@[simp]
lemma _root_.NonemptyInterval.mem_zero {z : ℤ} : z ∈ (0 : NonemptyInterval ℤ) ↔ z = 0 :=
  NonemptyInterval.mem_pure

/-- The number of cells of an interval of tape positions. -/
def numCells (cells : NonemptyInterval ℤ) : ℕ := cells.length.toNat + 1

@[simp]
lemma numCells_mk (a b : ℤ) (h : (a, b).1 ≤ (a, b).2) :
    numCells ⟨(a, b), h⟩ = (b - a).toNat + 1 :=
  rfl

@[simp]
lemma numCells_pure (z : ℤ) : numCells (.pure z) = 1 := by
  simp [numCells]

@[gcongr]
lemma numCells_mono {cells cells' : NonemptyInterval ℤ} (h : cells ≤ cells') :
    numCells cells ≤ numCells cells' := by
  have := NonemptyInterval.le_def.mp h
  simp only [numCells, NonemptyInterval.length]
  lia

/-- Two cells of an interval are closer to each other than its number of cells. -/
lemma natAbs_sub_lt_numCells {cells : NonemptyInterval ℤ} {z z' : ℤ} (hz : z ∈ cells)
    (hz' : z' ∈ cells) : (z - z').natAbs < numCells cells := by
  rw [NonemptyInterval.mem_def] at hz hz'
  simp only [numCells, NonemptyInterval.length]
  lia

end Turing

namespace Turing.MultiTapeNTM

variable {k k' : ℕ} {State State' Symbol : Type*} {input input' : List Symbol}
variable {ntm : MultiTapeNTM k Symbol State} {ntm' : MultiTapeNTM k' Symbol State'}

namespace RunPath

/-- The cells visited by the head of work tape `i` along a run path: the interval from its leftmost
to its rightmost position. -/
def visitedByTapeHead (p : ntm.RunPath input) (i : Fin k) : NonemptyInterval ℤ :=
  Finset.univ.sup' Finset.univ_nonempty fun n ↦ .pure ((p n).workTapePos i)

/-- An interval contains the cells a head visits exactly when it contains the position of the head
in every configuration of the path. -/
lemma visitedByTapeHead_le_iff (p : ntm.RunPath input) {i : Fin k} {cells : NonemptyInterval ℤ} :
    p.visitedByTapeHead i ≤ cells ↔ ∀ c ∈ p, c.workTapePos i ∈ cells :=
  (Finset.sup'_le_iff _ _).trans
    ⟨fun h _ ⟨n, hn⟩ ↦ hn ▸ h n (Finset.mem_univ n), fun h n _ ↦ h _ ⟨n, rfl⟩⟩

/-- A head visits its position in every configuration of the path. -/
lemma workTapePos_mem_visitedByTapeHead (p : ntm.RunPath input) {c : Cfg k Symbol State input}
    (hc : c ∈ p) (i : Fin k) : c.workTapePos i ∈ p.visitedByTapeHead i :=
  p.visitedByTapeHead_le_iff.mp le_rfl c hc

/-- The number of cells visited by the head of work tape `i` along a run path. -/
def spaceUsedByTape (p : ntm.RunPath input) (i : Fin k) : ℕ :=
  numCells (p.visitedByTapeHead i)

/-- The number of work tape cells visited along a run path. -/
def space (p : ntm.RunPath input) : ℕ := ∑ i, p.spaceUsedByTape i

/-- Intervals containing every position of the heads along a path bound its space by their total
number of cells. -/
lemma space_le_sum (p : ntm.RunPath input) {cells : Fin k → NonemptyInterval ℤ}
    (h : ∀ c ∈ p, ∀ i, c.workTapePos i ∈ cells i) : p.space ≤ ∑ i, numCells (cells i) :=
  Finset.sum_le_sum fun i _ ↦ numCells_mono (p.visitedByTapeHead_le_iff.mpr fun c hc ↦ h c hc i)

/-- A path uses no more space than another if its head positions all occur on the other path. -/
lemma space_le_of_workTapePos {other : MultiTapeNTM k Symbol State'}
    {p : ntm.RunPath input} {q : other.RunPath input'}
    (h : ∀ c ∈ q, ∃ d ∈ p, c.workTapePos = d.workTapePos) : q.space ≤ p.space :=
  q.space_le_sum fun c hc i ↦
    let ⟨_, hd, heq⟩ := h c hc
    heq ▸ p.workTapePos_mem_visitedByTapeHead hd i

/-- A path whose configurations all lie on another path visits no more cells. -/
lemma space_le_of_subset {p q : ntm.RunPath input} (h : ∀ c ∈ q, c ∈ p) : q.space ≤ p.space :=
  space_le_of_workTapePos fun c hc => ⟨c, h c hc, rfl⟩

/-- A prefix of a path visits only cells that the path visits. -/
lemma visitedByTapeHead_take_le (p : ntm.RunPath input) (j : Fin (p.length + 1)) (i : Fin k) :
    visitedByTapeHead (p.take j) i ≤ p.visitedByTapeHead i :=
  (visitedByTapeHead_le_iff _).mpr fun _ ⟨n, hn⟩ ↦
    hn ▸ p.workTapePos_mem_visitedByTapeHead ⟨Fin.castLE j.isLt n, rfl⟩ i

/-- Extending a path by a configuration extends the cells of a head to its new position. -/
lemma visitedByTapeHead_snoc (p : ntm.RunPath input) (c : Cfg k Symbol State input)
    (h : ntm.Step p.last c) (i : Fin k) :
    visitedByTapeHead (p.snoc c h) i = p.visitedByTapeHead i ⊔ .pure (c.workTapePos i) :=
  eq_of_forall_ge_iff fun cells ↦ by
    simp only [sup_le_iff, visitedByTapeHead_le_iff, RelSeries.mem_snoc, or_imp, forall_and,
      forall_eq]
    rfl

/-! ### Mapped paths -/

/-- If the head of tape `i'` of a mapped path follows the head of tape `i` of the source path, the
two tapes visit the same cells. -/
lemma visitedByTapeHead_map (p : ntm.RunPath input)
    (f : (ntm.stepRel input).Hom (ntm'.stepRel input')) {i : Fin k} {i' : Fin k'}
    (h : ∀ c ∈ p, (f c).workTapePos i' = c.workTapePos i) :
    (p.map f).visitedByTapeHead i' = p.visitedByTapeHead i :=
  Finset.sup'_congr _ rfl fun n _ ↦ congrArg _ (h (p n) ⟨n, rfl⟩)

/-- **Space of a mapped path.** If tape `e j` of the mapped path follows tape `j` of `p`, and every
other tape `l` stays in `window l`, the mapped path uses the space of `p` plus the cells of
`window l` for every other tape `l`. -/
lemma space_map_le (p : ntm.RunPath input) (f : (ntm.stepRel input).Hom (ntm'.stepRel input'))
    (e : Fin k ↪ Fin k') (window : Fin k' → NonemptyInterval ℤ)
    (hfollow : ∀ c ∈ p, ∀ j, (f c).workTapePos (e j) = c.workTapePos j)
    (hwindow : ∀ c ∈ p, ∀ l ∉ Set.range e, (f c).workTapePos l ∈ window l) :
    (p.map f).space ≤ p.space + ∑ l ∈ (Finset.univ.map e)ᶜ, numCells (window l) := by
  rw [space, space, ← Finset.sum_add_sum_compl (Finset.univ.map e), Finset.sum_map]
  refine add_le_add (Finset.sum_le_sum fun j _ ↦ (congrArg numCells
    (p.visitedByTapeHead_map f fun c hc ↦ hfollow c hc j)).le) (Finset.sum_le_sum fun l hl ↦
    numCells_mono ((visitedByTapeHead_le_iff _).mpr ?_))
  rintro _ ⟨n, rfl⟩
  exact hwindow (p n) ⟨n, rfl⟩ l (by simpa using hl)

end RunPath

/-- The number of positions visited by the head of work tape `i` along a computation path. -/
def ComputationPath.spaceUsedByTape (p : ntm.ComputationPath input) (i : Fin k) : ℕ :=
  RunPath.spaceUsedByTape p.toRunPath i

/-- The number of work tape cells visited along a computation path. -/
def ComputationPath.space (p : ntm.ComputationPath input) : ℕ := RunPath.space p.toRunPath

/-- Every computation prefix on `input` visits at most `s` work-tape cells, regardless of its
outcome. -/
def RunsInSpace (ntm : MultiTapeNTM k Symbol State) (input : List Symbol) (s : ℕ) : Prop :=
  ∀ p : ntm.ComputationPath input, p.space ≤ s

/-- A space bound can be increased. -/
lemma RunsInSpace.mono {s s' : ℕ} (h : ntm.RunsInSpace input s) (hs : s ≤ s') :
    ntm.RunsInSpace input s' :=
  fun p ↦ (h p).trans hs

/-- A machine running in space `s` has a computation path visiting the most cells. -/
lemma RunsInSpace.exists_space_max {s : ℕ} (hs : ntm.RunsInSpace input s) :
    ∃ p : ntm.ComputationPath input, ∀ q : ntm.ComputationPath input, q.space ≤ p.space := by
  have hne : (Set.range fun p : ntm.ComputationPath input => p.space).Nonempty :=
    ⟨_, ⟨.singleton _ (ntm.initCfg input), rfl⟩, rfl⟩
  have hbdd : BddAbove (Set.range fun p : ntm.ComputationPath input => p.space) :=
    ⟨s, by rintro _ ⟨p, rfl⟩; exact hs p⟩
  obtain ⟨p, hp⟩ := Nat.sSup_mem hne hbdd
  exact ⟨p, fun q => (le_csSup hbdd ⟨q, rfl⟩).trans_eq hp.symm⟩

/-- A machine without work tapes satisfies every space bound. -/
@[simp]
lemma runsInSpace_zero_tapes (ntm : MultiTapeNTM 0 Symbol State) (input : List Symbol) (s : ℕ) :
    ntm.RunsInSpace input s := by
  intro p
  simp [ComputationPath.space, RunPath.space]

end Turing.MultiTapeNTM
