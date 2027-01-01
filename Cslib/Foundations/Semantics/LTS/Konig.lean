/-
Copyright (c) 2026 Franck Cassez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Franck Cassez
-/

module

public import Cslib.Foundations.Semantics.LTS.OmegaExecution
import Cslib.Foundations.Relation.Konig
import Cslib.Foundations.Semantics.LTS.Relation

/-!
# König's lemma for labelled transition systems

If infinitely many states are reachable from a state of a finitely branching
LTS, there is an infinite execution starting at that state. Its state sequence
may revisit states.

## Proof outline

1. Use `reflTransGen_unlabelledTr_iff` to transfer infinite reachability to
   the unlabelled transition relation.
2. Use `successors_finite` to show that this relation is finitely branching.
3. Apply `Relation.exists_infinite_path_of_infinite_reachable` to obtain an
   infinite path starting at the chosen state.
4. Choose a transition label for each step to obtain an infinite execution.
-/

public section

namespace Cslib.LTS

/-- König's lemma for finitely branching LTSs. If infinitely many states are reachable
from `s`, then there exists an infinite execution starting at `s`. -/
theorem exists_omegaExecution_of_infinite_reachable (lts : LTS State Label) [lts.FinitelyBranching]
    (s : State) (hinfinite : (lts.reachableFrom s).Infinite) :
    ∃ (states : ωSequence State) (labels : ωSequence Label),
      lts.OmegaExecution states labels ∧ states 0 = s := by
  classical
  -- every state reachable from `s` in the LTS is also reachable in the unlabelled relation
  have hreachSubset : lts.reachableFrom s ⊆ {t | Relation.ReflTransGen lts.UnlabelledTr s t} := by
    intro t ht
    exact (lts.reflTransGen_unlabelledTr_iff).mpr ht
  -- the reachable set in the unlabelled relation contains the infinite LTS reachable set
  have hreachInfinite : {t | Relation.ReflTransGen lts.UnlabelledTr s t}.Infinite :=
    hinfinite.mono hreachSubset
  -- apply König's lemma to the unlabelled relation to get an infinite path from `s`
  obtain ⟨path, hstart, hstep⟩ :=
    Relation.exists_infinite_path_of_infinite_reachable
      lts.UnlabelledTr lts.successors_finite s hreachInfinite
  -- each step in the unlabelled relation comes from a labelled transition
  -- choose a label for each step of the path.
  choose labels hlabels using hstep
  -- the path and chosen labels form an infinite execution starting at `s`
  use path, labels
  exact ⟨hlabels, hstart⟩

end Cslib.LTS
