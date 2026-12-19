/-
Copyright (c) 2026 Franck Cassez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Franck Cassez
-/

module

public import Cslib.Foundations.Combinatorics.KonigDigraph
public import Cslib.Foundations.Semantics.LTS.OmegaExecution
import Cslib.Foundations.Semantics.LTS.Relation

/-!
# König's lemma for labelled transition systems via directed graphs


König's lemma for finite branching LTS proves the following: if infinitely
many states are reachable from a given state, then there exists an infinite path
starting from that state (the path may revisit states).


## Proof outline

We reduce the problem to König's lemma for directed graphs.
First erase the transition labels to obtain a directed graph on the same states.
Second, apply König's lemma to the resulting directed graph.
Add a label for each edge of the infinite path in the directed graph to obtain
an infinite execution in the LTS.

1. define the underlying directed graph (`toDigraph`) by erasing the labels of the transitions.
2. use `reflTransGen_unlabelledTr_iff` to relate reachability in the LTS to reachability in the
 underlying directed graph and show that the digraph has infinitely many vertices reachable from
  the start state.
3. use `successors_finite` to show that each vertex in the underlying directed graph has finite
out-degree.
4. Apply König's lemma to the underlying directed graph to obtain an infinite path starting
from the initial state.
5. Choose a label for each edge of the infinite path to obtain an infinite execution in the LTS.
-/

public section

namespace Cslib.LTS

/-- The directed graph obtained by erasing the labels of an LTS. -/
def toDigraph (lts : LTS State Label) : Digraph State where
  Adj := lts.UnlabelledTr

/-- There is an edge in the underlying directed graph if and only if there is a
labelled transition in the LTS with the same source and target. -/
theorem toDigraph_adj_iff (lts : LTS State Label) (s t : State) :
    lts.toDigraph.Adj s t ↔ ∃ a, lts.Tr s a t :=
  Iff.rfl

/-- In an image-finite LTS with finitely many labels, if infinitely many states are reachable
from a given state `s`, then there exists an infinite execution starting at `s`.
-/
theorem konig (lts : LTS State Label) [Finite Label] [lts.ImageFinite]
    (s : State) (hinfinite : (lts.reachableFrom s).Infinite) :
    ∃ (states : ωSequence State) (labels : ωSequence Label),
      lts.OmegaExecution states labels ∧ states 0 = s := by
  classical
  -- build a finitely branching instance for the LTS
  have hfiniteBranching : lts.FinitelyBranching := {}
  -- the underlying directed graph of the LTS
  let ltsdg := lts.toDigraph
  -- every state reachable from `s` in the LTS is also reachable in the digraph
  have hreachSubset : lts.reachableFrom s ⊆ {t | Relation.ReflTransGen ltsdg.Adj s t} := by
    intro t ht
    exact (lts.reflTransGen_unlabelledTr_iff).mpr ht
  -- the set of reachable states in the digraph contains an infinite set and is
  -- infinite
  have hreachInfinite : {t | Relation.ReflTransGen ltsdg.Adj s t}.Infinite :=
    hinfinite.mono hreachSubset
  -- we can apply König's lemma to the digraph and get an infinite path from `s`
  obtain ⟨path, hstart, hadj⟩ := ltsdg.konig lts.successors_finite s hreachInfinite
  -- every edge in the graph corresponds to a labelled transition
  have hstepHasLabel (n : ℕ) : ∃ a, lts.Tr (path n) a (path (n + 1)) :=
    (lts.toDigraph_adj_iff _ _).mp (hadj n)
  -- choose a label for each step of the path
  choose labels hlabels using hstepHasLabel
  -- the path and chosen labels form an omega execution starting at `s`
  use path, labels
  exact ⟨hlabels, hstart⟩

end Cslib.LTS
