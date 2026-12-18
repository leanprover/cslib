/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module

public import Cslib.Computability.Circuit.Full
public import Mathlib.Data.Fintype.BigOperators

/-!
# Shared dictionaries in the full basis

Lupanov's block construction [Lupanov1958] needs, for one fixed list of tests, every
"first-match" table over those tests. This file shows that the full basis can build all of
these tables together using roughly one gate per table.

## Definitions

Fix values `default marker : U` and functions `e : Fin t → (Fin n → U) → U`. Call the
`e i` *tests*. They may take any value in `U`, and only `marker` is special:
test `i` *fires* at input `x` when `e i x = marker`.

* For `v : Fin t → U`, `decisionList default marker e v` is the decision list
  "if test `0` fires, return `v 0`; else if test `1` fires, return `v 1`; …;
  otherwise return `default`". Tests are checked in index order, so when several tests fire,
  the lowest index wins.
* The *dictionary* over `e` is the set `Set.range (decisionList default marker e)` of all
  such functions as `v` ranges over `Fin t → U`. It has at most `q ^ t` elements,
  where `q = Fintype.card U`.

## Main results

* `decisionList_eq_default`, `decisionList_eq`: if no test fires at `x`, the result is
  `default`. If test `i` is the only test that fires at `x`, the result is `v i`.
* `synthesis_decisionLists`: suppose the gate arity is `k ≥ 2`, and the tests `e i` and the
  constant `default` are among the source functions of `Synthesis`. Then the whole
  dictionary can be synthesized with at most `q + q^2 + ... + q^t` gates beyond the sources.
  No assumption on the tests is needed. For `t = 0`, the dictionary is just `default`
  and costs nothing.
-/

@[expose] public section

namespace Cslib.Circuits.Full

variable {U : Type*} [DecidableEq U] {n k : ℕ}

/-- Return `v i` at the first index `i` where test `e i` fires (`e i x = marker`), or `default`
if no test fires. -/
def decisionList (default marker : U) :
    {t : ℕ} → (Fin t → (Fin n → U) → U) → (Fin t → U) → (Fin n → U) → U
  | 0, _, _, _ => default
  | _ + 1, e, v, x =>
      if e 0 x = marker then v 0 else decisionList default marker (Fin.tail e) (Fin.tail v) x

/-- If no test fires at `x`, `decisionList` returns `default`. -/
theorem decisionList_eq_default (default marker : U) {t : ℕ}
    (e : Fin t → (Fin n → U) → U) (v : Fin t → U) (x : Fin n → U)
    (h : ∀ i, e i x ≠ marker) : decisionList default marker e v x = default := by
  induction t <;> simp_all [decisionList, Fin.tail_def]

/-- If test `i` is the only test that fires at `x`, `decisionList` returns `v i`. -/
theorem decisionList_eq (default marker : U) {t : ℕ}
    (e : Fin t → (Fin n → U) → U) (v : Fin t → U) (x : Fin n → U) (i : Fin t)
    (hi : e i x = marker) (h : ∀ j, j ≠ i → e j x ≠ marker) :
    decisionList default marker e v x = v i := by
  induction t with
  | zero => exact Fin.elim0 i
  | succ t ih =>
    cases i using Fin.cases with
    | zero => simp [decisionList, hi]
    | succ i =>
      simpa [decisionList, Fin.tail_def, h 0 (Fin.succ_ne_zero i).symm] using
        ih _ _ i hi (fun j hj => h j.succ (by simpa using hj))

/-- Once the tests `e i` and the constant `default` are available, synthesize all decision lists
`decisionList default marker e v` together using at most `q + q^2 + ... + q^t` additional gates,
where `q = Fintype.card U`. The tests may overlap. The marker and the assigned values `v i` are
encoded in the gate operations. -/
theorem synthesis_decisionLists [Fintype U] (hk : 2 ≤ k) (default marker : U)
    {s : Set ((Fin n → U) → U)} {t : ℕ} (e : Fin t → (Fin n → U) → U)
    (hdefault : (fun _ => default) ∈ s) (he : ∀ i, e i ∈ s) :
    Synthesis (fullInterpretation (k := k)) s (Set.range (decisionList default marker e))
      (∑ j ∈ Finset.range t, Fintype.card U ^ (j + 1)) := by
  induction t with
  | zero =>
    simpa [decisionList] using Synthesis.of_mem (I := fullInterpretation (k := k)) hdefault
  | succ t ih =>
    have hprev := ih (Fin.tail e) (fun i => he i.succ)
    have hnext (v : Fin (t + 1) → U) :
        Synthesis (fullInterpretation (k := k))
          (s ∪ Set.range (decisionList default marker (Fin.tail e)))
          {decisionList default marker e v} 1 := by
      refine Synthesis.full_gate hk
        (fun w : Fin 2 → U => if w 0 = marker then v 0 else w 1)
        (Fin.cons (e 0) (fun _ => decisionList default marker (Fin.tail e) (Fin.tail v)))
        (by simp [Fin.forall_fin_succ, he])
    simpa [Finset.sum_range_succ] using
      hprev.trans (Synthesis.family (decisionList default marker e) (fun _ => 1) hnext)

end Cslib.Circuits.Full
