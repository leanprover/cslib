/-
Copyright (c) 2026 Lean FRO, LLC and Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Graf, Kim Morrison, Shreyas Srinivas, Eric Wieser
-/
module

public import Cslib.Algorithms.Lean.TimeM
public import Cslib.Foundations.Control.Monad.Free
public import Mathlib.Data.Nat.Log
public import Mathlib.SetTheory.Cardinal.Order

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.SetTheory.Cardinal.Basic

/-! # FreeM: query/cost interpreters and lower-bound lemma

This file adds query-complexity interpreters to `FreeM F α`, where the type constructor
`F : Type u → Type v` represents a query type mapping each query to its response type.

The key operations are:
- `FreeM.eval oracle p`: evaluate `p` by answering each query using `oracle`
- `FreeM.countQueries oracle p`: count queries along the oracle-determined path
- `FreeM.cost oracle weight p`: weighted query cost in any additive monoid

The program `p` must be fixed independently of `oracle`. Arbitrary pure computation embedded
in `p` is uncharged, so `countQueries` and `cost` measure query complexity rather than total
runtime. However, pure code cannot inspect oracle responses: those enter only through
`FreeM.lift`.

This provides an alternative to the `TimeM`-based cost analysis in
`Cslib.Algorithms.Lean.MergeSort.MergeSort`: here query counting is structural (derived from
the `FreeM` tree) rather than annotation-based.

The counting bound `FreeM.card_image_eval_le_pow` says that a program asking at most `k`
queries with at most `r` possible answers each produces at most `r ^ k` distinct results.
Different oracles may give the same result. For `n` distinct results,
`FreeM.exists_countQueries_ge_clog` gives a path with at least `⌈log_r n⌉` queries.

## Setting up your own query type

1. Define an inductive `Q : Type u → Type v` whose constructors are the queries, indexed by
   their response types (see `LEQuery`, `ArithQuery`).
2. Wrap each constructor with `FreeM.lift` to obtain one-step programs (`LEQuery.ask`).
3. Write algorithms in `do`-notation as values of `FreeM Q α`.
4. Prove correctness by relating `FreeM.eval` to a reference implementation, and bounds by
   equational reasoning with the `countQueries`/`cost` simp lemmas; state them with
   `Cslib.Query.UpperBound`/`Cslib.Query.LowerBound`.
-/

public section

open Cslib.Algorithms.Lean (TimeM)
open scoped Cardinal

namespace Cslib.FreeM

universe u v t w

variable {F : Type u → Type v} {α β : Type u}

/-- `TimeM.ret` distributes across `FreeM.liftM`. -/
@[simp]
theorem timeMRet_liftM {T : Type t} [AddMonoid T] (interp : {ι : Type u} → F ι → TimeM T ι)
    (p : FreeM F α) :
    (p.liftM interp).ret = Id.run (p.liftM fun i => pure (interp i).ret) :=
  Algorithms.Lean.TimeM.isMonadHom_pure_ret.map_freeMLiftM _ _

/-! ## Interpreters

All three interpreters (`eval`, `cost`, `countQueries`) are defined as `liftM` interpretations
into target monads, routing them through the universal property of the free monad rather
than direct pattern-match on `FreeM`'s constructors:

- `eval` interprets into `Id`.
- `cost` interprets into a `TimeM` accumulator monad (a value paired with a running cost in
  an arbitrary additive monoid).
- `countQueries` is `cost` with unit weight.

The pure and lift-then-bind simp lemmas (`eval_pure`, `eval_liftBind`, `cost_pure`,
`cost_liftBind`, `countQueries_pure`, `countQueries_liftBind`) all reduce by `rfl`, giving the
same proof ergonomics as direct pattern-match definitions while honouring the universal
property as the primary abstraction. -/

/-- Evaluate a program by answering each query using `oracle`.
Defined as `liftM` to `Id`, the canonical interpreter into pure values. -/
@[expose] def eval (oracle : {ι : Type u} → F ι → ι) (p : FreeM F α) : α :=
  Id.run <| p.liftM fun i => pure (oracle i)

/-- Weighted query cost in an additive monoid: each query has a cost given by `weight`,
accumulated along the oracle-determined path. Defined as `liftM` into `TimeM`. -/
@[expose] def cost {T : Type t} [AddMonoid T] (oracle : {ι : Type u} → F ι → ι)
    (weight : {ι : Type u} → F ι → T) (p : FreeM F α) : T :=
  TimeM.time <| p.liftM fun op => ⟨oracle op, weight op⟩

/-- Count the number of queries along the path determined by `oracle`.

This is deliberately a `def` with its own simp lemmas, rather than an abbreviation for
`cost oracle (fun _ => 1)`, so that goals display `countQueries`. -/
@[expose] def countQueries (oracle : {ι : Type u} → F ι → ι) (p : FreeM F α) : Nat :=
  cost oracle (fun _ => 1) p

/-! ### Simp lemmas for `eval` -/

@[simp] theorem eval_pure (oracle : {ι : Type u} → F ι → ι) (a : α) :
    eval oracle (pure a : FreeM F α) = a := rfl

@[simp] theorem eval_liftBind (oracle : {ι : Type u} → F ι → ι)
    {ι : Type u} (op : F ι) (cont : ι → FreeM F α) :
    eval oracle (FreeM.lift op >>= cont) = eval oracle (cont (oracle op)) := rfl

@[simp] theorem eval_lift (oracle : {ι : Type u} → F ι → ι) {ι : Type u} (op : F ι) :
    eval oracle (FreeM.lift op) = oracle op := rfl

@[simp] theorem eval_bind (oracle : {ι : Type u} → F ι → ι)
    (t : FreeM F α) (f : α → FreeM F β) :
    eval oracle (t >>= f) = eval oracle (f (eval oracle t)) := by
  simp [eval]

@[simp] theorem eval_map (oracle : {ι : Type u} → F ι → ι)
    (t : FreeM F α) (f : α → β) :
    eval oracle (f <$> t) = f (eval oracle t) := by
  simp [eval]

theorem isMonadHom_pure_eval (oracle : {ι : Type u} → F ι → ι) :
    IsMonadHom (FreeM F) Id (fun x => pure (x.eval oracle)) :=
  .mk' (eval_pure oracle) (eval_bind oracle)

/-! ### Simp lemmas for `cost` -/

@[simp] theorem cost_pure {T : Type t} [AddMonoid T] (oracle : {ι : Type u} → F ι → ι)
    (weight : {ι : Type u} → F ι → T) (a : α) :
    cost oracle weight (pure a : FreeM F α) = 0 := rfl

@[simp] theorem cost_liftBind {T : Type t} [AddMonoid T]
    (oracle : {ι : Type u} → F ι → ι) (weight : {ι : Type u} → F ι → T)
    {ι : Type u} (op : F ι) (cont : ι → FreeM F α) :
    cost oracle weight (FreeM.lift op >>= cont) =
      weight op + cost oracle weight (cont (oracle op)) := rfl

@[simp] theorem cost_lift {T : Type t} [AddMonoid T]
    (oracle : {ι : Type u} → F ι → ι) (weight : {ι : Type u} → F ι → T)
    {ι : Type u} (op : F ι) :
    cost oracle weight (FreeM.lift op) = weight op := by
  simp [cost]

@[simp] theorem cost_bind {T : Type t} [AddMonoid T] (oracle : {ι : Type u} → F ι → ι)
    (weight : {ι : Type u} → F ι → T) (t : FreeM F α) (f : α → FreeM F β) :
    cost oracle weight (t >>= f) =
      cost oracle weight t + cost oracle weight (f (eval oracle t)) := by
  simp [cost, eval]

@[simp] theorem cost_map {T : Type t} [AddMonoid T]
    (oracle : {ι : Type u} → F ι → ι) (weight : {ι : Type u} → F ι → T)
    (t : FreeM F α) (f : α → β) :
    cost oracle weight (f <$> t) = cost oracle weight t := by
  simp [cost]

/-! ### Simp lemmas for `countQueries` -/

@[simp] theorem countQueries_pure (oracle : {ι : Type u} → F ι → ι) (a : α) :
    countQueries oracle (pure a : FreeM F α) = 0 := rfl

@[simp] theorem countQueries_liftBind (oracle : {ι : Type u} → F ι → ι)
    {ι : Type u} (op : F ι) (cont : ι → FreeM F α) :
    countQueries oracle (FreeM.lift op >>= cont) =
      1 + countQueries oracle (cont (oracle op)) := rfl

@[simp] theorem countQueries_lift (oracle : {ι : Type u} → F ι → ι)
    {ι : Type u} (op : F ι) :
    countQueries oracle (FreeM.lift op) = 1 :=
  cost_lift _ _ _

@[simp] theorem countQueries_bind (oracle : {ι : Type u} → F ι → ι)
    (t : FreeM F α) (f : α → FreeM F β) :
    countQueries oracle (t >>= f) =
      countQueries oracle t + countQueries oracle (f (eval oracle t)) :=
  cost_bind oracle (fun _ => 1) t f

@[simp] theorem countQueries_map (oracle : {ι : Type u} → F ι → ι)
    (t : FreeM F α) (f : α → β) :
    countQueries oracle (f <$> t) = countQueries oracle t :=
  cost_map oracle (fun _ => 1) t f

theorem countQueries_eq_cost_one (oracle : {ι : Type u} → F ι → ι) (p : FreeM F α) :
    countQueries oracle p = cost oracle (fun _ => 1) p := rfl

@[simp↓]
theorem countQueries_ite (oracle : {ι : Type u} → F ι → ι) (P : Prop) [Decidable P]
    (p q : FreeM F α) :
    (if P then p else q).countQueries oracle =
      if P then p.countQueries oracle else q.countQueries oracle :=
  apply_ite (countQueries oracle) P p q

@[simp↓]
theorem countQueries_dite (oracle : {ι : Type u} → F ι → ι) (P : Prop) [Decidable P]
    (p : P → FreeM F α) (q : ¬P → FreeM F α) :
    (if h : P then p h else q h).countQueries oracle =
      if h : P then (p h).countQueries oracle else (q h).countQueries oracle :=
  apply_dite (countQueries oracle) P p q

/-! ## Combinatorial lower bound -/

section LowerBound

/-- A program making at most `k` queries on a finite family of oracles has at most
`r ^ k` distinct outputs if each query has at most `r` possible answers. The depth bound
only needs to hold on the given family, and different oracles may share an output. -/
theorem card_image_eval_le_pow [DecidableEq α] {r : ℕ} (hr : 0 < r)
    (h_card : ∀ {ρ : Type u}, F ρ → #ρ ≤ r)
    {ix : Type w} (p : FreeM F α) (S : Finset ix)
    (oracles : ix → ({ρ : Type u} → F ρ → ρ)) {k : ℕ}
    (hk : ∀ i ∈ S, p.countQueries (oracles i) ≤ k) :
    (S.image fun i => p.eval (oracles i)).card ≤ r ^ k := by
  classical
  induction p generalizing S k with
  | pure a =>
    refine le_trans (Finset.card_le_one.mpr ?_) (Nat.one_le_pow _ _ hr)
    simp
  | @lift_bind ρ op cont ih =>
    cases k with
    | zero =>
      have : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi => by
        simpa using hk i hi
      simp [this]
    | succ k =>
      have : Finite ρ :=
        Cardinal.mk_lt_aleph0_iff.mp ((h_card op).trans_lt Cardinal.natCast_lt_aleph0)
      let _ : Fintype ρ := Fintype.ofFinite ρ
      have hρ : Fintype.card ρ ≤ r := by
        simpa only [Cardinal.mk_fintype, Nat.cast_le] using h_card op
      -- Only oracles that answer `b` follow the continuation `cont b`.
      let fiber (b : ρ) := S.filter fun i => oracles i op = b
      let outputs (b : ρ) := (fiber b).image fun i => (cont b).eval (oracles i)
      have hsub : (S.image fun i => (FreeM.lift op >>= cont).eval (oracles i)) ⊆
          Finset.univ.biUnion outputs := by
        intro y hy
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
        exact Finset.mem_biUnion.mpr ⟨oracles i op, Finset.mem_univ _,
          Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩, rfl⟩⟩
      have hb (b : ρ) (_ : b ∈ Finset.univ) : (outputs b).card ≤ r ^ k := by
        apply ih b (S := fiber b)
        intro i hi
        obtain ⟨his, heq⟩ := Finset.mem_filter.mp hi
        have h : 1 + (cont (oracles i op)).countQueries (oracles i) ≤ k + 1 := hk i his
        rw [heq, Nat.add_comm 1] at h
        exact Nat.le_of_succ_le_succ h
      rw [pow_succ']
      exact (Finset.card_le_card hsub).trans
        ((Finset.card_biUnion_le_card_mul _ outputs _ hb).trans
          (Nat.mul_le_mul_right _ (by simpa using hρ)))

/-- If `n` oracles produce `n` distinct evaluation results from a `FreeM F α` program
whose every response type has cardinality at most `r` (and hence is finite), then some
oracle makes at least `⌈log_r n⌉` queries.

Apply the output bound at the largest query count in the family. -/
theorem exists_countQueries_ge_clog (r : Nat)
    (h_card : ∀ {ρ : Type u}, F ρ → #ρ ≤ r)
    (p : FreeM F α) {n : Nat}
    (oracles : Fin n → ({ρ : Type u} → F ρ → ρ))
    (hn : 0 < n)
    (h_inj : Function.Injective (fun i => p.eval (oracles i))) :
    ∃ i : Fin n, p.countQueries (oracles i) ≥ Nat.clog r n := by
  classical
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
    (fun i => p.countQueries (oracles i)) (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
  refine ⟨i, ?_⟩
  by_cases hr : r = 0
  · simp [hr]
  have h := card_image_eval_le_pow (Nat.pos_of_ne_zero hr) h_card p Finset.univ oracles hi
  rw [Finset.card_image_of_injective _ h_inj, Finset.card_univ, Fintype.card_fin] at h
  exact Nat.clog_le_of_le_pow h

end LowerBound

end Cslib.FreeM
