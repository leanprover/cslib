/-
Copyright (c) 2026 Chris Anto Fröschl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Anto Fröschl
-/

import Cslib.Languages.LambdaCalculus.LocallyNameless.Untyped.LeftmostReduction
import Cslib.Languages.LambdaCalculus.LocallyNameless.Untyped.Properties
import Cslib.Languages.LambdaCalculus.Named.Untyped.Basic

/-! # Certified normal forms

Implements a normalizer accompanied by a soundness proof.

## Main results

* `nf_sound`: the normalizer only takes `⭢βᶠ` steps.
* `certify_all`: a successful Boolean `check` proves `Normalizes cases`, so every test case
  reduces to its expected β-normal form.
-/

namespace CslibTests.LambdaNWays

open Cslib LambdaCalculus.LocallyNameless.Untyped Term

abbrev LNT := LambdaCalculus.LocallyNameless.Untyped.Term ℕ
abbrev NT := LambdaCalculus.Named.Untyped.Term ℕ

/-- Named to locally nameless: a binder `λx. m` closes `x` in the translation of `m`. -/
def toLN : NT → LNT
  | .var x => .fvar x
  | .app m n => .app (toLN m) (toLN n)
  | .abs x m => .abs (toLN m ^* x)

/-- Every input of `cases` reduces to its expected normal form (being β-normal). -/
def Normalizes (cases : List (NT × NT)) : Prop :=
  ∀ p ∈ cases, toLN p.1 ↠βᶠ toLN p.2 ∧ BetaNormal (toLN p.2)

/-- One more than the largest free variable: the first fresh variable for `nf`. -/
def freshVar : LNT → ℕ
  | .bvar _ => 0
  | .fvar x => x + 1
  | .abs m => freshVar m
  | .app m n => max (freshVar m) (freshVar n)

/-- Every free variable of `t` is below `v`, so `v` is fresh for `t`. -/
def Below (v : ℕ) (t : LNT) : Prop := ∀ y ∈ t.fv, y < v

/-- How `nf` contracts a redex `(λ. m) n`.
With a fresh variable both methods give the same term (`Contract.apply_eq`), so checking the
corpus with each tests both `open'` and `subst`. -/
inductive Contract
  /-- Fill the hole of `m` with `n` directly. -/
  | open'
  /-- Fill the hole of `m` with a fresh variable, then substitute `n` for it. -/
  | subst

/-- Contract the redex `(λ. m) n` with the given method, using `x` as the fresh variable. -/
def Contract.apply : Contract → ℕ → LNT → LNT → LNT
  | .open', _, m, n => m ^ n
  | .subst, x, m, n => (m ^ fvar x)[x := n]

/-- Weak head normal form, with `v` fresh: contract the head redex until there is none.
The fuel only bounds the recursion (needed since untyped lambda terms). -/
def whnf (c : Contract) (v : ℕ) : (fuel : ℕ) → LNT → Option LNT
  | 0, _ => none
  | k + 1, .app f a =>
    match whnf c v k f with
    -- the head reduces to an abstraction: contract and continue
    | some (.abs b) => whnf c v k (c.apply v b a)
    -- the head reduces to a non-abstraction: no head redex is left
    | some f' => some (.app f' a)
    | none => none
  -- variables and abstractions are already in weak head normal form
  | _ + 1, t => some t

/-- Normal form in normal order, with `v` fresh:
first the weak head normal form, then each subterm once.
Under a binder the body is opened with `v`, and `v + 1` is the next fresh variable. -/
def nf (c : Contract) : (fuel : ℕ) → ℕ → LNT → Option LNT
  | 0, _, _ => none
  -- open the body with the fresh `v`, normalize it, then bind `v` again
  | k + 1, v, .abs b => do
    let b' ← nf c k (v + 1) (b ^ fvar v)
    pure (.abs (b' ^* v))
  | k + 1, v, .app f a =>
    match whnf c v k f with
    -- the head reduces to an abstraction: contract and continue
    | some (.abs b) => nf c k v (c.apply v b a)
    -- no head redex: normalize both sides
    | some f' => do
      let f'' ← nf c k v f'
      let a' ← nf c k v a
      pure (.app f'' a')
    | none => none
  -- variables are already normal
  | _ + 1, _, t => some t

/-- The Boolean test for one contraction method: `e` has no redex, and `nf` takes `t` to `e`. -/
def check (c : Contract) (fuel : ℕ) (t e : LNT) : Bool :=
  countRedexes e == 0 && nf c fuel (freshVar t) t == some e

private lemma lc_toLN (m : NT) : LC (toLN m) := by
  induction m with
  | var => exact .fvar _
  | app _ _ ihm ihn => exact .app ihm ihn
  | abs x _ ih => exact open_abs_lc (N := fvar x) (by rwa [open', close, close_open x _ 0 ih])

private lemma below_freshVar (m : LNT) : Below (freshVar m) m := by
  intro x h
  induction m with grind [fv, freshVar]

/-- Reduction adds no free variables, so a bound on them survives it. -/
private lemma below_steps {v : ℕ} {t r : LNT} (h : t ↠βᶠ r) (hv : Below v t) : Below v r := by
  induction h with
  | refl => exact hv
  | tail _ hs ih => exact fun y hy => ih y (FullBeta.step_not_fv hs hy)

/-- Opening a body with `v` adds only `v` itself, so `v + 1` is the next fresh variable. -/
private lemma below_open {v : ℕ} {b : LNT} (hv : Below v (.abs b)) :
    Below (v + 1) (b ^ fvar v) := by
  intro y hy
  have := open_preserve_not_fvar 0 b (fvar v)
  grind [Below, fv, open']

private lemma below_app {v : ℕ} {f a : LNT} (hv : Below v (.app f a)) : Below v f ∧ Below v a := by
  simp_all [Below, fv]

private lemma lc_open {m : LNT} (h : LC (.abs m)) (x : ℕ) : LC (m ^ fvar x) := by
  grind [lcAt_iff_LC, lcAt_open_fvar_iff_lcAt, LcAt]

/-- Reduction keeps terms locally closed. -/
private lemma lc_of_steps {m m' : LNT} (h : m ↠βᶠ m') (hm : LC m) : LC m' := by
  rcases FullBeta.steps_lc_or_rfl h with ⟨_, h⟩ | rfl <;> assumption

/-- With `x` fresh, both methods give the usual contraction `m ^ n`. -/
private lemma Contract.apply_eq (c : Contract) {x : ℕ} {m : LNT} (n : LNT) (hx : x ∉ m.fv) :
    c.apply x m n = m ^ n := by
  cases c
  · rfl
  · exact (subst_intro _ _ _ hx).symm

/-- Contracting the head redex `(λ. b) a` reached from `f a`: the reduction and its result. -/
private lemma steps_redex {c : Contract} {v : ℕ} {f a b : LNT} (hf : LC f) (ha : LC a)
    (hv : Below v (.app f a)) (hfb : f ↠βᶠ .abs b) :
    Term.app f a ↠βᶠ c.apply v b a ∧ LC (c.apply v b a) ∧ Below v (c.apply v b a) := by
  have hb := lc_of_steps hfb hf
  have hvb := below_steps hfb (below_app hv).1
  have hstep : Term.app (.abs b) a ⭢βᶠ c.apply v b a := by
    rw [Contract.apply_eq c (m := b) a fun h => lt_irrefl _ (hvb _ h)]
    exact .base (.beta hb ha)
  have hsteps := (FullBeta.redex_app_l_cong hfb ha).tail hstep
  exact ⟨hsteps, FullBeta.step_lc_r hstep, below_steps hsteps hv⟩

/-- `whnf` reduces by full beta reduction. -/
private theorem whnf_sound {c : Contract} {v k : ℕ} {t r : LNT} (hlc : LC t) (hv : Below v t)
    (h : whnf c v k t = some r) : t ↠βᶠ r := by
  induction k generalizing t r with
  | zero => simp [whnf] at h
  | succ k ih =>
    match t, hlc with
    | .app f a, .app hf ha =>
      simp only [whnf] at h
      split at h
      · next b hw =>
        obtain ⟨hs, hlc', hv'⟩ := steps_redex (c := c) hf ha hv (ih hf (below_app hv).1 hw)
        exact hs.trans (ih hlc' hv' h)
      · next f' _ hw =>
        cases h
        exact FullBeta.redex_app_l_cong (ih hf (below_app hv).1 hw) ha
      · cases h
    | .bvar _, _ | .fvar _, _ | .abs _, _ =>
      cases h
      rfl

/-- `nf` reduces by full beta reduction. -/
theorem nf_sound {c : Contract} {k v : ℕ} {t r : LNT} (hlc : LC t) (hv : Below v t)
    (h : nf c k v t = some r) : t ↠βᶠ r := by
  induction k generalizing v t r with
  | zero => simp [nf] at h
  | succ k ih =>
    match t, hlc with
    | .abs b, hlc =>
      simp only [nf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨b', hs, rfl⟩ := h
      have := FullBeta.redex_abs_close (x := v) (ih (lc_open hlc _) (below_open hv) hs)
      rwa [← close, ← open_close_var v b fun h => lt_irrefl _ (hv _ h)] at this
    | .app f a, .app hf ha =>
      obtain ⟨hvf, hva⟩ := below_app hv
      simp only [nf] at h
      split at h
      · next b hw =>
        obtain ⟨hs, hlc', hv'⟩ := steps_redex (c := c) hf ha hv (whnf_sound hf hvf hw)
        exact hs.trans (ih hlc' hv' h)
      · next f' _ hw =>
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at h
        obtain ⟨f'', hf'', a', ha', rfl⟩ := h
        have hff' := whnf_sound hf hvf hw
        have hlcf' := lc_of_steps hff' hf
        have h1 := ih hlcf' (below_steps hff' hvf) hf''
        exact (FullBeta.redex_app_l_cong (hff'.trans h1) ha).trans
          (FullBeta.redex_app_r_cong (ih ha hva ha') (lc_of_steps h1 hlcf'))
      · cases h
    | .bvar _, _ | .fvar _, _ =>
      cases h
      rfl

/-- For a locally closed `t`, a successful `check` proves that `t` reduces to the β-normal
form `e`. -/
theorem certify {c : Contract} {fuel : ℕ} {t e : LNT} (hlc : LC t)
    (h : check c fuel t e = true) : t ↠βᶠ e ∧ BetaNormal e := by
  obtain ⟨hn, he⟩ := by simpa [check] using h
  exact ⟨nf_sound hlc (below_freshVar t) he, hn⟩

/-- `certify` for a list of named test cases at once. The proof needs only `.open'`.
Asking for `.subst` as well makes the build also test `subst`. -/
theorem certify_all {fuel : ℕ} {cases : List (NT × NT)}
    (h : ∀ c, (cases.all fun p => check c fuel (toLN p.1) (toLN p.2)) = true) :
    Normalizes cases :=
  fun p hp => certify (lc_toLN _) (List.all_eq_true.mp (h .open') p hp)

end CslibTests.LambdaNWays
