/-
Copyright (c) 2025 Fabrizio Montesi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Montesi, Kenny Lau
-/

module -- shake: keep-downstream

public import Cslib.Init
public import Mathlib.Algebra.Order.Ring.Unbundled.Rat
public import Mathlib.Algebra.Ring.Rat
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Preimage
public import Mathlib.Order.SuccPred.Nat
public import Lean.Elab.ConfigEval
public import Qq

/-! Computable chacterization of infinite types. -/

namespace Cslib

@[expose] public section

universe u

/-- A type `α` has a computable `fresh` function if it is always possible, for any finite set
of `α`, to compute a fresh element not in the set. -/
class HasFresh (α : Type u) where
  /-- Given a finite set, returns an element not in the set. -/
  fresh : Finset α → α
  /-- Proof that `fresh` returns a fresh element for its input set. -/
  fresh_notMem (s : Finset α) : fresh s ∉ s

attribute [grind <=] HasFresh.fresh_notMem

/-- An existential version of the `HasFresh` typeclass. This is useful for the sake of brevity
in proofs. -/
theorem HasFresh.fresh_exists {α : Type u} [HasFresh α] (s : Finset α) : ∃ a, a ∉ s :=
  ⟨fresh s, fresh_notMem s⟩

export HasFresh (fresh fresh_notMem fresh_exists)

/-- `HasFresh α` implies a computably infinite type. -/
instance HasFresh.to_infinite (α : Type u) [HasFresh α] : Infinite α := by
  apply Infinite.of_not_fintype
  rintro ⟨elems, _⟩
  grind [fresh_notMem elems]

/-- All infinite types have an associated (at least noncomputable) fresh function.
This, in conjunction with `HasFresh.to_infinite`, characterizes `HasFresh`. -/
noncomputable instance (α : Type u) [Infinite α] : HasFresh α where
  fresh s := Infinite.exists_notMem_finset s |>.choose
  fresh_notMem s := by grind

open Finset in
/-- Construct a fresh element from an embedding of `ℕ` using `Nat.find`. -/
@[implicit_reducible]
def HasFresh.ofNatEmbed {α : Type u} [DecidableEq α] (e : ℕ ↪ α) : HasFresh α where
  fresh s := e (Nat.find (p := fun n ↦ e n ∉ s) ⟨(s.preimage e e.injective.injOn).max.succ,
    fun h ↦ not_lt_of_ge (le_max <| mem_preimage.2 h) (WithBot.lt_succ _)⟩)
  fresh_notMem s := Nat.find_spec (p := fun n ↦ e n ∉ s) _

/-- Construct a fresh element given a function `f` with `x < f x`. -/
@[implicit_reducible]
def HasFresh.ofSucc {α : Type u} [Inhabited α] [SemilatticeSup α] (f : α → α) (hf : ∀ x, x < f x) :
    HasFresh α where
  fresh s := if hs : s.Nonempty then f (s.sup' hs id) else default
  fresh_notMem s h := if hs : s.Nonempty
    then not_le_of_gt (hf (s.sup' hs id)) <| by rw [dite_eq_left hs] at h; exact s.le_sup' id h
    else hs ⟨_, h⟩

/-- `ℕ` has a computable fresh function. -/
instance : HasFresh ℕ :=
  .ofSucc (· + 1) Nat.lt_add_one

/-- `ℤ` has a computable fresh function. -/
instance : HasFresh ℤ :=
  .ofSucc (· + 1) Int.lt_succ

/-- `ℚ` has a computable fresh function. -/
instance : HasFresh ℚ :=
  .ofSucc (· + 1) fun x ↦ lt_add_of_pos_right x one_pos

/-- If `α` has a computable fresh function, then so does `Finset α`. -/
instance {α : Type u} [DecidableEq α] [HasFresh α] : HasFresh (Finset α) :=
  .ofSucc (fun s ↦ insert (fresh s) s) fun s ↦ Finset.ssubset_insert <| fresh_notMem s

/-- If `α` is inhabited, then `Multiset α` has a computable fresh function. -/
instance {α : Type u} [DecidableEq α] [Inhabited α] : HasFresh (Multiset α) :=
  .ofSucc (fun s ↦ default ::ₘ s) fun _ ↦ Multiset.lt_cons_self _ _

/-- `ℕ → ℕ` has a computable fresh function. -/
instance : HasFresh (ℕ → ℕ) :=
  .ofSucc (fun f x ↦ f x + 1) fun _ ↦ Pi.lt_def.2 ⟨fun _ ↦ Nat.le_succ _, 0, Nat.lt_succ_self _⟩

end

public meta section

open Lean Elab Term Meta Parser Tactic

/-- Configuration for the `free_union` term elaborator. -/
structure FreeUnionConfig where
  /-- For `free_union Var`, include all `x : Var`. Defaults to true. -/
  singleton : Bool := true
  /-- For `free_union Var`, include all `xs : Finset Var`. Defaults to true. -/
  finset : Bool := true

/-- Elaborate a FreeUnionConfig. -/
declare_term_config_elab elabFreeUnionConfig FreeUnionConfig

/--
  Given a `DecidableEq Var` instance, this elaborator automatically constructs
  the union of any variables, finite sets of variables, and optionally the
  results of provided functions mapping to variables. This is configurable with
  optional boolean boolean arguments `singleton` and `finset`.

  As an example, consider the following:

  ```
  variable (x : ℕ) (xs : Finset ℕ) (var : String)

  def f (_ : String) : Finset ℕ := {1, 2, 3}
  def g (_ : String) : Finset ℕ := {4, 5, 6}

  -- info: ∅ ∪ {x} ∪ xs : Finset ℕ
  #check free_union ℕ

  -- info: ∅ ∪ {x} ∪ xs ∪ f var ∪ g var : Finset ℕ
  #check free_union [f, g] ℕ

  info: ∅ ∪ xs : Finset ℕ
  #check free_union -singleton ℕ

  -- info: ∅ ∪ {x} : Finset ℕ
  #check free_union -finset ℕ

  -- info: ∅ : Finset ℕ
  #check free_union -singleton -finset ℕ
  ```
-/
syntax (name := freeUnion) "free_union" optConfig (" [" (term,*) "]")? term : term

open Qq

set_option linter.style.emptyLine false in
/-- Elaborator for `free_union`. -/
@[term_elab freeUnion]
def HasFresh.freeUnion : TermElab := fun stx _ => do
  match stx with
  | `(free_union $cfg $[[$maps,*]]? $var:term) =>
    let cfg ← elabFreeUnionConfig cfg

    -- the type of our variables
    let var ← elabType var
    let dl ← getDecLevel var
    have α : Q(Type dl) := var

    -- maps to variables
    let maps := maps.map (·.getElems) |>.getD #[]
    let mut maps ← maps.mapM (elabTerm · none)

    -- singleton variables
    if cfg.singleton then
      maps := maps.push q(Singleton.singleton : $α → Finset $α)

    -- any finite sets
    if cfg.finset then
      maps := maps.push q((·) : Finset $α → Finset $α)

    let mut finsets : Array Q(Finset $α) := #[]

    for ldecl in ← getLCtx do
      if !ldecl.isImplementationDetail then
        let local_type ← ldecl.toExpr |> inferType >=> whnf
        for map in maps do
          if let Expr.forallE _ dom _ _ := ← inferType map then
            if ← isDefEq local_type dom then
              finsets := finsets.push (map.betaRev #[ldecl.toExpr])

    let _dec : Q(DecidableEq $α) ← synthInstanceQ q(DecidableEq $α)
    let union := finsets.foldl (fun a b : Q(Finset $α) => q($a ∪ $b)) q(∅)

    return union
  | _ => throwUnsupportedSyntax

end

end Cslib
