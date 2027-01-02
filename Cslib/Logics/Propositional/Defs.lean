/-
Copyright (c) 2025 Thomas Waring. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Waring
-/

module

public import Cslib.Foundations.Logic.Operators

/-! # Propositions and theories

## Main definitions

- `Proposition` : the type of propositions over a given type of atom.
- `IsIntuitionistic` : an inference system on `Proposition Atom` is intuitionistic if it
derives the principle of explosion.
- `IsClassical` : an inference is classical if it derives double negation elimination.
- `Proposition.subst` : replace `atom x` in a `A : Proposition Atom` with `f x`, for a function
  `f : Atom → Proposition Atom'`. This induces a monad structure on `Proposition`, with
  `pure := Proposition.atom`.

## Notation

We instantiate the notation classes `HasAnd`, `HasOr`, `HasImpl`, `HasNot`, `Bot` and `Top` for
`Proposition Atom` to give access to, respectively, the notations `∧, ∨, →`, `¬`, `⊥` and `⊤` for
propositional connectives.

## References

* [J. Avigad, *Mathematical Logic and Computation*][Avigad2022]
-/

@[expose] public section

universe u

variable {Atom : Type u} [DecidableEq Atom]

namespace Cslib.Logic.PL

/-- Propositions. -/
inductive Proposition (Atom : Type u) : Type u where
  /-- Propositional atoms -/
  | atom (x : Atom)
  /-- Falsum. -/
  | falsum
  /-- Conjunction -/
  | and (a b : Proposition Atom)
  /-- Disjunction -/
  | or (a b : Proposition Atom)
  /-- Implication -/
  | imp (a b : Proposition Atom)
deriving DecidableEq

namespace Proposition

instance instBotProposition : Bot (Proposition Atom) := ⟨.falsum⟩
/-- We view negation as a defined connective ¬A := A → ⊥ -/
abbrev neg : Proposition Atom → Proposition Atom := (Proposition.imp · ⊥)

/-- A fixed choice of a derivable proposition (of course any two are equivalent). -/
abbrev verum : Proposition Atom := imp ⊥ ⊥

instance instTopProposition : Top (Proposition Atom) := ⟨.verum⟩

instance : HasAnd (Proposition Atom) := ⟨.and⟩
instance : HasOr (Proposition Atom) := ⟨.or⟩
instance : HasImp (Proposition Atom) := ⟨.imp⟩
instance : HasNot (Proposition Atom) := ⟨.neg⟩

omit [DecidableEq Atom]

-- this is tagged with `membership` for autoParams mixing `A → ⊥` and `¬A`, is there a better way?
@[grind =, scoped membership =, simp] lemma not_def (A : Proposition Atom) : (A → ⊥) = ¬ A := rfl
@[grind =, simp] lemma falsum_def : (falsum : Proposition Atom) = ⊥ := rfl
@[grind =, simp] lemma and_def (A B : Proposition Atom) : A.and B = (A ∧ B) := rfl
@[grind =, simp] lemma or_def (A B : Proposition Atom) : A.or B = (A ∨ B) := rfl
@[grind =, simp] lemma imp_def (A B : Proposition Atom) : A.imp B = (A → B) := rfl

end Proposition

/-- Substitute each atom in a proposition for a proposition, possibly changing the atomic
language. -/
def Proposition.subst {Atom Atom' : Type*} (f : Atom → Proposition Atom') :
    Proposition Atom → Proposition Atom'
  | atom x => f x
  | falsum => falsum
  | and A B => (A.subst f) ∧ (B.subst f)
  | or A B => (A.subst f) ∨ (B.subst f)
  | imp A B => (A.subst f) → (B.subst f)

-- This is probably a lawful monad, but that doesn't seem to be important.
instance : Monad Proposition where
  pure := .atom
  bind A f := A.subst f

/-- The empty collection of axioms corresponds to intuitionistic propositional logic. -/
abbrev IPL (Atom : Type u) : Set (Proposition Atom) := ∅

/-- Classical logic adds double negation elimination. -/
abbrev CPL (Atom : Type u) : Set (Proposition Atom) := {¬¬A → A | A : Proposition Atom}

omit [DecidableEq Atom] in
@[scoped membership .]
lemma dne_mem_cpl (A : Proposition Atom) : (¬¬A → A) ∈ CPL Atom := ⟨A, rfl⟩

/-- The axiom system consisting of instances of LEM. -/
def LEM (Atom : Type u) : Set (Proposition Atom) := {A ∨ ¬ A | A : Proposition Atom}

omit [DecidableEq Atom] in
@[scoped membership .]
lemma mem_lem (A : Proposition Atom) : (A ∨ ¬ A) ∈ LEM Atom := ⟨A, rfl⟩

/-- The axiom system consisting of instances of Peirce's law. -/
def Peirce (Atom : Type u) : Set (Proposition Atom) :=
  {((A → B) → A) → A | (A : Proposition Atom) (B : Proposition Atom)}

omit [DecidableEq Atom] in
@[scoped membership .]
lemma mem_peirce (A B : Proposition Atom) : (((A → B) → A) → A) ∈ Peirce Atom := ⟨A, B, rfl⟩

/-- Contexts are finsets of propositions. -/
abbrev Ctx (Atom) := Finset (Proposition Atom)

/-- Map a context along a substitution. -/
@[reducible] -- unfolded so `membership` can discharge side goals using `Finset` lemmas
def Ctx.subst {Atom Atom' : Type*} [DecidableEq Atom'] (f : Atom → Proposition Atom') :
    Ctx Atom → Ctx Atom' := Finset.image (·.subst f)

/-- Sequents \{A₁, ..., Aₙ\} ⊢ B. -/
abbrev Sequent {Atom} := Ctx Atom × Proposition Atom

@[inherit_doc Sequent]
scoped notation Γ:60 " ⊢ " A => (⟨Γ, A⟩ : Sequent)

end Cslib.Logic.PL
