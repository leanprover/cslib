/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Cslib.Foundations.RelationAlgebra.IntegralAtomStructure
public import Lean.Elab.ConfigEval

/-!
# Constructing integral atom structures from cycles

This module provides the `integral_cycles%` term elaborator, which allows
constructing a finite integral relation algebra from its diversity cycles using
the ordinary notation found in the literature.
-/

namespace Cslib.RelationAlgebra.IntegralAtom

@[expose] public section

variable {α β : Type*}

theorem CycleClosure.mem_orbit_of_isDiversity {g : Set (Cycle α β)} {c : Cycle α β}
    (h : CycleClosure g c) (hc : c.IsDiversity) :
    c ∈ g ∨ c.left ∈ g ∨ c.right ∈ g ∨ c.right.left ∈ g ∨ c.left.right ∈ g ∨
      c.left.right.left ∈ g := by
  induction h with
  | of h => exact .inl h
  | id x => exact absurd rfl hc.2.1
  | @left c _ ih =>
    have : c.IsDiversity := by grind [Cycle.left]
    grind [Cycle.right_left_right]
  | @right c _ ih =>
    have : c.IsDiversity := by grind [Cycle.right]
    grind [Cycle.right_left_right]

variable [DecidableEq α] [DecidableEq β]

/-- Test identity cycles directly to avoid some generator searches. -/
def memCycleClosure (g : Finset (Cycle α β)) (r u t : IntegralAtom α β) : Bool :=
  if r = one then u = t else if u = one then r = t else if t = one then u = conv r
  else
    -- a diversity cycle is in the closure exactly when a generator is in its orbit
    let c : Cycle α β := (r, u, t)
    c ∈ g || c.left ∈ g || c.right ∈ g || c.right.left ∈ g || c.left.right ∈ g ||
      c.left.right.left ∈ g

theorem memCycleClosure_iff {g : Finset (Cycle α β)} (hd : ∀ c ∈ g, c.IsDiversity) :
    memCycleClosure g r u t = true ↔ CycleClosure (g : Set (Cycle α β)) (r, u, t) := by
  unfold memCycleClosure
  split_ifs with hr hu ht
  · have := (CycleClosure.id (g := g) (conv u)).left.right
    grind [Cycle.left, Cycle.right, CycleClosure.id_cycle_left]
  · grind [cycleClosure_one_iff]
  · have := (CycleClosure.id (g := g) (conv r)).left
    grind [Cycle.left, CycleClosure.id_cycle_conv]
  · have := fun h : CycleClosure (g : Set (Cycle α β)) (r, u, t) =>
      h.mem_orbit_of_isDiversity ⟨hr, hu, ht⟩
    grind [→ CycleClosure.left, → CycleClosure.right, CycleClosure.of]

variable [Fintype α] [Fintype β]

/-- A slightly optimized check for cycle associativity. -/
def checkAssoc (g : Finset (Cycle α β)) : Bool :=
  let diversity := Finset.univ.erase (one : IntegralAtom α β)
  let product r u := Finset.univ.filter fun p => memCycleClosure g r u p
  let memLeftProduct r u t p := (product r u).sup fun q => memCycleClosure g q t p
  (diversity ×ˢ diversity ×ˢ diversity).inf fun (r, u, t) =>
    (product u t).inf fun q => (product r q).inf (memLeftProduct r u t)

theorem lawfulAtomStructure_of_checkAssoc (g : Finset (Cycle α β))
    (hd : g.inf (fun c => decide c.IsDiversity) = true)
    (ha : checkAssoc g = true) :
    LawfulAtomStructure (ofCycles (g : Set (Cycle α β))) := by
  -- the hypothesis is a fold because bounded quantification over a `Finset` is slow to `decide`
  replace hd : ∀ c ∈ g, c.IsDiversity := fun c hc =>
    of_decide_eq_true ((Finset.inf_eq_top_iff _ _).mp hd c hc)
  apply lawfulAtomStructure_ofCycles _ _ hd
  intro r q p u t hrq hut
  rcases eq_or_ne r one with rfl | hr
  · use u, hrq.id_cycle_left hd ▸ hut
    rw [← conv_conv u]
    exact (CycleClosure.id (conv u)).left.right
  rcases eq_or_ne u one with rfl | hu
  · exact ⟨r, hut.id_cycle_left hd ▸ hrq, .id r⟩
  rcases eq_or_ne t one with rfl | ht
  · exact ⟨p, .id p, hut.id_cycle_right hd ▸ hrq⟩
  have hassoc := (Finset.inf_eq_top_iff _ _).mp ha (r, u, t) (by simp [hr, hu, ht])
  simp [↓Finset.inf_eq_top_iff, ↓Finset.sup_eq_top_iff, memCycleClosure_iff hd] at hassoc
  simpa [and_comm] using hassoc q hut p hrq

/-- A tactic to automate proofs of `LawfulAtomStructure`. This is a lightly optimized default that
downstream users may choose to overwrite with an alternative since this is a macro. -/
macro (name := integralCyclesLawful) "integral_cycles_lawful" : tactic =>
  `(tactic| exact lawfulAtomStructure_of_checkAssoc _ (by decide +kernel) (by decide +kernel))

end

public meta section

open Lean Elab Term Meta Parser Tactic

/-- Options for `integral_cycles%`. -/
structure IntegralCyclesConfig where
  /-- Names of symmetric diversity atoms. -/
  symm : Array Name := #[]
  /-- Names of one representative from each pair of nonsymmetric atoms. -/
  nsymm : Array Name := #[]

/-- Elaborate an atom name. -/
private def elabIntegralCycleNames (item : ConfigEval.ConfigItem) : TermElabM (Array Name) := do
  item.checkNotBool
  match item.value with
  | `($name:ident) => return #[name.getId]
  | `([$names,*]) => names.getElems.mapM fun name => do
      unless name.raw.isIdent do throwErrorAt name "expected an atom name"
      return name.raw.getId
  | value => ConfigEval.evalTermOrExprWithElab ⟨value⟩

private declare_term_config_elab elabIntegralCyclesConfig IntegralCyclesConfig where
  option symm := fun cfg item => return { cfg with symm := ← elabIntegralCycleNames item }
  option nsymm := fun cfg item => return { cfg with nsymm := ← elabIntegralCycleNames item }

/-- A single integral cycle. -/
syntax integralCycle := "(" ident ("~")? "," ident ("~")? "," ident ("~")? ")"

/--
The `integral_cycles%` term elaborator constructs an integral atom structure from cycle generators.
You must specify symmetric diversity atoms with `(symm := [a, ...])` and one representative of each
pair of nonsymmetric atoms with `(nsymm := [b, ...])`. Either may be omitted and for single atoms
`(symm := a)` is also accepted. All atom names must be distinct across both options.

After these options, list cycles as space-separated triples with `(r, s, t)` for `t ≤ r * s`,
and use postfix `~` for converse. Only diversity atoms appear in these triples: the elaborator
inserts all identity cycles automatically and calculates the closure. -/
elab (name := integralCycles) "integral_cycles%" cfg:optConfig cycles:integralCycle* : term => do
  let config ← elabIntegralCyclesConfig cfg (logExceptions := false)
  let mut names : NameSet := ∅
  for name in config.symm ++ config.nsymm do
    if names.contains name then throwErrorAt cfg "duplicate atom name '{name}'"
    names := names.insert name
  let α := mkApp (mkConst ``Fin) (mkNatLit config.symm.size)
  let β := mkApp (mkConst ``Fin) (mkNatLit config.nsymm.size)
  let atom (ref : Ident) (isConverse : Bool) : TermElabM Expr := do
    let name := ref.getId
    if let some i := config.symm.findFinIdx? (· == name) then
      return mkApp3 (mkConst ``IntegralAtom.symm [.zero, .zero]) α β (toExpr i)
    if let some i := config.nsymm.findFinIdx? (· == name) then
      return mkApp4 (mkConst ``IntegralAtom.nsymm [.zero, .zero]) α β (toExpr i) (toExpr isConverse)
    throwErrorAt ref "undeclared atom '{name}'"
  let cycleType := mkApp2 (mkConst ``Cycle [.zero, .zero]) α β
  let mut cycleTerms := #[]
  for cycle in cycles do
    let `(integralCycle| ($r $[~%$rc]?, $s $[~%$sc]?, $t $[~%$tc]?)) := cycle
      | throwUnsupportedSyntax
    let r ← atom r rc.isSome
    let s ← atom s sc.isSome
    let t ← atom t tc.isSome
    let cycle ← mkAppM ``Prod.mk #[r, ← mkAppM ``Prod.mk #[s, t]]
    cycleTerms := cycleTerms.push cycle
  -- build the same term as the `{c₁, ..., cₙ}` notation, so that it is in simp normal form
  let finsetType ← mkAppM ``Finset #[cycleType]
  let mut cycles ← match cycleTerms.back? with
    | none => mkAppOptM ``EmptyCollection.emptyCollection #[finsetType, none]
    | some cycle => mkAppOptM ``Singleton.singleton #[cycleType, finsetType, none, cycle]
  for cycle in cycleTerms.pop.reverse do cycles ← mkAppM ``Insert.insert #[cycle, cycles]
  mkAppM ``ofCycles #[← mkAppM ``SetLike.coe #[cycles]]

end

end Cslib.RelationAlgebra.IntegralAtom
