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

instance [DecidableEq α] [DecidableEq β] (g : Set (Cycle α β)) [DecidablePred (· ∈ g)] :
    DecidablePred (CycleClosure g) := by
  intro c
  let (d : Cycle α β) : Decidable (∃ x, d = (x, one, x)) := by
    obtain ⟨r, u, t⟩ := d
    exact decidable_of_iff (u = one ∧ t = r) (by simp [Prod.mk.injEq])
  by_cases h : ∃ d ∈ c.orbit, d ∈ g ∨ ∃ x, d = (x, one, x)
  · apply isTrue
    obtain ⟨d, hd, hbase⟩ := h
    suffices CycleClosure g d by grind [Cycle.orbit, → CycleClosure.left, → CycleClosure.right]
    obtain hg | ⟨x, rfl⟩ := hbase
    · exact .of hg
    · exact .id x
  · apply isFalse
    contrapose h with hc
    induction hc with
    | @of d hg => exact ⟨d, Cycle.mem_orbit_self d, .inl hg⟩
    | id x => exact ⟨(x, one, x), Cycle.mem_orbit_self (x, one, x), .inr ⟨x, rfl⟩⟩
    | left _ ih | right _ ih =>
      obtain ⟨d, hd, hbase⟩ := ih
      exact ⟨d, by simpa using hd, hbase⟩

variable [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β]

def checkAssoc (g : Finset (Cycle α β)) : Bool :=
  let diversity := Finset.univ.erase (one : IntegralAtom α β)
  let product r u := Finset.univ.filter fun p => CycleClosure (g : Set (Cycle α β)) (r, u, p)
  let memLeftProduct r u t p := (product r u).sup fun q => decide (CycleClosure ↑g (q, t, p))
  (diversity ×ˢ diversity ×ˢ diversity).inf fun (r, u, t) =>
    (product u t).inf fun q => (product r q).inf (memLeftProduct r u t)

theorem lawfulAtomStructure_of_checkAssoc (g : Finset (Cycle α β))
    (hd : decide (∀ c ∈ g, c.IsDiversity))
    (ha : checkAssoc g) :
    LawfulAtomStructure (ofCycles (g : Set (Cycle α β))) := by
  simp only [decide_eq_true_eq] at hd
  apply lawfulAtomStructure_ofCycles _ _ hd
  intro r q p u t hrq hut
  rcases eq_or_ne r one with rfl | hr
  · refine ⟨u, hrq.id_cycle_left hd ▸ hut, ?_⟩
    rw [← conv_conv u]
    exact (CycleClosure.id (conv u)).left.right
  rcases eq_or_ne u one with rfl | hu
  · exact ⟨r, hut.id_cycle_left hd ▸ hrq, .id r⟩
  rcases eq_or_ne t one with rfl | ht
  · exact ⟨p, .id p, hut.id_cycle_right hd ▸ hrq⟩
  have hassoc := (Finset.inf_eq_top_iff _ _).mp ha (r, u, t) (by simp [hr, hu, ht])
  simp [↓Finset.inf_eq_top_iff, ↓Finset.sup_eq_top_iff] at hassoc
  simpa [and_comm] using hassoc q hut p hrq

/-- A tactic to automate proofs of `LawfulAtomStructure`. This is not particularly optimized
default of the `integral_cycles%` elaborator. As a macro, downstream callers may overwrite
with a more efficient implementation. -/
macro (name := integralCyclesLawful) "integral_cycles_lawful" : tactic =>
  `(tactic| exact lawfulAtomStructure_of_checkAssoc _ (by decide +kernel) (by decide +kernel))

end

public meta section

open Lean Elab Term Meta Parser Tactic

/-- Options for `integral_cycles%`. -/
structure IntegralCyclesConfig where
  /-- Automatically derive a `LawfulAtomStructure` instance, true by default. -/
  lawful : Bool := true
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

/--
The `integral_cycles%` term elaborator constructs an integral atom structure from cycle generators.
You must specify symmetric diversity atoms with `(symm := [a, ...])` and one representative of each
pair of nonsymmetric atoms with `(nsymm := [b, ...])`. Either may be omitted and for single atoms
`(symm := a)` is also accepted. All atom names must be distinct across both options.

After these options, list cycles as space-separated  triples with `(r, s, t)` for `t ≤ r * s`,
and use postfix `~` for converse. Only diversity atoms appear in these triples: the elaborator
inserts all identity cycles automatically and calculates the closure.

By default, this attempts to register a `LawfulAtomStructure` instance using the
`integral_cycles_lawful` tactic. This may be disabled by passing `-lawful` or swapped
out with another tactic implementation by overwriting the macro.
-/
syntax (name := integralCycles) "integral_cycles%" optConfig
  ("(" ident ("~")? "," ident ("~")? "," ident ("~")? ")")* : term

/-- Elaborate an `IntegralAtom` from `integral_cycles%`. -/
private def IntegralCyclesConfig.atomExpr (config : IntegralCyclesConfig)
    (α β : Expr) (ref : Ident) (isConverse : Bool) : TermElabM Expr := do
  let name := ref.getId
  if let some i := config.symm.findFinIdx? (· == name) then
    return mkApp3 (mkConst ``IntegralAtom.symm [.zero, .zero]) α β (toExpr i)
  if let some i := config.nsymm.findFinIdx? (· == name) then
    return mkApp4 (mkConst ``IntegralAtom.nsymm [.zero, .zero]) α β (toExpr i) (toExpr isConverse)
  throwErrorAt ref "undeclared atom '{name}'"

/-- Elaborate `integral_cycles%`. -/
@[term_elab integralCycles]
def elabIntegralCycles : TermElab := fun stx expectedType? => do
  let `(integral_cycles% $cfg:optConfig $[($r $[~%$rc]?, $s $[~%$sc]?, $t $[~%$tc]?)]*) := stx
    | throwUnsupportedSyntax
  let config ← elabIntegralCyclesConfig cfg (logExceptions := false)
  let mut names : NameSet := ∅
  for name in config.symm ++ config.nsymm do
    if names.contains name then throwErrorAt cfg "duplicate atom name '{name}'"
    names := names.insert name
  let α := mkApp (mkConst ``Fin) (mkNatLit config.symm.size)
  let β := mkApp (mkConst ``Fin) (mkNatLit config.nsymm.size)
  let cycleType := mkApp2 (mkConst ``Cycle [.zero, .zero]) α β
  let mut cycleTerms := #[]
  for r in r, rc in rc, s in s, sc in sc, t in t, tc in tc do
    let r ← config.atomExpr α β r rc.isSome
    let s ← config.atomExpr α β s sc.isSome
    let t ← config.atomExpr α β t tc.isSome
    let cycle ← mkAppM ``Prod.mk #[r, ← mkAppM ``Prod.mk #[s, t]]
    cycleTerms := cycleTerms.push cycle
  let mut cycles := mkApp (mkConst ``Finset.empty [.zero]) cycleType
  for cycle in cycleTerms.reverse do cycles ← mkAppM ``Insert.insert #[cycle, cycles]
  let atoms ← mkAppM ``ofCycles #[← mkAppM ``SetLike.coe #[cycles]]
  let result ← ensureHasType expectedType? atoms
  if config.lawful then
    let type ← mkAppM ``LawfulAtomStructure #[atoms]
    let proof ← withoutErrToSorry <| withSynthesize <| elabTermEnsuringType
      (← `(by integral_cycles_lawful)) type
    let inst ← mkAuxLemma [] type (← instantiateMVars proof)
    unless ← isInstance inst do addInstance inst .global (eval_prio default)
  return result

end

end Cslib.RelationAlgebra.IntegralAtom
