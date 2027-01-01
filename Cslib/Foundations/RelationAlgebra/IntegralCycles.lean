/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Cslib.Foundations.RelationAlgebra.IntegralAtomStructure
public meta import Lean.Elab.ConfigEval
public meta import Qq
public import Lean.Elab.ConfigEval
public import Qq

/-!
# Constructing integral atom structures from cycles

This module provides the `integral_cycles%` term elaborator, which allows
constructing a finite integral relation algebra from its diversity cycles using
the ordinary notation found in the literature.
-/

namespace Cslib.RelationAlgebra.IntegralAtom

@[expose] public section

variable {α β : Type*}

variable [DecidableEq α] [DecidableEq β]

/-- Test identity cycles directly to avoid some generator searches. -/
def memCycles (g : Finset (Cycle α β)) (r u t : IntegralAtom α β) : Bool :=
  if r = one then u = t else if u = one then r = t else if t = one then u = conv r
  else
    -- a diversity cycle is in the closure exactly when a generator is in its orbit
    let c : Cycle α β := (r, u, t)
    c ∈ g || c.left ∈ g || c.right ∈ g || c.right.left ∈ g || c.left.right ∈ g ||
      c.left.right.left ∈ g

theorem memCycles_iff {g : Finset (Cycle α β)} :
    memCycles g r u t = true ↔ CycleClosure (g : Set (Cycle α β)) (r, u, t) := by
  unfold memCycles
  split_ifs with hr hu ht
  · grind [cycleClosure_one_left]
  · grind [cycleClosure_one_right]
  · grind [cycleClosure_one_conv]
  · grind [cycleClosure_iff_of_isDiversity]

instance (g : Finset (Cycle α β)) (c : Cycle α β) : Decidable (c ∈ (ofCycles g).cycles) :=
  decidable_of_iff _ memCycles_iff

variable [Fintype α] [Fintype β]

/-- A slightly optimized check for cycle associativity. -/
def checkAssoc (g : Finset (Cycle α β)) : Bool :=
  let diversity := Finset.univ.erase (one : IntegralAtom α β)
  let product r u := Finset.univ.filter fun p => memCycles g r u p
  let memLeftProduct r u t p := (product r u).sup fun q => memCycles g q t p
  (diversity ×ˢ diversity ×ˢ diversity).inf fun (r, u, t) =>
    (product u t).inf fun q => (product r q).inf (memLeftProduct r u t)

private theorem inf_eq_true {ι : Type*} {s : Finset ι} {f : ι → Bool} :
    s.inf f = true ↔ ∀ i ∈ s, f i = true :=
  Finset.inf_eq_top_iff f s

private theorem sup_eq_true {ι : Type*} {s : Finset ι} {f : ι → Bool} :
    s.sup f = true ↔ ∃ i ∈ s, f i = true :=
  Finset.sup_eq_top_iff

theorem checkAssoc_iff {g : Finset (Cycle α β)} :
    checkAssoc g = true ↔ LawfulAtomStructure (ofCycles (g : Set (Cycle α β))) := by
  constructor
  · simp [checkAssoc, inf_eq_true, sup_eq_true, memCycles_iff]
    grind [lawfulAtomStructure_ofCycles]
  · rintro ⟨assoc, -, -, -⟩
    simp [checkAssoc, inf_eq_true, sup_eq_true, memCycles_iff] at assoc ⊢
    grind

instance (g : Finset (Cycle α β)) :
    Decidable (LawfulAtomStructure (ofCycles (g : Set (Cycle α β)))) :=
  decidable_of_bool (checkAssoc g) checkAssoc_iff

/-- A tactic to automate proofs of `LawfulAtomStructure`. This is a lightly optimized default that
downstream users may choose to overwrite with an alternative since this is a macro. -/
macro (name := integralCyclesLawful) "integral_cycles_lawful" : tactic =>
  `(tactic| (change LawfulAtomStructure (ofCycles _); decide +kernel))

end

public meta section

open Lean Elab Term Meta Parser Tactic Qq

/-- Options for `integral_cycles%`. -/
structure IntegralCyclesConfig where
  /-- Names of symmetric diversity atoms. -/
  symm : Array Ident := #[]
  /-- Names of one representative from each pair of nonsymmetric atoms. -/
  nsymm : Array Ident := #[]

/-- Elaborate an atom name. -/
private def elabIntegralCycleNames (item : ConfigEval.ConfigItem) : TermElabM (Array Ident) := do
  item.checkNotBool
  match item.value with
  | `($name:ident) => return #[name]
  | `([$names,*]) => names.getElems.mapM fun name => do
      unless name.raw.isIdent do throwErrorAt name "expected an atom name"
      return ⟨name.raw⟩
  | value => throwErrorAt value "expected an atom name or a list of atom names"

private declare_term_config_elab elabIntegralCyclesConfig IntegralCyclesConfig where
  option symm := fun cfg item => return { cfg with symm := ← elabIntegralCycleNames item }
  option nsymm := fun cfg item => return { cfg with nsymm := ← elabIntegralCycleNames item }

private def elabIntegralAtom (config : IntegralCyclesConfig) (ns nn : Q(ℕ)) (ref : Ident)
    (conv? : Option Syntax) : TermElabM Q(IntegralAtom (Fin $ns) (Fin $nn)) := do
  let name := ref.getId
  if let some i := config.symm.findFinIdx? (·.getId == name) then
    if let some tk := conv? then
      throwErrorAt tk "symmetric atom '{name}' cannot be marked with `~`"
    have i : Q(Fin $ns) := toExpr i
    return q(IntegralAtom.symm $i)
  if let some i := config.nsymm.findFinIdx? (·.getId == name) then
    have i : Q(Fin $nn) := toExpr i
    have d : Q(Bool) := toExpr conv?.isSome
    return q(IntegralAtom.nsymm $i $d)
  throwErrorAt ref "undeclared atom '{name}'"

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
elab (name := integralCycles) "integral_cycles%" cfg:optConfig
    cycles:(colGt integralCycle)* : term => do
  let config ← elabIntegralCyclesConfig cfg (logExceptions := false)
  let mut names : NameSet := ∅
  for name in config.symm ++ config.nsymm do
    if names.contains name.getId then throwErrorAt name "duplicate atom name '{name.getId}'"
    names := names.insert name.getId
  have ns : Q(ℕ) := mkNatLit config.symm.size
  have nn : Q(ℕ) := mkNatLit config.nsymm.size
  let atom := elabIntegralAtom config ns nn
  let mut cycleTerms : Array Q(Cycle (Fin $ns) (Fin $nn)) := #[]
  for c in cycles do
    let `(integralCycle| ($r $[~%$rc]?, $s $[~%$sc]?, $t $[~%$tc]?)) := c | throwUnsupportedSyntax
    let r ← atom r rc
    let s ← atom s sc
    let t ← atom t tc
    cycleTerms := cycleTerms.push q(($r, $s, $t))
  let mut finset : Q(Finset (Cycle (Fin $ns) (Fin $nn))) := match cycleTerms.back? with
    | none => q(∅)
    | some cycle => q({$cycle})
  for cycle in cycleTerms.pop.reverse do finset := q(insert $cycle $finset)
  return q(ofCycles (α := Fin $ns) (β := Fin $nn) $finset)

end

end Cslib.RelationAlgebra.IntegralAtom
