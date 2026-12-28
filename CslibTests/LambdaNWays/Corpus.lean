/-
Copyright (c) 2026 Alex Korbonits. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Korbonits
-/

import CslibTests.LambdaNWays.Basic

/-! # The `lambda-n-ways` normalization tests

Each check below normalizes every term of a `.lam` file with Cslib's locally nameless λ-terms and
compares the result with the term recorded in the matching `.nf.lam` file. Every such pair of
files in [`lambda-n-ways`](https://github.com/sweirich/lambda-n-ways) is covered; see
`Basic.lean` for the harness and `lams/README.md` for the provenance of the data.

A failing check reports the offending term, what it normalized to and what was expected, and
fails elaboration of this file.
-/

set_option linter.hashCommand false
-- Reading the vendored corpus files is the point of this module.
set_option linter.style.includeStr false

namespace CslibTests.LambdaNWays

/-- `#check_corpus "X"` checks every term of `lams/X.lam` against the corresponding term of
`lams/X.nf.lam`. -/
macro "#check_corpus " name:str : command =>
  `(#eval run $name (checkCorpus (include_str "lams" / ($name ++ ".lam"))
    (include_str "lams" / ($name ++ ".nf.lam"))))

/-! ## Small terms

`full` and `full-2` place a diverging subterm where a normal-order strategy never needs it,
so an implementation that evaluates too eagerly loops instead of failing. `id` and `lazy` are
short chains of identity functions. -/

#check_corpus "full"

#check_corpus "full-2"

#check_corpus "id"

#check_corpus "lazy"

/-! ## Terms that have caught bugs

Terms that revealed a bug in one or another implementation upstream. Most of them apply a
term under several binders that shadow each other, which is where an off-by-one in the handling
of de Bruijn indices shows up. -/

#check_corpus "t1"

#check_corpus "t2"

#check_corpus "t3"

#check_corpus "t4"

#check_corpus "t5"

#check_corpus "t6"

#check_corpus "t7"

#check_corpus "tests"

#check_corpus "regression1"

/-! ## Constructed terms

Terms built to stress one specific behaviour. `capture10` substitutes, at increasing depth,
a term with a free variable that could be captured: a substitution that is not capture-avoiding
gets these wrong. The other three families each perform a single substitution for a free variable
at an incrementally greater binding depth. -/

#check_corpus "capture10"

#check_corpus "constructed10"

#check_corpus "constructed20"

#check_corpus "adjust"

#check_corpus "adjustb"

/-! ## Increasing numbers of substitutions

Random terms whose normalization performs exactly one, two, three and four substitutions,
100 terms per file. -/

#check_corpus "onesubst"

#check_corpus "twosubst"

#check_corpus "threesubst"

#check_corpus "foursubst"

/-! ## Random terms

Randomly generated well-scoped terms, 100 per file (5 for the `random25-*` files), of
increasing depth. Normalizing these performs a large number of substitutions and is the main
source of coverage here. -/

#check_corpus "random"

#check_corpus "random2"

#check_corpus "random15"

#check_corpus "random16"

#check_corpus "random17"

#check_corpus "random18"

#check_corpus "random19"

#check_corpus "random20"

#check_corpus "random25"

#check_corpus "random25-19"

#check_corpus "random25-20"

#check_corpus "random35"

#check_corpus "lams100"

/-! ## A single large term

The term of `lennart.lam` computes `6! = sum [1..37] + 17` over a Scott encoding of the naturals,
written with `let`. Normalizing it takes about 4000 β-steps and some 120000 substitutions. The two
sides are equal (`720 = 703 + 17`), so the normal form `\x0.\x1.x1` is the file's own
`True = \f.\t.t`. The comment in the vendored `lennart.nf.lam` calls it false because it reads the
term in the usual Church convention, which is the opposite of the file's. -/

#eval run "lennart" (checkTerm (include_str "lams" / "lennart.lam")
  (include_str "lams" / "lennart.nf.lam"))

end CslibTests.LambdaNWays
