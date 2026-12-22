/-
Copyright (c) 2025 Jesse Alama. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Alama
-/

module -- shake: keep-downstream, shake: keep-all

public import Cslib.Foundations.Lint.Basic
public import Batteries.Linter.Misc
public import Mathlib.Init
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Common
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.TypeStar
public import Cslib.Tactic.GrindAttrs
public import Cslib.Tactic.Membership

/-!
# CSLib Initialization

This is the root file in CSLib: it is imported by virtually *all* CSLib files.
For this reason, the imports of this file are carefully curated.

Similar to Mathlib.Init, this file imports linters that should be active by default
throughout the CSLib library.
-/
