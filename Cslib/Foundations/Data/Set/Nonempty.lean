/-
Copyright (c) 2026 Fabrizio Montesi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Montesi
-/

module

public import Cslib.Init
public import Mathlib.Data.Set.Insert

/-! # Nonempty sets

API for the type `{S : Set α // S.Nonempty}` of nonempty sets.
-/

@[expose] public section

namespace Set

variable {α : Type*}

/-- Singletons are nonempty sets. -/
instance instSingletonNonempty : Singleton α {S : Set α // S.Nonempty} where
  singleton a := ⟨{a}, singleton_nonempty a⟩

@[simp, grind =]
theorem val_singleton_nonempty (a : α) : ({a} : {S : Set α // S.Nonempty}).val = {a} := rfl

end Set
