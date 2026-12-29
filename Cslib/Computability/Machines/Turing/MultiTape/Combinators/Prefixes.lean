/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module

public import Cslib.Init
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.List.Infix

/-!
# Shared prefix utilities for `AlmostConstant` and `Match`

This utility module defines `encPrefixes` and proves the membership lemmas used by both
combinators. `AlmostConstant` tracks the input read so far, and `Match` tracks the output
of the tag machine. Both can stop tracking a word once it leaves the finite set of prefixes,
since appending more bits cannot bring it back.
-/

@[expose] public section

namespace Turing.MultiTapeTM

variable {α : Type*} {encIn : α ↪ List Bool} {S : Finset α}

/-- Prefixes of the encodings of elements of `S`. The initial prefix `[]` is included even
when `S` is empty. -/
def encPrefixes (encIn : α ↪ List Bool) (S : Finset α) : Finset (List Bool) :=
  insert [] (S.biUnion fun a => (encIn a).inits.toFinset)

/-- A stored prefix is empty or extends to the encoding of an element of `S`. -/
lemma mem_encPrefixes_iff {p : List Bool} :
    p ∈ encPrefixes encIn S ↔ p = [] ∨ ∃ a ∈ S, p <+: encIn a := by
  simp only [encPrefixes, Finset.mem_insert, Finset.mem_biUnion, List.mem_toFinset, List.mem_inits]

/-- Every prefix of a code word in the chosen set belongs to `encPrefixes`. -/
lemma mem_encPrefixes {p : List Bool} {a : α} (ha : a ∈ S) (h : p <+: encIn a) :
    p ∈ encPrefixes encIn S :=
  mem_encPrefixes_iff.mpr (.inr ⟨a, ha, h⟩)

/-- The set of stored prefixes is closed under taking prefixes. -/
lemma prefix_mem_encPrefixes {p q : List Bool} (h : p ∈ encPrefixes encIn S) (hq : q <+: p) :
    q ∈ encPrefixes encIn S := by
  rcases mem_encPrefixes_iff.mp h with rfl | ⟨a, ha, hp⟩
  · exact mem_encPrefixes_iff.mpr (.inl (List.prefix_nil.mp hq))
  · exact mem_encPrefixes ha (hq.trans hp)

end Turing.MultiTapeTM
