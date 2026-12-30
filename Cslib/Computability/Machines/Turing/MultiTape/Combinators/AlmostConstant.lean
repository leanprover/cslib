/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module

public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic

import Cslib.Computability.Machines.Turing.MultiTape.Space.TransformsWithinCells
import Mathlib.Data.Fintype.Sum

/-!
# Complexity of Almost Constant Functions

A function `f : α → β` that is constant except for a finite number of arguments is computable in
constant time and zero space: the machine reads the encoded input while remembering the prefix it
has seen so far. After a finite number of steps it either reaches the end of the input or a point
where the prefix cannot be extended to the encoding of one of the finitely many exceptions. In both
cases, it emits the corresponding output one symbol at a time.

This result also holds for functions whose domain is already finite.

## Main Results

* `encodedComputableInTimeAndSpace_of_finite`: Every function on a finite type is computable in
    constant time and zero space, relative to any encoding.
* `encodedComputableInTimeAndSpace_of_exists_finite_ne`: Every function that is constant except
    for a finite number of arguments is computable in constant time and zero space, relative to any
    encoding.
* `encodedComputableInTimeAndSpace_of_const`: Every constant function is computable in constant
    time and zero space, relative to any encoding.
* `encodedComputableInTimeAndSpace_almostConstTime` and
    `encodedComputableInTimeAndSpace_finiteFunTime`: The same with explicit time bounds.

-/

namespace Turing.MultiTapeTM

section AlmostConstFun

/-! ## The machine computing a function that is constant outside a finite set

The machine `almostConstTM encIn encOut f S out` computes `f`, provided that the encoded output
of `f` is the fixed Boolean string `out` outside of the finite set `S`. -/

variable {α β : Type*} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} {f : α → β}
  {S : Finset α} {out : List Bool}

/-- The prefixes of the encodings of the elements of a finite set `S`, together with the empty list.

The empty list has to be added explicitly for the case where `S` is empty: `almostConstTM` uses
the elements of this set as its states while reading the input, so the set has to contain the
starting state `[]` even if there is nothing to distinguish. -/
def encPrefixes (encIn : α ↪ List Bool) (S : Finset α) : Finset (List Bool) :=
  insert [] (S.biUnion fun a => (encIn a).inits.toFinset)

lemma mem_encPrefixes {p : List Bool} {a : α} (ha : a ∈ S) (h : p <+: encIn a) :
    p ∈ encPrefixes encIn S := by
  simp only [encPrefixes, Finset.mem_insert, Finset.mem_biUnion, List.mem_toFinset, List.mem_inits]
  exact Or.inr ⟨a, ha, h⟩

/-- The set of prefixes is closed under taking prefixes. -/
lemma prefix_mem_encPrefixes {p q : List Bool} (h : p ∈ encPrefixes encIn S) (hq : q <+: p) :
    q ∈ encPrefixes encIn S := by
  simp only [encPrefixes, Finset.mem_insert, Finset.mem_biUnion, List.mem_toFinset,
    List.mem_inits] at h ⊢
  rcases h with rfl | ⟨a, ha, hp⟩
  · exact Or.inl (List.prefix_nil.mp hq)
  · exact Or.inr ⟨a, ha, hq.trans hp⟩

/-- The suffixes of the default output and of the encoded values of `f` on `S`. -/
def outSuffixes (encOut : β ↪ List Bool) (f : α → β) (S : Finset α) (out : List Bool) :
    Finset (List Bool) :=
  out.tails.toFinset ∪ S.biUnion fun a => (encOut (f a)).tails.toFinset

lemma suffix_out_mem_outSuffixes {w : List Bool} (h : w <:+ out) :
    w ∈ outSuffixes encOut f S out := by
  simp only [outSuffixes, Finset.mem_union, List.mem_toFinset, List.mem_tails]
  exact Or.inl h

lemma mem_outSuffixes {w : List Bool} {a : α} (ha : a ∈ S) (h : w <:+ encOut (f a)) :
    w ∈ outSuffixes encOut f S out := by
  simp only [outSuffixes, Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset, List.mem_tails]
  exact Or.inr ⟨a, ha, h⟩

/-- The set of suffixes is closed under taking suffixes. -/
lemma suffix_mem_outSuffixes {v w : List Bool} (h : w ∈ outSuffixes encOut f S out) (hv : v <:+ w) :
    v ∈ outSuffixes encOut f S out := by
  simp only [outSuffixes, Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset,
    List.mem_tails] at h ⊢
  rcases h with h | ⟨a, ha, h⟩
  · exact Or.inl (hv.trans h)
  · exact Or.inr ⟨a, ha, hv.trans h⟩

lemma tail_mem_outSuffixes {w : List Bool} (h : w ∈ outSuffixes encOut f S out) :
    w.tail ∈ outSuffixes encOut f S out :=
  suffix_mem_outSuffixes h (List.tail_suffix w)

/-- If the encoded output is the default output outside of `S`, then every encoded output occurs
among the suffixes. -/
lemma encOut_mem_outSuffixes (h : ∀ a ∉ S, encOut (f a) = out) (a : α) :
    encOut (f a) ∈ outSuffixes encOut f S out := by
  by_cases ha : a ∈ S
  · exact mem_outSuffixes ha (List.suffix_refl _)
  · rw [h a ha]
    exact suffix_out_mem_outSuffixes (List.suffix_refl _)

/-- The states of the machine `almostConstTM`: either the prefix of the input read so far, or the
part of the output that still has to be emitted. -/
abbrev AlmostConstState (encIn : α ↪ List Bool) (encOut : β ↪ List Bool) (f : α → β)
    (S : Finset α) (out : List Bool) : Type :=
  {p : List Bool // p ∈ encPrefixes encIn S} ⊕ {w : List Bool // w ∈ outSuffixes encOut f S out}

open scoped Classical in
/-- The function `f`, transported along the encodings of its domain and codomain: it maps the
encoding of an element of `S` to the encoding of its value under `f`, and every other list to the
default output. -/
noncomputable def encodedFun (encIn : α ↪ List Bool) (encOut : β ↪ List Bool) (f : α → β)
    (S : Finset α) (out : List Bool) (p : List Bool) : List Bool :=
  if h : ∃ a ∈ S, encIn a = p then encOut (f h.choose) else out

@[simp]
lemma encodedFun_enc {a : α} (ha : a ∈ S) :
    encodedFun encIn encOut f S out (encIn a) = encOut (f a) := by
  have hex : ∃ a' ∈ S, encIn a' = encIn a := ⟨a, ha, rfl⟩
  rw [encodedFun, dite_eq_left_of_eq_true (eq_true hex), encIn.injective hex.choose_spec.2]

@[simp]
lemma encodedFun_enc_of_notMem {a : α} (ha : a ∉ S) :
    encodedFun encIn encOut f S out (encIn a) = out := by
  have hex : ¬ ∃ a' ∈ S, encIn a' = encIn a := by
    rintro ⟨a', ha', h⟩
    exact ha (encIn.injective h ▸ ha')
  rw [encodedFun, dite_eq_right_of_eq_false (eq_false hex)]

lemma encodedFun_mem_outSuffixes (p : List Bool) :
    encodedFun encIn encOut f S out p ∈ outSuffixes encOut f S out := by
  rw [encodedFun]
  split
  · next h => exact mem_outSuffixes h.choose_spec.1 (List.suffix_refl _)
  · exact suffix_out_mem_outSuffixes (List.suffix_refl _)

open scoped Classical in
/-- The machine computing a function that is constant outside of `S`. It has no work tapes.

While reading the input it remembers the prefix read so far. Once this prefix cannot be extended
to the encoding of an element of `S` anymore, or the blank behind the input is reached, it
switches to the state that holds the encoded output, which it then emits one symbol per step
before halting. -/
noncomputable def almostConstTM (encIn : α ↪ List Bool) (encOut : β ↪ List Bool) (f : α → β)
    (S : Finset α) (out : List Bool) :
    MultiTapeTM 0 Bool (AlmostConstState encIn encOut f S out) :=
  ofTr (Sum.inl ⟨[], by simp [encPrefixes]⟩) fun q input _ =>
    match q with
    | Sum.inl p =>
      match input with
      | some b =>
        if h : p.val ++ [b] ∈ encPrefixes encIn S then
          ⟨.pos, Fin.elim0, none, some (Sum.inl ⟨p.val ++ [b], h⟩)⟩
        else
          ⟨0, Fin.elim0, none,
            some (Sum.inr ⟨out, suffix_out_mem_outSuffixes (List.suffix_refl out)⟩)⟩
      | none =>
        ⟨0, Fin.elim0, none,
          some (Sum.inr ⟨encodedFun encIn encOut f S out p.val,
            encodedFun_mem_outSuffixes p.val⟩)⟩
    | Sum.inr w =>
      ⟨0, Fin.elim0, w.val.head?,
        if w.val = [] then none
        else some (Sum.inr ⟨w.val.tail, tail_mem_outSuffixes w.property⟩)⟩

/-- Emit the remaining word one symbol per step, then halt on the empty suffix. -/
lemma runsWithinCells_write {input : List Bool} (pos : Fin (input.length + 2)) (o : List Bool)
    {w : List Bool} (hw : w ∈ outSuffixes encOut f S out) :
    (almostConstTM encIn encOut f S out).RunsWithinCells
      ⟨some (.inr ⟨w, hw⟩), pos, nofun, nofun, o⟩
      ⟨none, pos, nofun, nofun, o ++ w⟩ (w.length + 1) Fin.elim0 := by
  induction w generalizing o with
  | nil =>
    refine .single (mem_stepRel_iff.mpr ?_) nofun nofun
    rw [step_of_state rfl]
    apply Cfg.ext_zero_tapes <;> simp [almostConstTM, Action.apply]
  | cons b w ih =>
    have h := ih (o ++ [b]) (tail_mem_outSuffixes hw)
    rw [List.append_assoc] at h
    refine .head (mem_stepRel_iff.mpr ?_) nofun h
    rw [step_of_state rfl]
    apply Cfg.ext_zero_tapes <;> simp [almostConstTM, Action.apply]

/-- A constant time bound for the machine `almostConstTM`. -/
@[expose]
public def almostConstTime (encIn : α ↪ List Bool) (encOut : β ↪ List Bool) (f : α → β)
    (S : Finset α) (out : List Bool) : ℕ :=
  2 + out.length + S.sup fun a => (encIn a).length + (encOut (f a)).length

lemma length_le_sup_of_mem_encPrefixes {p : List Bool} (h : p ∈ encPrefixes encIn S) :
    p.length ≤ S.sup fun a => (encIn a).length + (encOut (f a)).length := by
  simp only [encPrefixes, Finset.mem_insert, Finset.mem_biUnion, List.mem_toFinset,
    List.mem_inits] at h
  rcases h with rfl | ⟨a, ha, hp⟩
  · simp
  · have hsup : (encIn a).length + (encOut (f a)).length ≤
        S.sup fun a => (encIn a).length + (encOut (f a)).length :=
      Finset.le_sup (f := fun a => (encIn a).length + (encOut (f a)).length) ha
    have := hp.length_le
    omega

/-- At each stored prefix there is time to switch to writing, emit the result and halt. -/
lemma read_write_time_le (h : ∀ a ∉ S, encOut (f a) = out) (a : α) {j : ℕ}
    (hj : j ≤ (encIn a).length) (hmem : (encIn a).take j ∈ encPrefixes encIn S) :
    j + 1 + ((encOut (f a)).length + 1) ≤ almostConstTime encIn encOut f S out := by
  unfold almostConstTime
  by_cases ha : a ∈ S
  · have := Finset.le_sup (f := fun b => (encIn b).length + (encOut (f b)).length) ha
    omega
  · have hlen := length_le_sup_of_mem_encPrefixes (encOut := encOut) (f := f) hmem
    rw [List.length_take_of_le hj] at hlen
    rw [h a ha]
    omega

/-- After reading a stored prefix of length `j`, reach the writing phase with enough time
left to emit the result and halt. -/
lemma reaches_write (h : ∀ a ∉ S, encOut (f a) = out) (a : α) {j : ℕ}
    (hj : j ≤ (encIn a).length) (hmem : (encIn a).take j ∈ encPrefixes encIn S) :
    ∃ (pos : Fin ((encIn a).length + 2)) (t : ℕ),
      j + t + ((encOut (f a)).length + 1) ≤ almostConstTime encIn encOut f S out ∧
      (almostConstTM encIn encOut f S out).RunsWithinCells (input := encIn a)
        ⟨some (.inl ⟨(encIn a).take j, hmem⟩), ⟨1 + j, by omega⟩, fun _ _ => none, fun _ => 0, []⟩
        ⟨some (.inr ⟨encOut (f a), encOut_mem_outSuffixes h a⟩), pos, nofun, nofun, []⟩
        t Fin.elim0 := by
  induction hj using Nat.decreasingInduction with
  | self =>
    refine ⟨⟨1 + (encIn a).length, by omega⟩, 1, read_write_time_le h a le_rfl hmem,
      .single (mem_stepRel_iff.mpr ?_) nofun nofun⟩
    rw [step_of_state rfl, inputSymbol_eq_none_of_boundary (.inr (by simp [Nat.add_comm]))]
    have hdec : encodedFun encIn encOut f S out (encIn a) = encOut (f a) := by
      by_cases ha : a ∈ S <;> simp [ha, h]
    apply Cfg.ext_zero_tapes <;> simp [almostConstTM, Action.apply, hdec]
  | of_succ j hj ih =>
    -- Continue reading only if the next bit extends the prefix to another stored prefix.
    by_cases hnext : (encIn a).take (j + 1) ∈ encPrefixes encIn S
    · obtain ⟨pos, t, ht, hr⟩ := ih hnext
      refine ⟨pos, t + 1, by omega, .head (mem_stepRel_iff.mpr ?_) nofun hr⟩
      rw [step_of_state rfl, inputSymbolInner j rfl hj]
      simp only [almostConstTM, tr_ofTr, List.take_concat_get' _ _ hj, hnext, ↓reduceDIte]
      exact Cfg.ext_zero_tapes rfl (moveInputPos_pos_of_ne_right _ (by dsimp; omega)) rfl
    · have ha : a ∉ S := fun ha => hnext (mem_encPrefixes ha ((encIn a).take_prefix _))
      refine ⟨⟨1 + j, by omega⟩, 1, read_write_time_le h a hj.le hmem,
        .single (mem_stepRel_iff.mpr ?_) nofun nofun⟩
      rw [step_of_state rfl, inputSymbolInner j rfl hj]
      apply Cfg.ext_zero_tapes <;>
        simp [almostConstTM, Action.apply, List.take_concat_get' _ _ hj, hnext, h a ha]

/-- The machine `almostConstTM` computes `f` in at most `almostConstTime` steps and no space. -/
lemma computesFunInTimeAndSpace_almostConstTM (h : ∀ a ∉ S, encOut (f a) = out) :
    (almostConstTM encIn encOut f S out).ComputesFunInTimeAndSpace encIn encOut f
      (fun _ => almostConstTime encIn encOut f S out) (fun _ => 0) := by
  intro a
  obtain ⟨pos, t, ht, hr⟩ := reaches_write (encIn := encIn) h a (Nat.zero_le _)
    (by simp [encPrefixes])
  have hw := runsWithinCells_write (encIn := encIn) (input := encIn a) pos []
    (encOut_mem_outSuffixes h a)
  exact computesInTimeAndSpace_iff_transformsWithinCells.mpr
    ⟨⟨pos, nofun, nofun, encOut (f a)⟩, Fin.elim0,
      (hr.trans hw).mono (by simpa using ht) le_rfl, rfl, by simp⟩

end AlmostConstFun

section Results

variable {α β : Type*} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}

/-- Every function whose encoded output is constant outside of a finite set is computable in time
`almostConstTime` and zero space. -/
public theorem computableInTimeAndSpace_almostConstTime
    (f : α → β) (S : Finset α) (out : List Bool) (h : ∀ a ∉ S, encOut (f a) = out) :
    ComputableInTimeAndSpace f encIn encOut
      (fun _ => almostConstTime encIn encOut f S out) (fun _ => 0) :=
  ⟨0, AlmostConstState encIn encOut f S out, inferInstance,
    almostConstTM encIn encOut f S out, computesFunInTimeAndSpace_almostConstTM h⟩

/-- Every almost constant function is computable in constant time and zero space. -/
public theorem computableInTimeAndSpace_of_exists_finite_ne
    {f : α → β} (h : ∃ b : β, {a : α | f a ≠ b}.Finite) :
    ∃ c, ComputableInTimeAndSpace f encIn encOut (fun _ => c) (fun _ => 0) := by
  obtain ⟨b, hb⟩ := h
  refine ⟨_, computableInTimeAndSpace_almostConstTime f hb.toFinset (encOut b) ?_⟩
  intro a ha
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at ha
  rw [ha]

/-- Every constant function is computable in constant time and zero space. -/
public theorem computableInTimeAndSpace_of_const {α β : Type*}
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} (b : β) :
    ∃ c, ComputableInTimeAndSpace (Function.const α b) encIn encOut
      (fun _ => c) (fun _ => 0) :=
  computableInTimeAndSpace_of_exists_finite_ne ⟨b, by simp⟩

/-- A constant time bound for functions on a finite type. -/
@[expose]
public noncomputable def finiteFunTime {α β : Type*} [Finite α] (encIn : α ↪ List Bool)
    (encOut : β ↪ List Bool) (f : α → β) : ℕ :=
  haveI := Fintype.ofFinite α
  almostConstTime encIn encOut f Finset.univ []

/-- Every function on a finite type is computable in time `finiteFunTime` and zero space. -/
public theorem computableInTimeAndSpace_finiteFunTime {α β : Type*} [Finite α]
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} (f : α → β) :
    ComputableInTimeAndSpace f encIn encOut
      (fun _ => finiteFunTime encIn encOut f) (fun _ => 0) :=
  computableInTimeAndSpace_almostConstTime f (@Finset.univ α (Fintype.ofFinite α)) []
    fun a ha => absurd (@Finset.mem_univ α (Fintype.ofFinite α) a) ha

/-- Every function on a finite type is computable in constant time and zero space. -/
public theorem computableInTimeAndSpace_of_finite {α β : Type*} [Finite α]
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    (f : α → β) :
    ∃ c, ComputableInTimeAndSpace f encIn encOut (fun _ => c) (fun _ => 0) :=
  ⟨_, computableInTimeAndSpace_finiteFunTime f⟩

end Results

end Turing.MultiTapeTM
