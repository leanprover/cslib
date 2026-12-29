/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module

public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Set.ProjIcc

import Cslib.Computability.Machines.Turing.MultiTape.TapeLemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring.RingNF

/-!
# Bounds on the number of reachable configurations in bounded space

A multi-tape Turing machine that uses at most `s` cells of work-tape space can only reach a number
of configurations that differ in their storage content (state and work tapes) that is bounded
exponentially in `s`. Together with the `n + 2` possible positions of the input head this bounds
the number of configurations the machine can be in, disregarding the write-only output tape.

## Important Definitions

The results are layered, from the purely combinatorial to the machine-specific:

* `MultiTapeTM.encard_fitsIn_le` is a counting statement about the type `Storage` alone and does
  not mention Turing machines: a memory whose non-blank cells and heads stay within per-tape
  intervals of `s` cells in total can hold at most `storageBound Symbol State k s` different values.
* `MultiTapeNTM.ComputationPath.storage_fitsIn` is the geometric input: the storage at the end of a
  computation path stays within the cells its heads visited.
* `MultiTapeTM.encard_storages_le` combines the two: a machine bounded by space `s` passes through
  at most `storageBound Symbol State k s` storages *during its whole run*, no matter how long it
  runs and how long its input is. This is the form needed for arguments below logarithmic space,
  where the number of storages is much smaller than the number of input head positions.
* `MultiTapeTM.encard_cores_le` adds the input head position, giving the bound
  `(n + 2) * storageBound Symbol State k s` on the number of reachable *cores* (`Cfg.core`,
  a configuration without its output tape) for an input of length `n`.
* `MultiTapeTM.storageBound_le_base_mul_pow` restates `storageBound Symbol State k s` as
  `storageBoundBase Symbol State k * 2 ^ (storageBoundExp Symbol k * s)`, so that the bounds can
  be used to time-bound space-bounded machines.

## Design

The write-only output tape is never read by `step`, so it can be dropped: what a machine can still
react to is its `Cfg.core`, the pair of the input head position and the `Storage`. The input head
position, in contrast, *is* read, so it cannot be dropped and has to be counted, which is where
the factor `n + 2` comes from (the input head may move one step off the input in either direction).

A computation starts from all-blank tapes, and a cell changes only under its head. So the head
position and every non-blank cell of tape `i` stay within the interval of the `sᵢ` cells its head
has visited (`MultiTapeNTM.RunPath.visitedByTapeHead`).

Hence a storage is determined by finite data over these intervals, and counting it gives the
per-tape product `∏ᵢ sᵢ · (|Symbol| + 1) ^ sᵢ`. Since the tapes share the total space budget
(`∑ᵢ sᵢ ≤ s`), this is at most `s ^ k · (|Symbol| + 1) ^ s`, which `storageBound` rounds up.

The intervals for a whole run are available because the computation paths of a deterministic
machine are prefixes of one another, so the one visiting the most cells visits the cells of every
other (`MultiTapeNTM.ComputationPath.visitedByTapeHead_le_of_space_le`).
-/

@[expose] public section

namespace Turing

variable {k : ℕ}
variable {State Symbol : Type*}
variable {input : List Symbol}
variable {tm : MultiTapeTM k Symbol State}

/-!
## Storage

Defines the core data structure for this file, `Storage`, which contains the state and the work
tapes of a multi-tape Turing machine, with the work tape cells indexed over all of `ℤ`. It is
thus equivalent to a projection of `Cfg`.

Then `BoundedStorage` is introduced, which restricts the cells and the head position of each tape
to an interval (a different one for each tape) and is therefore a finite type. It is proven that
the restriction map is injective on those `Storage`s whose non-blank cells and head positions all
lie inside these intervals, so that counting `BoundedStorage` bounds the number of such
`Storage`s.
-/

/-- The state and work-tape data of a machine. -/
@[ext]
structure Storage (Symbol State : Type*) (k : ℕ) where
  /-- the state of the TM (cf. `Cfg.state`) -/
  state : Option State
  /-- the contents of work tape `i` (cf. `Cfg.workTapes`) -/
  workTapes (i : Fin k) : ℤ → Option Symbol
  /-- the position of the head on work tape `i` (cf. `Cfg.workTapePos`) -/
  workTapePos (i : Fin k) : ℤ

/-- A bounded storage: the state and work-tape data of a machine, but with the cells and the head
position of tape `i` restricted to the interval `cells i`. -/
abbrev BoundedStorage (Symbol State : Type*) {k : ℕ} (cells : Fin k → NonemptyInterval ℤ) :=
  Option State × ((i : Fin k) → cells i → Option Symbol) × ((i : Fin k) → cells i)

/-- A storage fits in the per-tape intervals `cells`: on each tape `j`, the head position and every
non-blank cell lie in `cells j`. -/
structure Storage.FitsIn (x : Storage Symbol State k) (cells : Fin k → NonemptyInterval ℤ) :
    Prop where
  /-- the head position on every tape lies within its interval -/
  pos_mem : ∀ j, x.workTapePos j ∈ cells j
  /-- every non-blank cell on every tape lies within its interval -/
  cell_mem : ∀ j z, x.workTapes j z ≠ none → z ∈ cells j

/-- If a `Storage` fits in smaller intervals, it also fits in larger ones. -/
lemma Storage.FitsIn_mono {x : Storage Symbol State k} : Monotone x.FitsIn := fun _ _ h hx =>
  ⟨fun j => NonemptyInterval.coe_subset_coe.mpr (h j) (hx.pos_mem j),
    fun j z hz => NonemptyInterval.coe_subset_coe.mpr (h j) (hx.cell_mem j z hz)⟩

/-- Restriction of a storage to the intervals `cells` (with heads outside their interval clamped
to it). -/
def Storage.toBounded (x : Storage Symbol State k) (cells : Fin k → NonemptyInterval ℤ) :
    BoundedStorage Symbol State cells :=
  (x.state, fun j z => x.workTapes j z.val,
    fun j => Set.projIcc _ _ (cells j).fst_le_snd (x.workTapePos j))

/-- The restriction is injective on storages that fit in the intervals. -/
lemma Storage.toBounded_injOn (cells : Fin k → NonemptyInterval ℤ) :
    Set.InjOn (Storage.toBounded (Symbol := Symbol) (State := State) · cells)
      {x | x.FitsIn cells} := by
  rintro x (hx : x.FitsIn cells) y (hy : y.FitsIn cells) hxy
  simp only [Storage.toBounded, Prod.mk.injEq] at hxy
  obtain ⟨hstate, htapes, hpos⟩ := hxy
  refine Storage.ext hstate (funext₂ fun j z => ?_) (funext fun j => ?_)
  · by_cases hz : z ∈ cells j
    · exact congrFun (congrFun htapes j) ⟨z, hz⟩
    · rw [of_not_not (mt (hx.cell_mem j z) hz), of_not_not (mt (hy.cell_mem j z) hz)]
  · simpa [Set.projIcc_of_mem _ (hx.pos_mem j), Set.projIcc_of_mem _ (hy.pos_mem j)] using
      congrFun hpos j

/-! ## Counting storages

This section is purely combinatorial: it counts how many values a `Storage` restricted to given
intervals can take, without reference to a machine or a run.
-/

/-- An upper bound on the number of storages a `k`-tape machine can be in while using
at most `s` cells of total work-tape space, over the given alphabet and state set. The `(2s + 1)^k`
factor counts the possible head positions; the dominant factor `(|Symbol| + 1)^(2s + k)` uses the
*total* space `s` in the exponent (the `k` tapes share the space budget). -/
def storageBound (Symbol State : Type*) [Fintype Symbol] [Fintype State] (k s : ℕ) : ℕ :=
  (Fintype.card State + 1) * ((2 * s + 1) ^ k * (Fintype.card Symbol + 1) ^ (2 * s + k))

/-- The number of bounded storages is at most `storageBound`. Counting the tapes separately gives
the per-tape product `∏ᵢ nᵢ · (|Symbol| + 1) ^ nᵢ` for intervals of `nᵢ` cells; each tape uses at
most the total space `s`, and the tapes together use at most `s`. -/
lemma card_boundedStorage_le [Fintype Symbol] [Fintype State]
    {cells : Fin k → NonemptyInterval ℤ} {s : ℕ} (hsum : ∑ i, numCells (cells i) ≤ s) :
    Fintype.card (BoundedStorage Symbol State cells) ≤ storageBound Symbol State k s := by
  have hle : ∀ i, numCells (cells i) ≤ s := fun i =>
    (Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ i)).trans hsum
  simp only [BoundedStorage, storageBound, Fintype.card_prod, Fintype.card_option,
    Fintype.card_pi, Finset.prod_const, Finset.card_univ, card_cells]
  rw [mul_comm (∏ i, (Fintype.card Symbol + 1) ^ numCells (cells i)),
    Finset.prod_pow_eq_pow_sum]
  gcongr
  · simpa using Finset.prod_le_pow_card Finset.univ (fun i => numCells (cells i)) (2 * s + 1)
      fun i _ => by have := hle i; omega
  · omega
  · omega

/-- The counting result at the heart of this file: a `Storage` whose non-blank cells and head
positions stay within per-tape intervals of at most `s` cells in total can take at most
`storageBound Symbol State k s` different values. -/
theorem encard_fitsIn_le [Fintype Symbol] [Fintype State]
    {cells : Fin k → NonemptyInterval ℤ} {s : ℕ} (hsum : ∑ i, numCells (cells i) ≤ s) :
    {x : Storage Symbol State k | x.FitsIn cells}.encard
      ≤ storageBound Symbol State k s := by
  calc {x : Storage Symbol State k | x.FitsIn cells}.encard
      = ((Storage.toBounded · cells) '' {x | x.FitsIn cells}).encard :=
        ((Storage.toBounded_injOn cells).encard_image).symm
    _ ≤ (Set.univ : Set (BoundedStorage Symbol State cells)).encard :=
        Set.encard_le_encard (Set.subset_univ _)
    _ = Fintype.card (BoundedStorage Symbol State cells) := by
        simp [Set.encard_univ, ENat.card_eq_coe_fintype_card]
    _ ≤ storageBound Symbol State k s := by
        exact_mod_cast card_boundedStorage_le hsum

/-! ### The exponential form of `storageBound`

This proves that `storageBound` is exponential in the space `s`.
 -/

/-- The base factor in the resulting exponential form of `storageBound`. -/
def storageBoundBase (Symbol State : Type*) [Fintype Symbol] [Fintype State] (k : ℕ) : ℕ :=
  (Fintype.card State + 1) * 2 ^ ((Fintype.card Symbol + 1) * k + k)

/-- The factor in the exponent of the exponential form of `storageBound`. -/
def storageBoundExp (Symbol : Type*) [Fintype Symbol] (k : ℕ) : ℕ :=
  2 * (Fintype.card Symbol + 1) + k

/-- `storageBound` grows at most exponentially in the space `s`, with a constant factor and a
factor in the exponent that only depend on the machine's alphabet, state set and tape count. -/
lemma storageBound_le_base_mul_pow [Fintype Symbol] [Fintype State] (s : ℕ) :
    storageBound Symbol State k s
      ≤ storageBoundBase Symbol State k * 2 ^ (storageBoundExp Symbol k * s) := by
  set syms := Fintype.card Symbol + 1 with hB
  set states := Fintype.card State + 1 with hQ
  -- The strategy is to bound each factor of `storageBound` by a power of `2`, using
  -- `syms ≤ 2 ^ syms` and `2 * s + 1 ≤ 2 ^ (s + 1)`. Collecting the exponents then yields
  -- `(s + 1) * k + syms * (2 * s + k)`, which splits into the constant part `syms * k + k`
  -- (which is in `storageBoundBase`) and the part `(2 * syms + k) * s` linear in `s`.
  have hB2 : syms ≤ 2 ^ syms := Nat.lt_two_pow_self.le
  have h2s1 : 2 * s + 1 ≤ 2 ^ (s + 1) := by grind [pow_succ, Nat.lt_two_pow_self]
  calc storageBound Symbol State k s
      = states * ((2 * s + 1) ^ k * syms ^ (2 * s + k)) := rfl
    _ ≤ states * ((2 ^ (s + 1)) ^ k * (2 ^ syms) ^ (2 * s + k)) := by gcongr
    _ = states * 2 ^ ((s + 1) * k + syms * (2 * s + k)) := by ring
    _ = states * 2 ^ ((syms * k + k) + (2 * syms + k) * s) := by ring_nf
    _ = states * 2 ^ (syms * k + k) * 2 ^ ((2 * syms + k) * s) := by ring

/-- `storageBound` grows at most exponentially in the space `s`: there exist constants `a` and `c`
(depending on the machine's alphabet, state set and tape count) with
`storageBound Symbol State k s ≤ a * 2 ^ (c * s)` for all `s`. -/
lemma storageBound_le_pow [Fintype Symbol] [Fintype State] :
    ∃ a c : ℕ, ∀ s : ℕ, storageBound Symbol State k s ≤ a * 2 ^ (c * s) :=
  ⟨_, _, storageBound_le_base_mul_pow⟩

/-! ## The storage and the core of a configuration

Now we relate `Cfg` and `Storage` by giving the projection.
-/

/-- This function maps a `Cfg` to `Storage`, forgetting the input head position and the
write-only output tape. -/
def Cfg.storage (c : Cfg k Symbol State input) : Storage Symbol State k :=
  ⟨c.state, c.workTapes, c.workTapePos⟩

/-- The part of a configuration that the machine can still read: the input head position together
with the `Storage`, i.e. the configuration without the write-only output tape. -/
def Cfg.core (c : Cfg k Symbol State input) :
    Fin (input.length + 2) × Storage Symbol State k :=
  (c.inputPos, c.storage)

/-! ## The storages and cores of a space-bounded run

These are the main results giving upper bounds on the number of storages and configuration cores
reachable in bounded space.
-/

namespace MultiTapeNTM

/-- The storage at the end of a computation path fits in the cells its heads visited: the tapes
start blank, and a cell changes only under its head. -/
lemma ComputationPath.storage_fitsIn {ntm : MultiTapeNTM k Symbol State}
    (p : ntm.ComputationPath input) :
    p.last.storage.FitsIn (RunPath.visitedByTapeHead p.toRunPath) :=
  ⟨RunPath.workTapePos_mem_visitedByTapeHead _ (RelSeries.last_mem _),
    fun _ _ hz => RunPath.mem_visitedByTapeHead_of_workTapes_ne _
      (by simpa [p.head_eq, Cfg.init, Cfg.storage] using hz)⟩

end MultiTapeNTM

namespace MultiTapeTM

/-- A machine that uses at most `s` cells of work-tape space at every point in time passes through
at most `storageBound Symbol State k s` different storages during its whole run — independently of
the length of the input and of how long it runs. -/
theorem encard_storages_le [Fintype Symbol] [Fintype State] {s : ℕ}
    (hs : tm.RunsInSpace input s) :
    (Set.range fun p : tm.ComputationPath input => p.last.storage).encard
      ≤ storageBound Symbol State k s := by
  -- every storage fits in the cells of a computation path visiting the most cells
  obtain ⟨p, hp⟩ := hs.exists_space_max
  refine le_trans (Set.encard_le_encard ?_) (encard_fitsIn_le (hs p))
  rintro _ ⟨q, rfl⟩
  exact Storage.FitsIn_mono (q.visitedByTapeHead_le_of_space_le (hp q)) q.storage_fitsIn

/-- The number of configuration cores that a machine bounded by space `s` can reach is at most
`(n + 2) * storageBound Symbol State k s`, where `n` is the length of the input. -/
theorem encard_cores_le [Fintype Symbol] [Fintype State] {s : ℕ}
    (hs : tm.RunsInSpace input s) :
    (Set.range fun p : tm.ComputationPath input => p.last.core).encard
      ≤ (input.length + 2) * storageBound Symbol State k s := by
  calc (Set.range fun p : tm.ComputationPath input => p.last.core).encard
      ≤ ((Set.univ : Set (Fin (input.length + 2)))
          ×ˢ (Set.range fun p : tm.ComputationPath input => p.last.storage)).encard := by
        apply Set.encard_le_encard
        rintro _ ⟨p, rfl⟩
        exact ⟨Set.mem_univ _, p, rfl⟩
    _ = (Set.univ : Set (Fin (input.length + 2))).encard
          * (Set.range fun p : tm.ComputationPath input => p.last.storage).encard := Set.encard_prod
    _ ≤ (input.length + 2) * storageBound Symbol State k s := by
        refine mul_le_mul' ?_ (tm.encard_storages_le hs)
        simp [Set.encard_univ, ENat.card_eq_coe_fintype_card]

/-- The storage bound in exponential form: the number of storages a space-`s`-bounded machine
passes through is at most `2 ^ (O(s))`, with constants depending only on the machine. -/
theorem encard_storages_le_pow [Finite Symbol] [Finite State] :
    ∃ a c : ℕ, ∀ (input : List Symbol) (s : ℕ),
      tm.RunsInSpace input s →
      (Set.range fun p : tm.ComputationPath input => p.last.storage).encard ≤ a * 2 ^ (c * s) := by
  have : Fintype Symbol := Fintype.ofFinite Symbol
  have : Fintype State := Fintype.ofFinite State
  obtain ⟨a, c, hpow⟩ := storageBound_le_pow (Symbol := Symbol) (State := State) (k := k)
  refine ⟨a, c, fun input s hs => (tm.encard_storages_le hs).trans ?_⟩
  exact_mod_cast hpow s

/-- The core bound in exponential form: the number of cores a space-`s`-bounded machine can reach
is at most `(n + 2) * 2 ^ (O(s))`, with constants depending only on the machine and not on the
input. -/
theorem encard_cores_le_pow [Finite Symbol] [Finite State] :
    ∃ a c : ℕ, ∀ (input : List Symbol) (s : ℕ),
      tm.RunsInSpace input s →
      (Set.range fun p : tm.ComputationPath input => p.last.core).encard
        ≤ (input.length + 2) * a * 2 ^ (c * s) := by
  have : Fintype Symbol := Fintype.ofFinite Symbol
  have : Fintype State := Fintype.ofFinite State
  obtain ⟨a, c, hpow⟩ := storageBound_le_pow (Symbol := Symbol) (State := State) (k := k)
  refine ⟨a, c, fun input s hs => (tm.encard_cores_le hs).trans ?_⟩
  calc ((input.length + 2) * storageBound Symbol State k s : ℕ∞)
      ≤ ((input.length + 2) * (a * 2 ^ (c * s)) : ℕ) := by
        exact_mod_cast Nat.mul_le_mul_left _ (hpow s)
    _ = (input.length + 2) * a * 2 ^ (c * s) := by push_cast; ring

end Turing.MultiTapeTM
