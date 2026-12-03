/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

public import Cslib.Init

/-!
# Word bounds, operation signatures, and semantics for word RAMs

Word-RAM models vary in their primitive arithmetic and logical instructions: for example,
[Hagerup][Hagerup1998] distinguishes the restricted RAM (without multiplication or integer division)
from the multiplication RAM, and the AC⁰ RAM restricts operations to those computable by
constant-depth circuits of size polynomial in the word length `w` [Andersson, Miltersen and
Thorup][AnderssonMiltersenThorup1999].

This module separates operation syntax from per-width semantics:

* `Cslib.WordRAM.Fits`: a natural number fits in a `w`-bit unsigned word (`x < 2 ^ w`).
* `Cslib.WordRAM.Signature`: operation symbols and finite arities, independent of evaluation
  (mirroring `Cslib.Circuits.Signature` without coupling word RAMs to circuits).
* `Cslib.WordRAM.Semantics`: an extensional partial per-width evaluation of a `Signature`, together
  with the intrinsic monotonicity predicate `Cslib.WordRAM.Semantics.WidthMono` and semantic
  refinement `Cslib.WordRAM.Semantics.Refines`.

Separating `Signature` from `Semantics` lets a program run under multiple interpretations of the
same instruction symbols. This module provides `Cslib.WordRAM.standardSignature` (binary arithmetic,
bitwise AND/OR/XOR, shifts, and a nullary word-width query) with two semantics:

* `Cslib.WordRAM.Semantics.exact`: the primary semantics, faulting on subtraction underflow and
  division or remainder by zero.
* `Cslib.WordRAM.Semantics.totalNat`: a Lean-`Nat` variant using truncated subtraction and Lean's
  `x / 0 = 0`, `x % 0 = x` conventions (still faulting on word overflow), refined by
  `Semantics.exact`.

Compared with [Hagerup][Hagerup1998] and [Fredman and Willard][FredmanWillard1993],
`standardSignature` and its two semantics differ in four deliberate ways, following the
overflow-faulting model of [MIT–ULB CompGeom Group][Tromino2025]:

1. Arithmetic is unsigned and faults on overflow rather than wrapping modulo `2 ^ w`; subtraction
   underflow faults under `Semantics.exact` and clamps to `0` under `Semantics.totalNat` (where
   division and remainder by zero follow Lean's `x / 0 = 0`, `x % 0 = x`).
2. `BinOp.shiftLeft` computes exact `x * 2 ^ y` and faults on overflow rather than discarding
   shifted-out high bits.
3. `standardSignature` includes Euclidean `div` and `mod` (unlike Hagerup's restricted RAM) and
   omits double-width multiplication (used in [Fredman and Willard][FredmanWillard1993]).
4. Unary bitwise NOT (which depends on `w`) is omitted from `StandardOp`. With `StandardOp.width`,
   bitwise NOT and modular wrap-around arithmetic remain `O(1)`-simulable in `standardSignature`;
   omitting them as primitives gives word-size monotonicity for the width-monotonic fragment.

Wrap-around arithmetic on the same binary operations needs only a different
`Semantics standardSignature` (which `Semantics.exact` refines via `Semantics.Refines`); adding
unary bitwise NOT or other primitives uses a separate `Signature`.

## References

* [A. Andersson, P. B. Miltersen and M. Thorup, *Fusion trees can be implemented with AC⁰
  instructions only*][AnderssonMiltersenThorup1999]
* [M. L. Fredman and D. E. Willard, *Surpassing the information theoretic bound with fusion
  trees*][FredmanWillard1993]
* [T. Hagerup, *Sorting and searching on the word RAM*][Hagerup1998]
* [MIT–ULB CompGeom Group, *Undecidability of tiling with a tromino*][Tromino2025]
-/

@[expose] public section

namespace Cslib.WordRAM

universe u

/-! ## Word bounds -/

/-- A natural number fits in a `w`-bit unsigned word when it is strictly below `2 ^ w`. -/
def Fits (w x : ℕ) : Prop := x < 2 ^ w

/-- Decidability of `Fits w x`. -/
instance (w x : ℕ) : Decidable (Fits w x) := inferInstanceAs (Decidable (x < 2 ^ w))

/-- `Fits w x` unfolds to `x < 2 ^ w`. -/
theorem fits_iff {w x : ℕ} : Fits w x ↔ x < 2 ^ w := Iff.rfl

/-- A word that fits in `w` bits also fits in any larger word width `w'`. -/
theorem Fits.mono {w w' x : ℕ} (h : Fits w x) (hw : w ≤ w') : Fits w' x :=
  h.trans_le (Nat.pow_le_pow_right Nat.two_pos hw)

/-- Any value at most a `w`-bit word also fits in `w` bits. -/
theorem Fits.of_le {w u x : ℕ} (h : Fits w x) (hux : u ≤ x) : Fits w u :=
  hux.trans_lt h

/-- Zero fits in every word width `w`. -/
@[simp, scoped grind .]
theorem fits_zero (w : ℕ) : Fits w 0 := Nat.two_pow_pos w

/-- At word width `0`, only `0` fits. -/
@[simp]
theorem fits_zero_left_iff {x : ℕ} : Fits 0 x ↔ x = 0 := by
  simp [Fits]

/-- One fits in `w` bits iff `w ≠ 0`. -/
@[simp]
theorem fits_one_iff {w : ℕ} : Fits w 1 ↔ w ≠ 0 := by
  simp [Fits]

/-- The word width `w` itself always fits in `w` bits, so reading it never overflows. -/
@[simp, scoped grind .]
theorem fits_self (w : ℕ) : Fits w w := Nat.lt_two_pow_self

/-! ## Operation signatures and semantics -/

/-- A signature of primitive word-RAM operation symbols with fixed finite arities, independent of
their interpretation. -/
structure Signature where
  /-- Primitive operation symbols. -/
  Op : Type u
  /-- Number of register arguments taken by each operation symbol. -/
  arity : Op → ℕ

/-- Per-width operational semantics for a `Signature`.

`interp w f args` returns `none` when `f` is undefined (causing a fault). Whether a returned value
fits in `w` bits is checked by the machine rather than required of `interp`, though `interp` may
also return `none` early when the exact result cannot fit (as in `shiftLeftChecked`). -/
@[ext]
structure Semantics (σ : Signature.{u}) where
  /-- Partial evaluation of an operation at word width `w`; `none` signals a fault. -/
  interp : ℕ → (f : σ.Op) → (Fin (σ.arity f) → ℕ) → Option ℕ

/-- Operation `f` is width-monotonic under `S`: whenever `f` produces a `w`-bit result from `w`-bit
arguments, it returns the same value at every larger word width `w'`. -/
def Semantics.WidthMono {σ : Signature.{u}} (S : Semantics σ) (f : σ.Op) : Prop :=
  ∀ ⦃w w' : ℕ⦄ ⦃args : Fin (σ.arity f) → ℕ⦄ ⦃val : ℕ⦄,
    (∀ i, Fits w (args i)) → S.interp w f args = some val → Fits w val → w ≤ w' →
    S.interp w' f args = some val

/-- `S₁.Refines S₂`: on `w`-bit arguments, every `w`-bit value returned by `S₁` is returned
identically by `S₂`, while `S₂` may additionally define values where `S₁` faults or overflows. -/
def Semantics.Refines {σ : Signature.{u}} (S₁ S₂ : Semantics σ) : Prop :=
  ∀ ⦃w : ℕ⦄ ⦃f : σ.Op⦄ ⦃args : Fin (σ.arity f) → ℕ⦄ ⦃val : ℕ⦄,
    (∀ i, Fits w (args i)) → S₁.interp w f args = some val → Fits w val →
    S₂.interp w f args = some val

/-- Refinement of semantics is reflexive. -/
@[refl]
theorem Semantics.Refines.refl {σ : Signature.{u}} (S : Semantics σ) : S.Refines S :=
  fun _ _ _ _ _ h _ => h

/-- Refinement of semantics is transitive. -/
@[trans]
theorem Semantics.Refines.trans {σ : Signature.{u}} {S₁ S₂ S₃ : Semantics σ}
    (h₁ : S₁.Refines S₂) (h₂ : S₂.Refines S₃) : S₁.Refines S₃ :=
  fun _ _ _ _ hargs h hv => h₂ hargs (h₁ hargs h hv) hv

/-! ## Binary and standard operations -/

/-- Binary arithmetic, bitwise, and shift operations of `standardSignature`. -/
inductive BinOp where
  /-- Addition (`x + y`). -/
  | add
  /-- Subtraction (`x - y`). -/
  | sub
  /-- Multiplication (`x * y`). -/
  | mul
  /-- Euclidean division, rounding down (`x / y`). -/
  | div
  /-- Euclidean remainder (`x % y`). -/
  | mod
  /-- Bitwise AND (`x &&& y`). -/
  | and
  /-- Bitwise OR (`x ||| y`). -/
  | or
  /-- Bitwise XOR (`x ^^^ y`). -/
  | xor
  /-- Left shift (`x <<< y`). -/
  | shiftLeft
  /-- Logical right shift (`x >>> y`). -/
  | shiftRight
  deriving DecidableEq, Repr

/-- Width-guarded exact left shift: returns `some (x <<< y)` when `x = 0` or `y < w`, and `none`
when `x ≠ 0` and `w ≤ y` (in which case `x <<< y = x * 2 ^ y ≥ 2 ^ w` cannot fit in `w` bits).
Guarding on `y < w` avoids allocating arbitrarily large natural numbers during computable
execution while preserving exact `Fits w` semantics (`shiftLeftChecked_eq_some_and_fits_iff`). -/
def shiftLeftChecked (w x y : ℕ) : Option ℕ :=
  if x = 0 then some 0
  else if y < w then some (x <<< y)
  else none

/-- `shiftLeftChecked` is semantically identical to exact `x <<< y` whenever the result fits in
`w` bits. -/
theorem shiftLeftChecked_eq_some_and_fits_iff {w x y val : ℕ} :
    shiftLeftChecked w x y = some val ∧ Fits w val ↔ x <<< y = val ∧ Fits w val := by
  unfold shiftLeftChecked
  by_cases hx : x = 0
  · subst hx
    simp
  · simp only [hx, ↓reduceIte]
    constructor
    · rintro ⟨h, hv⟩
      split at h
      · exact ⟨Option.some.inj h, hv⟩
      · cases h
    · rintro ⟨rfl, hv⟩
      have hpos : 0 < x := Nat.pos_of_ne_zero hx
      have hpow : 2 ^ y ≤ x <<< y := by
        rw [Nat.shiftLeft_eq]
        exact Nat.le_mul_of_pos_left (2 ^ y) hpos
      have hyw : y < w := (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp (hpow.trans_lt hv)
      simp [hyw, hv]

/-- `shiftLeftChecked` is monotonic in the word width `w`. -/
theorem shiftLeftChecked_mono {w w' x y val : ℕ} (h : shiftLeftChecked w x y = some val)
    (hw : w ≤ w') : shiftLeftChecked w' x y = some val := by
  unfold shiftLeftChecked at h ⊢
  by_cases hx : x = 0
  · simpa [hx] using h
  · simp only [hx, ↓reduceIte] at h ⊢
    split at h
    · next hy =>
      have hy' : y < w' := Nat.lt_of_lt_of_le hy hw
      simpa [hy'] using h
    · cases h

/-- Exact partial evaluation of a binary operation at word width `w`: subtraction below zero,
division or remainder by zero, and oversized left shifts return `none`. -/
def BinOp.evalExact (f : BinOp) (w x y : ℕ) : Option ℕ :=
  match f with
  | .add => some (x + y)
  | .sub => if y ≤ x then some (x - y) else none
  | .mul => some (x * y)
  | .div => if y = 0 then none else some (x / y)
  | .mod => if y = 0 then none else some (x % y)
  | .and => some (x &&& y)
  | .or => some (x ||| y)
  | .xor => some (x ^^^ y)
  | .shiftLeft => shiftLeftChecked w x y
  | .shiftRight => some (x >>> y)

/-- `BinOp.evalExact` on `.add`. -/
@[simp] theorem BinOp.evalExact_add (w x y : ℕ) : BinOp.add.evalExact w x y = some (x + y) := rfl
/-- `BinOp.evalExact` on `.sub`. -/
@[simp] theorem BinOp.evalExact_sub (w x y : ℕ) :
    BinOp.sub.evalExact w x y = if y ≤ x then some (x - y) else none := rfl
/-- `BinOp.evalExact` on `.mul`. -/
@[simp] theorem BinOp.evalExact_mul (w x y : ℕ) : BinOp.mul.evalExact w x y = some (x * y) := rfl
/-- `BinOp.evalExact` on `.div`. -/
@[simp] theorem BinOp.evalExact_div (w x y : ℕ) :
    BinOp.div.evalExact w x y = if y = 0 then none else some (x / y) := rfl
/-- `BinOp.evalExact` on `.mod`. -/
@[simp] theorem BinOp.evalExact_mod (w x y : ℕ) :
    BinOp.mod.evalExact w x y = if y = 0 then none else some (x % y) := rfl
/-- `BinOp.evalExact` on `.and`. -/
@[simp] theorem BinOp.evalExact_and (w x y : ℕ) :
    BinOp.and.evalExact w x y = some (x &&& y) := rfl
/-- `BinOp.evalExact` on `.or`. -/
@[simp] theorem BinOp.evalExact_or (w x y : ℕ) :
    BinOp.or.evalExact w x y = some (x ||| y) := rfl
/-- `BinOp.evalExact` on `.xor`. -/
@[simp] theorem BinOp.evalExact_xor (w x y : ℕ) :
    BinOp.xor.evalExact w x y = some (x ^^^ y) := rfl
/-- `BinOp.evalExact` on `.shiftLeft`. -/
@[simp] theorem BinOp.evalExact_shiftLeft (w x y : ℕ) :
    BinOp.shiftLeft.evalExact w x y = shiftLeftChecked w x y := rfl
/-- `BinOp.evalExact` on `.shiftRight`. -/
@[simp] theorem BinOp.evalExact_shiftRight (w x y : ℕ) :
    BinOp.shiftRight.evalExact w x y = some (x >>> y) := rfl

/-- Lean-`Nat` evaluation of a binary operation at word width `w` (apart from the width guard on
`shiftLeft`, which returns `none` on guaranteed overflow): subtraction is truncated (`x - y = 0`
when `x < y`), and division and remainder by zero follow Lean's conventions (`x / 0 = 0`,
`x % 0 = x`). -/
def BinOp.evalTotalNat (f : BinOp) (w x y : ℕ) : Option ℕ :=
  match f with
  | .add => some (x + y)
  | .sub => some (x - y)
  | .mul => some (x * y)
  | .div => some (x / y)
  | .mod => some (x % y)
  | .and => some (x &&& y)
  | .or => some (x ||| y)
  | .xor => some (x ^^^ y)
  | .shiftLeft => shiftLeftChecked w x y
  | .shiftRight => some (x >>> y)

/-- `BinOp.evalTotalNat` on `.add`. -/
@[simp] theorem BinOp.evalTotalNat_add (w x y : ℕ) :
    BinOp.add.evalTotalNat w x y = some (x + y) := rfl
/-- `BinOp.evalTotalNat` on `.sub`. -/
@[simp] theorem BinOp.evalTotalNat_sub (w x y : ℕ) :
    BinOp.sub.evalTotalNat w x y = some (x - y) := rfl
/-- `BinOp.evalTotalNat` on `.mul`. -/
@[simp] theorem BinOp.evalTotalNat_mul (w x y : ℕ) :
    BinOp.mul.evalTotalNat w x y = some (x * y) := rfl
/-- `BinOp.evalTotalNat` on `.div`. -/
@[simp] theorem BinOp.evalTotalNat_div (w x y : ℕ) :
    BinOp.div.evalTotalNat w x y = some (x / y) := rfl
/-- `BinOp.evalTotalNat` on `.mod`. -/
@[simp] theorem BinOp.evalTotalNat_mod (w x y : ℕ) :
    BinOp.mod.evalTotalNat w x y = some (x % y) := rfl
/-- `BinOp.evalTotalNat` on `.and`. -/
@[simp] theorem BinOp.evalTotalNat_and (w x y : ℕ) :
    BinOp.and.evalTotalNat w x y = some (x &&& y) := rfl
/-- `BinOp.evalTotalNat` on `.or`. -/
@[simp] theorem BinOp.evalTotalNat_or (w x y : ℕ) :
    BinOp.or.evalTotalNat w x y = some (x ||| y) := rfl
/-- `BinOp.evalTotalNat` on `.xor`. -/
@[simp] theorem BinOp.evalTotalNat_xor (w x y : ℕ) :
    BinOp.xor.evalTotalNat w x y = some (x ^^^ y) := rfl
/-- `BinOp.evalTotalNat` on `.shiftLeft`. -/
@[simp] theorem BinOp.evalTotalNat_shiftLeft (w x y : ℕ) :
    BinOp.shiftLeft.evalTotalNat w x y = shiftLeftChecked w x y := rfl
/-- `BinOp.evalTotalNat` on `.shiftRight`. -/
@[simp] theorem BinOp.evalTotalNat_shiftRight (w x y : ℕ) :
    BinOp.shiftRight.evalTotalNat w x y = some (x >>> y) := rfl

/-- Whenever `BinOp.evalExact` succeeds, `BinOp.evalTotalNat` returns the same value. -/
theorem BinOp.evalTotalNat_of_evalExact_eq_some {w : ℕ} {f : BinOp} {x y val : ℕ}
    (h : f.evalExact w x y = some val) : f.evalTotalNat w x y = some val := by
  cases f with
  | sub =>
    simp only [evalExact_sub, evalTotalNat_sub] at h ⊢
    split at h
    · exact h
    · cases h
  | div =>
    simp only [evalExact_div, evalTotalNat_div] at h ⊢
    split at h
    · cases h
    · exact h
  | mod =>
    simp only [evalExact_mod, evalTotalNat_mod] at h ⊢
    split at h
    · cases h
    · exact h
  | add | mul | and | or | xor | shiftLeft | shiftRight =>
    exact h

/-- `BinOp.evalExact` is monotonic in the word width `w`. -/
theorem BinOp.evalExact_mono {w w' : ℕ} {f : BinOp} {x y val : ℕ}
    (h : f.evalExact w x y = some val) (hw : w ≤ w') : f.evalExact w' x y = some val := by
  cases f with
  | shiftLeft => exact shiftLeftChecked_mono h hw
  | add | sub | mul | div | mod | and | or | xor | shiftRight => exact h

/-- `BinOp.evalTotalNat` is monotonic in the word width `w`. -/
theorem BinOp.evalTotalNat_mono {w w' : ℕ} {f : BinOp} {x y val : ℕ}
    (h : f.evalTotalNat w x y = some val) (hw : w ≤ w') : f.evalTotalNat w' x y = some val := by
  cases f with
  | shiftLeft => exact shiftLeftChecked_mono h hw
  | add | sub | mul | div | mod | and | or | xor | shiftRight => exact h

/-- Operation symbols of `standardSignature`: binary operations and a nullary word-width query. -/
inductive StandardOp where
  /-- A binary operation. -/
  | bin (f : BinOp)
  /-- The word width `w`, taking no register arguments. -/
  | width
  deriving DecidableEq, Repr

/-- The arity of a standard operation. -/
abbrev StandardOp.arity : StandardOp → ℕ
  | .bin _ => 2
  | .width => 0

/-- The signature of `StandardOp` symbols and their arities. -/
abbrev standardSignature : Signature.{0} where
  Op := StandardOp
  arity := StandardOp.arity

/-! ## Named semantics for `standardSignature` -/

/-- Exact word-RAM semantics for `standardSignature`: subtraction below zero and division or
remainder by zero fault (`none`), left shift is exact (faulting on overflow via `shiftLeftChecked`),
and `.width` returns `some w`. -/
def Semantics.exact : Semantics standardSignature where
  interp w
    | .bin f, args => f.evalExact w (args 0) (args 1)
    | .width, _ => some w

/-- Interpreting `.bin f` under `Semantics.exact` evaluates `f.evalExact`. -/
@[simp]
theorem Semantics.exact_interp_bin (w : ℕ) (f : BinOp) (args : Fin 2 → ℕ) :
    Semantics.exact.interp w (.bin f) args = f.evalExact w (args 0) (args 1) := rfl

/-- Interpreting `.width` under `Semantics.exact` at word width `w` returns `some w`. -/
@[simp]
theorem Semantics.exact_interp_width (w : ℕ) (args : Fin 0 → ℕ) :
    Semantics.exact.interp w .width args = some w := rfl

/-- Under `Semantics.exact`, an operation is width-monotonic iff it is not `.width`. -/
@[simp]
theorem Semantics.exact_widthMono_iff {f : StandardOp} :
    Semantics.exact.WidthMono f ↔ f ≠ .width := by
  constructor
  · rintro h rfl
    have h01 := h (w := 0) (w' := 1) (args := Fin.elim0) (val := 0)
      (fun i => i.elim0) rfl (fits_zero 0) (Nat.zero_le 1)
    simp at h01
  · intro hf _ _ _ _ _ h _ hw
    cases f with
    | bin _ => exact BinOp.evalExact_mono h hw
    | width => exact absurd rfl hf

/-- Lean-`Nat` semantics for `standardSignature`: subtraction is truncated and division/remainder by
zero follow Lean's `x / 0 = 0`, `x % 0 = x` conventions. Overflow still faults (including
`shiftLeftChecked` returning `none` when `x ≠ 0` and `w ≤ y`). -/
def Semantics.totalNat : Semantics standardSignature where
  interp w
    | .bin f, args => f.evalTotalNat w (args 0) (args 1)
    | .width, _ => some w

/-- Interpreting `.bin f` under `Semantics.totalNat` evaluates `f.evalTotalNat`. -/
@[simp]
theorem Semantics.totalNat_interp_bin (w : ℕ) (f : BinOp) (args : Fin 2 → ℕ) :
    Semantics.totalNat.interp w (.bin f) args = f.evalTotalNat w (args 0) (args 1) := rfl

/-- Interpreting `.width` under `Semantics.totalNat` at word width `w` returns `some w`. -/
@[simp]
theorem Semantics.totalNat_interp_width (w : ℕ) (args : Fin 0 → ℕ) :
    Semantics.totalNat.interp w .width args = some w := rfl

/-- Under `Semantics.totalNat`, an operation is width-monotonic iff it is not `.width`. -/
@[simp]
theorem Semantics.totalNat_widthMono_iff {f : StandardOp} :
    Semantics.totalNat.WidthMono f ↔ f ≠ .width := by
  constructor
  · rintro h rfl
    have h01 := h (w := 0) (w' := 1) (args := Fin.elim0) (val := 0)
      (fun i => i.elim0) rfl (fits_zero 0) (Nat.zero_le 1)
    simp at h01
  · intro hf _ _ _ _ _ h _ hw
    cases f with
    | bin _ => exact BinOp.evalTotalNat_mono h hw
    | width => exact absurd rfl hf

/-- Every defined operation under `Semantics.exact` evaluates identically under
`Semantics.totalNat`. -/
theorem Semantics.exact_refines_totalNat : Semantics.exact.Refines Semantics.totalNat := by
  intro w f args val _ h _
  cases f with
  | bin _ => exact BinOp.evalTotalNat_of_evalExact_eq_some h
  | width => exact h

end Cslib.WordRAM
