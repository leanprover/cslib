/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

public import Cslib.Init

/-!
# Operation signatures and semantics for word RAMs

Word-RAM models vary in their primitive arithmetic and logical instructions: for example,
[Hagerup][Hagerup1998] distinguishes the restricted RAM (without multiplication or integer division)
from the multiplication RAM, and the AC⁰ RAM restricts operations to those computable by
constant-depth circuits of size polynomial in the word length `w` [Andersson, Miltersen and
Thorup][AnderssonMiltersenThorup1999].

Words at width `w` have syntactic type `BitVec w`, so every ALU operand and result is a `w`-bit
unsigned word by construction without an extrinsic boundedness invariant. This module separates
operation syntax from per-width semantics:

* `Cslib.WordRAM.Signature`: operation symbols and finite arities, independent of evaluation
  (mirroring `Cslib.Circuits.Signature` without coupling word RAMs to circuits).
* `Cslib.WordRAM.Semantics`: an extensional partial per-width evaluation of a `Signature` on
  `BitVec w`, together with the intrinsic monotonicity predicate
  `Cslib.WordRAM.Semantics.WidthMono` (under zero-extension `BitVec.setWidth`) and semantic
  refinement `Cslib.WordRAM.Semantics.Refines`.

Separating `Signature` from `Semantics` lets a program run under multiple interpretations of the
same instruction symbols. This module provides `Cslib.WordRAM.standardSignature` (binary arithmetic,
bitwise AND/OR/XOR, shifts, and a nullary word-width query) with two semantics:

* `Cslib.WordRAM.Semantics.exact`: the primary semantics, faulting on overflow (`add`, `mul`,
  `shiftLeft`), subtraction underflow (`sub`), and division or remainder by zero (`div`, `mod`).
* `Cslib.WordRAM.Semantics.totalNat`: a Lean-`Nat` variant using truncated subtraction and Lean's
  `x / 0 = 0`, `x % 0 = x` conventions (still faulting on word overflow), refined by
  `Semantics.exact`.

Compared with [Hagerup][Hagerup1998] and [Fredman and Willard][FredmanWillard1993],
`standardSignature` and its two semantics differ in four deliberate ways, following the
overflow-faulting model of [MIT–ULB CompGeom Group][Tromino2025]:

1. Arithmetic is unsigned and faults on overflow rather than wrapping modulo `2 ^ w`; subtraction
   underflow faults under `Semantics.exact` and clamps to `0#w` under `Semantics.totalNat` (where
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

/-! ## `BitVec` zero-extension lemmas -/

/-- Zero-extending a `w`-bit word to `w' ≥ w` preserves its unsigned integer value. -/
theorem toNat_setWidth_of_le {w w' : ℕ} (x : BitVec w) (hw : w ≤ w') :
    (x.setWidth w').toNat = x.toNat := by
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (x.isLt.trans_le (Nat.pow_le_pow_right Nat.two_pos hw))

/-- Zero-extending `BitVec.ofNat w v` to `w' ≥ w` when `v < 2 ^ w` yields `BitVec.ofNat w' v`. -/
theorem setWidth_ofNat_of_lt {w w' v : ℕ} (hv : v < 2 ^ w) (hw : w ≤ w') :
    (BitVec.ofNat w v).setWidth w' = BitVec.ofNat w' v := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_setWidth_of_le _ hw, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt (hv.trans_le (Nat.pow_le_pow_right Nat.two_pos hw))]

/-- Zero-extension to `w' ≥ w` is injective. -/
theorem setWidth_injective_of_le {w w' : ℕ} (hw : w ≤ w') :
    Function.Injective (BitVec.setWidth w' : BitVec w → BitVec w') := by
  intro x y h
  apply BitVec.eq_of_toNat_eq
  have := congrArg BitVec.toNat h
  rwa [toNat_setWidth_of_le _ hw, toNat_setWidth_of_le _ hw] at this

/-- Zero-extension to `w' ≥ w` reflects `<`. -/
theorem setWidth_lt_setWidth_iff {w w' : ℕ} {x y : BitVec w} (hw : w ≤ w') :
    x.setWidth w' < y.setWidth w' ↔ x < y := by
  simp only [BitVec.lt_def, toNat_setWidth_of_le _ hw]

/-- Zero-extension to `w' ≥ w` reflects `≤`. -/
theorem setWidth_le_setWidth_iff {w w' : ℕ} {x y : BitVec w} (hw : w ≤ w') :
    x.setWidth w' ≤ y.setWidth w' ↔ x ≤ y := by
  simp only [BitVec.le_def, toNat_setWidth_of_le _ hw]

/-! ## Operation signatures and semantics -/

/-- A signature of primitive word-RAM operation symbols with fixed finite arities, independent of
their interpretation. -/
structure Signature where
  /-- Primitive operation symbols. -/
  Op : Type u
  /-- Number of register arguments taken by each operation symbol. -/
  arity : Op → ℕ

/-- Per-width operational semantics for a `Signature`.

`interp w f args` evaluates `f` on `w`-bit words and returns `none` when `f` is undefined or
overflows at word width `w` (causing a fault). -/
@[ext]
structure Semantics (σ : Signature.{u}) where
  /-- Partial evaluation of an operation on `w`-bit words; `none` signals a fault. -/
  interp : (w : ℕ) → (f : σ.Op) → (Fin (σ.arity f) → BitVec w) → Option (BitVec w)

/-- Operation `f` is width-monotonic under `S`: whenever `f` produces a `w`-bit result `val` from
`w`-bit arguments `args`, evaluating `f` on the zero-extended arguments at any larger width
`w' ≥ w` returns `val.setWidth w'`. -/
def Semantics.WidthMono {σ : Signature.{u}} (S : Semantics σ) (f : σ.Op) : Prop :=
  ∀ ⦃w w' : ℕ⦄ ⦃args : Fin (σ.arity f) → BitVec w⦄ ⦃val : BitVec w⦄,
    S.interp w f args = some val → w ≤ w' →
    S.interp w' f (fun i => (args i).setWidth w') = some (val.setWidth w')

/-- `S₁.Refines S₂`: every value returned by `S₁` is returned identically by `S₂`, while `S₂` may
additionally define values where `S₁` faults. -/
def Semantics.Refines {σ : Signature.{u}} (S₁ S₂ : Semantics σ) : Prop :=
  ∀ ⦃w : ℕ⦄ ⦃f : σ.Op⦄ ⦃args : Fin (σ.arity f) → BitVec w⦄ ⦃val : BitVec w⦄,
    S₁.interp w f args = some val → S₂.interp w f args = some val

/-- Refinement of semantics is reflexive. -/
@[refl]
theorem Semantics.Refines.refl {σ : Signature.{u}} (S : Semantics σ) : S.Refines S :=
  fun _ _ _ _ h => h

/-- Refinement of semantics is transitive. -/
@[trans]
theorem Semantics.Refines.trans {σ : Signature.{u}} {S₁ S₂ S₃ : Semantics σ}
    (h₁ : S₁.Refines S₂) (h₂ : S₂.Refines S₃) : S₁.Refines S₃ :=
  fun _ _ _ _ h => h₂ (h₁ h)

/-! ## Binary and standard operations -/

/-- Binary arithmetic, bitwise, and shift operations of `standardSignature`. -/
inductive BinOp where
  /-- Addition (`x + y`, faulting on overflow). -/
  | add
  /-- Subtraction (`x - y`). -/
  | sub
  /-- Multiplication (`x * y`, faulting on overflow). -/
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
  /-- Exact left shift (`x <<< y`, faulting on overflow). -/
  | shiftLeft
  /-- Logical right shift (`x >>> y`). -/
  | shiftRight
  deriving DecidableEq, Repr

/-- Width-guarded exact left shift on `BitVec w`: returns `some 0#w` when `x = 0#w`, returns
`some (x <<< y)` when `y.toNat < w` and `x.toNat <<< y.toNat < 2 ^ w`, and faults (`none`)
otherwise. Checking `y.toNat < w` before computing `x.toNat <<< y.toNat` avoids allocating
arbitrarily large natural numbers during computable execution while preserving exact overflow
semantics (`shiftLeftChecked_eq_some_iff`). -/
def shiftLeftChecked {w : ℕ} (x y : BitVec w) : Option (BitVec w) :=
  if x = 0#w then some 0#w
  else if y.toNat < w then
    if x.toNat <<< y.toNat < 2 ^ w then some (x <<< y) else none
  else none

/-- `shiftLeftChecked x y = some val` iff the exact shift `x.toNat <<< y.toNat` fits in `w` bits
and `x <<< y = val`. -/
theorem shiftLeftChecked_eq_some_iff {w : ℕ} {x y val : BitVec w} :
    shiftLeftChecked x y = some val ↔ x.toNat <<< y.toNat < 2 ^ w ∧ x <<< y = val := by
  unfold shiftLeftChecked
  by_cases hx : x = 0#w
  · subst hx
    simp [Nat.two_pow_pos]
  · simp only [hx, ↓reduceIte]
    constructor
    · intro h
      split at h
      · split at h
        · next hov => exact ⟨hov, Option.some.inj h⟩
        · cases h
      · cases h
    · rintro ⟨hov, rfl⟩
      have hpos : 0 < x.toNat := Nat.pos_of_ne_zero fun h0 =>
        hx (BitVec.eq_of_toNat_eq (by simpa using h0))
      have hpow : 2 ^ y.toNat ≤ x.toNat <<< y.toNat := by
        rw [Nat.shiftLeft_eq]
        exact Nat.le_mul_of_pos_left (2 ^ y.toNat) hpos
      have hyw : y.toNat < w :=
        (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp (hpow.trans_lt hov)
      simp [hyw, hov]

/-- `shiftLeftChecked` is monotonic under zero-extension to `w' ≥ w`. -/
theorem shiftLeftChecked_mono {w w' : ℕ} {x y val : BitVec w}
    (h : shiftLeftChecked x y = some val) (hw : w ≤ w') :
    shiftLeftChecked (x.setWidth w') (y.setWidth w') = some (val.setWidth w') := by
  obtain ⟨hov, rfl⟩ := shiftLeftChecked_eq_some_iff.1 h
  have hov' : (x.setWidth w').toNat <<< (y.setWidth w').toNat < 2 ^ w' := by
    rw [toNat_setWidth_of_le _ hw, toNat_setWidth_of_le _ hw]
    exact hov.trans_le (Nat.pow_le_pow_right Nat.two_pos hw)
  refine shiftLeftChecked_eq_some_iff.2 ⟨hov', BitVec.eq_of_toNat_eq ?_⟩
  rw [toNat_setWidth_of_le _ hw]
  simp [toNat_setWidth_of_le _ hw, Nat.mod_eq_of_lt hov,
    Nat.mod_eq_of_lt (hov.trans_le (Nat.pow_le_pow_right Nat.two_pos hw))]

/-- Exact partial evaluation of a binary operation on `BitVec w`: overflow on `add`, `mul`, or
`shiftLeft`, subtraction below zero, and division or remainder by zero return `none`. -/
def BinOp.evalExact (f : BinOp) {w : ℕ} (x y : BitVec w) : Option (BitVec w) :=
  match f with
  | .add => if x.toNat + y.toNat < 2 ^ w then some (x + y) else none
  | .sub => if y ≤ x then some (x - y) else none
  | .mul => if x.toNat * y.toNat < 2 ^ w then some (x * y) else none
  | .div => if y = 0#w then none else some (x / y)
  | .mod => if y = 0#w then none else some (x % y)
  | .and => some (x &&& y)
  | .or => some (x ||| y)
  | .xor => some (x ^^^ y)
  | .shiftLeft => shiftLeftChecked x y
  | .shiftRight => some (x >>> y)

/-- `BinOp.evalExact` on `.add`. -/
@[simp] theorem BinOp.evalExact_add {w : ℕ} (x y : BitVec w) :
    BinOp.add.evalExact x y = if x.toNat + y.toNat < 2 ^ w then some (x + y) else none := rfl
/-- `BinOp.evalExact` on `.sub`. -/
@[simp] theorem BinOp.evalExact_sub {w : ℕ} (x y : BitVec w) :
    BinOp.sub.evalExact x y = if y ≤ x then some (x - y) else none := rfl
/-- `BinOp.evalExact` on `.mul`. -/
@[simp] theorem BinOp.evalExact_mul {w : ℕ} (x y : BitVec w) :
    BinOp.mul.evalExact x y = if x.toNat * y.toNat < 2 ^ w then some (x * y) else none := rfl
/-- `BinOp.evalExact` on `.div`. -/
@[simp] theorem BinOp.evalExact_div {w : ℕ} (x y : BitVec w) :
    BinOp.div.evalExact x y = if y = 0#w then none else some (x / y) := rfl
/-- `BinOp.evalExact` on `.mod`. -/
@[simp] theorem BinOp.evalExact_mod {w : ℕ} (x y : BitVec w) :
    BinOp.mod.evalExact x y = if y = 0#w then none else some (x % y) := rfl
/-- `BinOp.evalExact` on `.and`. -/
@[simp] theorem BinOp.evalExact_and {w : ℕ} (x y : BitVec w) :
    BinOp.and.evalExact x y = some (x &&& y) := rfl
/-- `BinOp.evalExact` on `.or`. -/
@[simp] theorem BinOp.evalExact_or {w : ℕ} (x y : BitVec w) :
    BinOp.or.evalExact x y = some (x ||| y) := rfl
/-- `BinOp.evalExact` on `.xor`. -/
@[simp] theorem BinOp.evalExact_xor {w : ℕ} (x y : BitVec w) :
    BinOp.xor.evalExact x y = some (x ^^^ y) := rfl
/-- `BinOp.evalExact` on `.shiftLeft`. -/
@[simp] theorem BinOp.evalExact_shiftLeft {w : ℕ} (x y : BitVec w) :
    BinOp.shiftLeft.evalExact x y = shiftLeftChecked x y := rfl
/-- `BinOp.evalExact` on `.shiftRight`. -/
@[simp] theorem BinOp.evalExact_shiftRight {w : ℕ} (x y : BitVec w) :
    BinOp.shiftRight.evalExact x y = some (x >>> y) := rfl

/-- Lean-`Nat` evaluation of a binary operation on `BitVec w`: overflow on `add`, `mul`, and
`shiftLeft` still returns `none`, while subtraction saturates at `0#w` and division/remainder by
`0#w` follow Lean's `x / 0#w = 0#w`, `x % 0#w = x` conventions. -/
def BinOp.evalTotalNat (f : BinOp) {w : ℕ} (x y : BitVec w) : Option (BitVec w) :=
  match f with
  | .add => if x.toNat + y.toNat < 2 ^ w then some (x + y) else none
  | .sub => some (if y ≤ x then x - y else 0#w)
  | .mul => if x.toNat * y.toNat < 2 ^ w then some (x * y) else none
  | .div => some (x / y)
  | .mod => some (x % y)
  | .and => some (x &&& y)
  | .or => some (x ||| y)
  | .xor => some (x ^^^ y)
  | .shiftLeft => shiftLeftChecked x y
  | .shiftRight => some (x >>> y)

/-- `BinOp.evalTotalNat` on `.add`. -/
@[simp] theorem BinOp.evalTotalNat_add {w : ℕ} (x y : BitVec w) :
    BinOp.add.evalTotalNat x y = if x.toNat + y.toNat < 2 ^ w then some (x + y) else none := rfl
/-- `BinOp.evalTotalNat` on `.sub`. -/
@[simp] theorem BinOp.evalTotalNat_sub {w : ℕ} (x y : BitVec w) :
    BinOp.sub.evalTotalNat x y = some (if y ≤ x then x - y else 0#w) := rfl
/-- `BinOp.evalTotalNat` on `.mul`. -/
@[simp] theorem BinOp.evalTotalNat_mul {w : ℕ} (x y : BitVec w) :
    BinOp.mul.evalTotalNat x y = if x.toNat * y.toNat < 2 ^ w then some (x * y) else none := rfl
/-- `BinOp.evalTotalNat` on `.div`. -/
@[simp] theorem BinOp.evalTotalNat_div {w : ℕ} (x y : BitVec w) :
    BinOp.div.evalTotalNat x y = some (x / y) := rfl
/-- `BinOp.evalTotalNat` on `.mod`. -/
@[simp] theorem BinOp.evalTotalNat_mod {w : ℕ} (x y : BitVec w) :
    BinOp.mod.evalTotalNat x y = some (x % y) := rfl
/-- `BinOp.evalTotalNat` on `.and`. -/
@[simp] theorem BinOp.evalTotalNat_and {w : ℕ} (x y : BitVec w) :
    BinOp.and.evalTotalNat x y = some (x &&& y) := rfl
/-- `BinOp.evalTotalNat` on `.or`. -/
@[simp] theorem BinOp.evalTotalNat_or {w : ℕ} (x y : BitVec w) :
    BinOp.or.evalTotalNat x y = some (x ||| y) := rfl
/-- `BinOp.evalTotalNat` on `.xor`. -/
@[simp] theorem BinOp.evalTotalNat_xor {w : ℕ} (x y : BitVec w) :
    BinOp.xor.evalTotalNat x y = some (x ^^^ y) := rfl
/-- `BinOp.evalTotalNat` on `.shiftLeft`. -/
@[simp] theorem BinOp.evalTotalNat_shiftLeft {w : ℕ} (x y : BitVec w) :
    BinOp.shiftLeft.evalTotalNat x y = shiftLeftChecked x y := rfl
/-- `BinOp.evalTotalNat` on `.shiftRight`. -/
@[simp] theorem BinOp.evalTotalNat_shiftRight {w : ℕ} (x y : BitVec w) :
    BinOp.shiftRight.evalTotalNat x y = some (x >>> y) := rfl

/-- Whenever `BinOp.evalExact` succeeds, `BinOp.evalTotalNat` returns the same word. -/
theorem BinOp.evalTotalNat_of_evalExact_eq_some {w : ℕ} {f : BinOp} {x y val : BitVec w}
    (h : f.evalExact x y = some val) : f.evalTotalNat x y = some val := by
  cases f with
  | sub =>
    simp only [evalExact_sub, evalTotalNat_sub] at h ⊢
    split at h
    · next hle => simpa [hle] using h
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

/-- `BinOp.evalExact` is monotonic under zero-extension to `w' ≥ w`. -/
theorem BinOp.evalExact_mono {w w' : ℕ} {f : BinOp} {x y val : BitVec w}
    (h : f.evalExact x y = some val) (hw : w ≤ w') :
    f.evalExact (x.setWidth w') (y.setWidth w') = some (val.setWidth w') := by
  have hpow : 2 ^ w ≤ 2 ^ w' := Nat.pow_le_pow_right Nat.two_pos hw
  have htoNat : ∀ z : BitVec w, (z.setWidth w').toNat = z.toNat := fun z =>
    toNat_setWidth_of_le z hw
  cases f with
  | add =>
    simp only [evalExact_add] at h ⊢
    split at h
    · next hov =>
      cases h
      have hov' : (x.setWidth w').toNat + (y.setWidth w').toNat < 2 ^ w' := by
        rw [htoNat, htoNat]; omega
      simp only [hov', ↓reduceIte, Option.some.injEq]
      exact BitVec.eq_of_toNat_eq (by
        simp [htoNat, Nat.mod_eq_of_lt hov, Nat.mod_eq_of_lt (hov.trans_le hpow)])
    · cases h
  | sub =>
    simp only [evalExact_sub] at h ⊢
    split at h
    · next hle =>
      cases h
      have hle' : y.setWidth w' ≤ x.setWidth w' := (setWidth_le_setWidth_iff hw).2 hle
      simp only [hle', ↓reduceIte, Option.some.injEq]
      exact BitVec.eq_of_toNat_eq (by
        rw [BitVec.toNat_sub_of_le hle', htoNat, htoNat, htoNat, BitVec.toNat_sub_of_le hle])
    · cases h
  | mul =>
    simp only [evalExact_mul] at h ⊢
    split at h
    · next hov =>
      cases h
      have hov' : (x.setWidth w').toNat * (y.setWidth w').toNat < 2 ^ w' := by
        rw [htoNat, htoNat]; exact hov.trans_le hpow
      simp only [hov', ↓reduceIte, Option.some.injEq]
      exact BitVec.eq_of_toNat_eq (by
        simp [htoNat, Nat.mod_eq_of_lt hov, Nat.mod_eq_of_lt (hov.trans_le hpow)])
    · cases h
  | div =>
    simp only [evalExact_div] at h ⊢
    split at h
    · cases h
    · next hne =>
      cases h
      have hne' : y.setWidth w' ≠ 0#w' := fun h0 =>
        hne (setWidth_injective_of_le hw (by simpa using h0))
      simp only [hne', ↓reduceIte, Option.some.injEq]
      exact BitVec.eq_of_toNat_eq (by simp [htoNat])
  | mod =>
    simp only [evalExact_mod] at h ⊢
    split at h
    · cases h
    · next hne =>
      cases h
      have hne' : y.setWidth w' ≠ 0#w' := fun h0 =>
        hne (setWidth_injective_of_le hw (by simpa using h0))
      simp only [hne', ↓reduceIte, Option.some.injEq]
      exact BitVec.eq_of_toNat_eq (by simp [htoNat])
  | and =>
    cases h; exact congrArg some (BitVec.eq_of_toNat_eq (by simp [htoNat]))
  | or =>
    cases h; exact congrArg some (BitVec.eq_of_toNat_eq (by simp [htoNat]))
  | xor =>
    cases h; exact congrArg some (BitVec.eq_of_toNat_eq (by simp [htoNat]))
  | shiftLeft => exact shiftLeftChecked_mono h hw
  | shiftRight =>
    cases h; exact congrArg some (BitVec.eq_of_toNat_eq (by simp [htoNat]))

/-- `BinOp.evalTotalNat` is monotonic under zero-extension to `w' ≥ w`. -/
theorem BinOp.evalTotalNat_mono {w w' : ℕ} {f : BinOp} {x y val : BitVec w}
    (h : f.evalTotalNat x y = some val) (hw : w ≤ w') :
    f.evalTotalNat (x.setWidth w') (y.setWidth w') = some (val.setWidth w') := by
  have htoNat : ∀ z : BitVec w, (z.setWidth w').toNat = z.toNat := fun z =>
    toNat_setWidth_of_le z hw
  cases f with
  | sub =>
    cases h
    simp only [evalTotalNat_sub, setWidth_le_setWidth_iff hw, Option.some.injEq]
    split
    · next hle =>
      exact BitVec.eq_of_toNat_eq (by
        rw [BitVec.toNat_sub_of_le ((setWidth_le_setWidth_iff hw).2 hle),
          htoNat, htoNat, htoNat, BitVec.toNat_sub_of_le hle])
    · simp
  | div =>
    cases h; exact congrArg some (BitVec.eq_of_toNat_eq (by simp [htoNat]))
  | mod =>
    cases h; exact congrArg some (BitVec.eq_of_toNat_eq (by simp [htoNat]))
  | add => exact BinOp.evalExact_mono (f := .add) h hw
  | mul => exact BinOp.evalExact_mono (f := .mul) h hw
  | and => exact BinOp.evalExact_mono (f := .and) h hw
  | or => exact BinOp.evalExact_mono (f := .or) h hw
  | xor => exact BinOp.evalExact_mono (f := .xor) h hw
  | shiftLeft => exact BinOp.evalExact_mono (f := .shiftLeft) h hw
  | shiftRight => exact BinOp.evalExact_mono (f := .shiftRight) h hw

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

/-- Exact word-RAM semantics for `standardSignature`: overflow (`add`, `mul`, `shiftLeft`),
subtraction below zero, and division or remainder by zero fault (`none`), while `.width` returns
`some (BitVec.ofNat w w)`. -/
def Semantics.exact : Semantics standardSignature where
  interp w
    | .bin f, args => f.evalExact (args 0) (args 1)
    | .width, _ => some (BitVec.ofNat w w)

/-- Interpreting `.bin f` under `Semantics.exact` evaluates `f.evalExact`. -/
@[simp]
theorem Semantics.exact_interp_bin (w : ℕ) (f : BinOp) (args : Fin 2 → BitVec w) :
    Semantics.exact.interp w (.bin f) args = f.evalExact (args 0) (args 1) := rfl

/-- Interpreting `.width` under `Semantics.exact` at word width `w` returns
`some (BitVec.ofNat w w)`. -/
@[simp]
theorem Semantics.exact_interp_width (w : ℕ) (args : Fin 0 → BitVec w) :
    Semantics.exact.interp w .width args = some (BitVec.ofNat w w) := rfl

/-- Under `Semantics.exact`, an operation is width-monotonic iff it is not `.width`. -/
@[simp]
theorem Semantics.exact_widthMono_iff {f : StandardOp} :
    Semantics.exact.WidthMono f ↔ f ≠ .width := by
  constructor
  · rintro h rfl
    have h01 := h (w := 0) (w' := 1) (args := Fin.elim0) (val := 0#0) rfl (Nat.zero_le 1)
    simp at h01
  · intro hf _ _ _ _ h hw
    cases f with
    | bin _ => exact BinOp.evalExact_mono h hw
    | width => exact absurd rfl hf

/-- Lean-`Nat` semantics for `standardSignature`: subtraction saturates at `0#w` and
division/remainder by `0#w` follow Lean's `x / 0#w = 0#w`, `x % 0#w = x` conventions. Overflow
on `add`, `mul`, and `shiftLeft` still faults. -/
def Semantics.totalNat : Semantics standardSignature where
  interp w
    | .bin f, args => f.evalTotalNat (args 0) (args 1)
    | .width, _ => some (BitVec.ofNat w w)

/-- Interpreting `.bin f` under `Semantics.totalNat` evaluates `f.evalTotalNat`. -/
@[simp]
theorem Semantics.totalNat_interp_bin (w : ℕ) (f : BinOp) (args : Fin 2 → BitVec w) :
    Semantics.totalNat.interp w (.bin f) args = f.evalTotalNat (args 0) (args 1) := rfl

/-- Interpreting `.width` under `Semantics.totalNat` at word width `w` returns
`some (BitVec.ofNat w w)`. -/
@[simp]
theorem Semantics.totalNat_interp_width (w : ℕ) (args : Fin 0 → BitVec w) :
    Semantics.totalNat.interp w .width args = some (BitVec.ofNat w w) := rfl

/-- Under `Semantics.totalNat`, an operation is width-monotonic iff it is not `.width`. -/
@[simp]
theorem Semantics.totalNat_widthMono_iff {f : StandardOp} :
    Semantics.totalNat.WidthMono f ↔ f ≠ .width := by
  constructor
  · rintro h rfl
    have h01 := h (w := 0) (w' := 1) (args := Fin.elim0) (val := 0#0) rfl (Nat.zero_le 1)
    simp at h01
  · intro hf _ _ _ _ h hw
    cases f with
    | bin _ => exact BinOp.evalTotalNat_mono h hw
    | width => exact absurd rfl hf

/-- Every defined operation under `Semantics.exact` evaluates identically under
`Semantics.totalNat`. -/
theorem Semantics.exact_refines_totalNat : Semantics.exact.Refines Semantics.totalNat := by
  intro w f args val h
  cases f with
  | bin _ => exact BinOp.evalTotalNat_of_evalExact_eq_some h
  | width => exact h

end Cslib.WordRAM
