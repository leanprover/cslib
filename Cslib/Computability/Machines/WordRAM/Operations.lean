/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

public import Cslib.Computability.Circuit.Signature

/-!
# Operation signatures and semantics for word RAMs

Separates word-RAM operation syntax (`Signature`, reusing `Cslib.Circuits.Signature`) from
per-width partial evaluation on `BitVec w` (`Semantics`), so one fixed program runs under multiple
interpretations (e.g. restricted RAM [Hagerup][Hagerup1998], AC⁰ RAM [Andersson, Miltersen and
Thorup][AnderssonMiltersenThorup1999], or multiplication RAM
[Fredman and Willard][FredmanWillard1993]).

`standardSignature` provides ten binary operations (`BinOp`), nullary natural literals, and a
word-width query, following the overflow-faulting model of [MIT–ULB CompGeom Group][Tromino2025]:

* `Semantics.exact` faults on overflow (`const`, `add`, `mul`, `shiftLeft`), subtraction underflow,
  and division or remainder by zero.
* `Semantics.totalNat` clamps underflowing subtraction to `0#w` and follows Lean's `x / 0 = 0`,
  `x % 0 = x` conventions while still faulting on overflow, and is refined by `Semantics.exact`.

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

/-! ## Operation signatures and semantics -/

/-- A signature of primitive word-RAM operation symbols with fixed finite arities, independent of
their interpretation. -/
abbrev Signature := Circuits.Signature.{u}

/-- Per-width operational semantics for a `Signature`.

`interp w f args` evaluates `f` on `w`-bit words and returns `none` when `f` is undefined or
overflows at word width `w` (causing a fault). -/
@[ext]
structure Semantics (σ : Signature.{u}) where
  /-- Partial evaluation of an operation on `w`-bit words; `none` signals a fault. -/
  interp : (w : ℕ) → (f : σ.Op) → (Fin (σ.Arity f) → BitVec w) → Option (BitVec w)

/-- `S₁.Refines S₂`: every value returned by `S₁` is returned identically by `S₂`, while `S₂` may
additionally define values where `S₁` faults. -/
def Semantics.Refines {σ : Signature.{u}} (S₁ S₂ : Semantics σ) : Prop :=
  ∀ ⦃w : ℕ⦄ ⦃f : σ.Op⦄ ⦃args : Fin (σ.Arity f) → BitVec w⦄ ⦃val : BitVec w⦄,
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

/-- Width-guarded exact left shift on `BitVec w`: returns `some 0#w` when `x = 0#w`, returns
`some (x <<< y)` when `y.toNat < w` and `x.toNat <<< y.toNat < 2 ^ w`, and faults (`none`)
otherwise. Checking `y.toNat < w` avoids allocating large naturals during evaluation while
preserving exact overflow semantics (`shiftLeftChecked_eq_some_iff`). -/
def shiftLeftChecked {w : ℕ} (x y : BitVec w) : Option (BitVec w) :=
  if x = 0#w then some 0#w
  else if y.toNat < w then
    if x.toNat <<< y.toNat < 2 ^ w then some (x <<< y) else none
  else none

/-- `shiftLeftChecked x y = some val` iff `x.toNat <<< y.toNat < 2 ^ w` and `x <<< y = val`. -/
theorem shiftLeftChecked_eq_some_iff {w : ℕ} {x y val : BitVec w} :
    shiftLeftChecked x y = some val ↔ x.toNat <<< y.toNat < 2 ^ w ∧ x <<< y = val := by
  unfold shiftLeftChecked
  by_cases hx : x = 0#w
  · subst hx
    simp [Nat.two_pow_pos]
  · by_cases hov : x.toNat <<< y.toNat < 2 ^ w
    · have hpow : 2 ^ y.toNat ≤ x.toNat <<< y.toNat := by
        rw [Nat.shiftLeft_eq]
        exact Nat.le_mul_of_pos_left (2 ^ y.toNat) (BitVec.toNat_pos_of_ne_zero hx)
      have hyw : y.toNat < w :=
        (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp (hpow.trans_lt hov)
      simp [hx, hyw, hov]
    · by_cases hy : y.toNat < w <;> simp [hx, hy, hov]

/-- Exact partial evaluation of a binary operation on `BitVec w`: overflow on `add`, `mul`, or
`shiftLeft`, subtraction below zero, and division or remainder by zero return `none`. -/
@[simp]
def BinOp.evalExact : BinOp → {w : ℕ} → BitVec w → BitVec w → Option (BitVec w)
  | .add, w, x, y => if x.toNat + y.toNat < 2 ^ w then some (x + y) else none
  | .sub, _, x, y => if y ≤ x then some (x - y) else none
  | .mul, w, x, y => if x.toNat * y.toNat < 2 ^ w then some (x * y) else none
  | .div, w, x, y => if y = 0#w then none else some (x / y)
  | .mod, w, x, y => if y = 0#w then none else some (x % y)
  | .and, _, x, y => some (x &&& y)
  | .or, _, x, y => some (x ||| y)
  | .xor, _, x, y => some (x ^^^ y)
  | .shiftLeft, _, x, y => shiftLeftChecked x y
  | .shiftRight, _, x, y => some (x >>> y)

/-- Lean-`Nat` evaluation of a binary operation on `BitVec w`: matches `BinOp.evalExact` except
that subtraction saturates at `0#w` and division/remainder by `0#w` follow Lean's `x / 0#w = 0#w`,
`x % 0#w = x` conventions. Overflow on `add`, `mul`, and `shiftLeft` still returns `none`. -/
@[simp]
def BinOp.evalTotalNat : BinOp → {w : ℕ} → BitVec w → BitVec w → Option (BitVec w)
  | .add, w, x, y => if x.toNat + y.toNat < 2 ^ w then some (x + y) else none
  | .sub, w, x, y => some (if y ≤ x then x - y else 0#w)
  | .mul, w, x, y => if x.toNat * y.toNat < 2 ^ w then some (x * y) else none
  | .div, _, x, y => some (x / y)
  | .mod, _, x, y => some (x % y)
  | .and, _, x, y => some (x &&& y)
  | .or, _, x, y => some (x ||| y)
  | .xor, _, x, y => some (x ^^^ y)
  | .shiftLeft, _, x, y => shiftLeftChecked x y
  | .shiftRight, _, x, y => some (x >>> y)

/-- Whenever `BinOp.evalExact` succeeds, `BinOp.evalTotalNat` returns the same word. -/
theorem BinOp.evalTotalNat_of_evalExact_eq_some {w : ℕ} {f : BinOp} {x y val : BitVec w}
    (h : f.evalExact x y = some val) : f.evalTotalNat x y = some val := by
  cases f with
  | sub =>
    simp only [evalExact, evalTotalNat] at h ⊢
    split at h
    · next hle => simpa [hle] using h
    · cases h
  | div | mod =>
    simp only [evalExact, evalTotalNat] at h ⊢
    split at h
    · cases h
    · exact h
  | add | mul | and | or | xor | shiftLeft | shiftRight =>
    exact h

/-- Standard operations, including nullary natural literals and a word-width query. -/
inductive StandardOp where
  /-- A binary operation. -/
  | bin (f : BinOp)
  /-- A natural literal, checked against the word width at execution time. -/
  | const (val : ℕ)
  /-- The word width `w`, taking no register arguments. -/
  | width
  deriving DecidableEq, Repr

/-- The arity of a standard operation. -/
abbrev StandardOp.arity : StandardOp → ℕ
  | .bin _ => 2
  | .const _ | .width => 0

/-- The signature of `StandardOp` symbols and their arities. -/
abbrev standardSignature : Signature.{0} where
  Op := StandardOp
  Arity := StandardOp.arity

/-! ## Named semantics for `standardSignature` -/

/-- Extend a choice of binary operations to the standard signature. Literals must fit in one
word, and the width query returns the word width itself. -/
def Semantics.ofBinOp (eval : BinOp → {w : ℕ} → BitVec w → BitVec w → Option (BitVec w)) :
    Semantics standardSignature where
  interp w
    | .bin f, args => eval f (args 0) (args 1)
    | .const n, _ => if n < 2 ^ w then some (BitVec.ofNat w n) else none
    | .width, _ => some (BitVec.ofNat w w)

/-- Interpreting `.bin f` under `Semantics.ofBinOp eval` evaluates `eval f`. -/
@[simp]
theorem Semantics.ofBinOp_interp_bin
    (eval : BinOp → {w : ℕ} → BitVec w → BitVec w → Option (BitVec w))
    (w : ℕ) (f : BinOp) (args : Fin 2 → BitVec w) :
    (Semantics.ofBinOp eval).interp w (.bin f) args = eval f (args 0) (args 1) := rfl

/-- A literal under `Semantics.ofBinOp` faults precisely when it does not fit in one word. -/
@[simp]
theorem Semantics.ofBinOp_interp_const
    (eval : BinOp → {w : ℕ} → BitVec w → BitVec w → Option (BitVec w))
    (w n : ℕ) (args : Fin 0 → BitVec w) :
    (Semantics.ofBinOp eval).interp w (.const n) args =
      if n < 2 ^ w then some (BitVec.ofNat w n) else none := rfl

/-- Interpreting `.width` under `Semantics.ofBinOp` returns `some (BitVec.ofNat w w)`. -/
@[simp]
theorem Semantics.ofBinOp_interp_width
    (eval : BinOp → {w : ℕ} → BitVec w → BitVec w → Option (BitVec w))
    (w : ℕ) (args : Fin 0 → BitVec w) :
    (Semantics.ofBinOp eval).interp w .width args = some (BitVec.ofNat w w) := rfl

/-- Exact word-RAM semantics for `standardSignature`. -/
abbrev Semantics.exact : Semantics standardSignature :=
  .ofBinOp BinOp.evalExact

/-- Lean-`Nat` word-RAM semantics for `standardSignature`. -/
abbrev Semantics.totalNat : Semantics standardSignature :=
  .ofBinOp BinOp.evalTotalNat

/-- Every defined operation under `Semantics.exact` evaluates identically under
`Semantics.totalNat`. -/
theorem Semantics.exact_refines_totalNat : Semantics.exact.Refines Semantics.totalNat := by
  intro w f args val h
  cases f with
  | bin _ => exact BinOp.evalTotalNat_of_evalExact_eq_some h
  | const _ | width => exact h

end Cslib.WordRAM
