/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module

public import Cslib.Computability.Circuit.Full
public import Mathlib.Algebra.Order.Floor.Div

/-!
# Aggregation in the full basis

This module synthesizes pointwise left folds over functions in a source set `s` using gates of
the full basis of arity `k` (`fullInterpretation (k := k)`).

Because the full basis contains every operation of arity at most `k`, any binary operation
`op : U → U → U` on the carrier `U` can be iterated inside a single gate: given an initial
accumulator function `init ∈ s` and up to `k - 1` functions `f_1, ..., f_r ∈ s`, one gate takes
all `r + 1 ≤ k` wires and computes `op (... (op (op (init x) (f_1 x)) (f_2 x)) ...) (f_r x)`
in one step (`full_foldl_one`).

Chaining `b` such gates absorbs `fs` in chunks of at most `k - 1` functions, passing each gate's
output wire as the accumulator input to the next gate (`full_foldl_of_length_le`):

```text
             f_1 ... f_{k-1}        f_k ... f_{2k-2}                      ... f_m
                |   |   |               |   |   |                          |   |
                v   v   v               v   v   v                          v   v
              +-----------+   acc_1   +-----------+  acc_2             +-----------+
 init ------->| foldl op  |---------->| foldl op  |-------> ... ------>| foldl op  |--> result
              +-----------+           +-----------+                    +-----------+
                 gate 1                  gate 2                           gate b
```

No algebraic laws (such as associativity, commutativity, or an identity element) are required
of `op`. For `k > 1`, folding `fs` into `init` therefore takes at most `fs.length ⌈/⌉ (k - 1)`
gates (`full_foldl`).

For a nonempty list `fs` of `z > 0` functions in a monoid (or additive monoid), using the head
of `fs` as `init` leaves `z - 1` remaining functions to fold in, giving the bound
`(z - 1) ⌈/⌉ (k - 1)` for pointwise products (`full_prod`) and sums (`full_sum`), including zero
gates for a singleton list.

When each available value is zero or a common target, `full_select` uses the same gate
budget to keep the first nonzero value. This works without a monoid structure.
-/

@[expose] public section

namespace Cslib.Circuits.Synthesis

variable {U : Type*} {n k b : ℕ} {s : Set ((Fin n → U) → U)}

/-- Synthesize a pointwise left fold of at most `k - 1` functions from `s` into `init ∈ s` using
a single gate of arity `k`.

Because `fullInterpretation (k := k)` contains every operation of arity at most `k`, one gate
takes `init` together with all elements of `fs` (`fs.length + 1 ≤ k` inputs in total) and
evaluates the iterated left fold directly:

```text
                +----------+
 init --------->|          |
 f_1  --------->|          |
  ...           | foldl op |--> op (... (op (op init f_1) f_2) ...) f_r
 f_r  --------->|          |
                +----------+
                  (1 gate; r + 1 <= k inputs)
```

No algebraic laws are required of `op`. -/
theorem full_foldl_one (op : U → U → U)
    (fs : List ((Fin n → U) → U)) (init : (Fin n → U) → U)
    (hinit : init ∈ s) (hfs : ∀ f ∈ fs, f ∈ s) (hlen : fs.length + 1 ≤ k) :
    Synthesis (fullInterpretation (k := k)) s
      {fun x => fs.foldl (fun acc f => op acc (f x)) (init x)} 1 := by
  let gateOp (v : Fin (fs.length + 1) → U) : U :=
    (List.ofFn fun i : Fin fs.length => v i.succ).foldl op (v 0)
  let args : Fin (fs.length + 1) → (Fin n → U) → U :=
    Fin.cons init fun i => fs[i.val]
  have hargs : ∀ i, args i ∈ s :=
    Fin.cases hinit fun i => hfs fs[i.val] (List.getElem_mem i.isLt)
  have hfun : (fun x => gateOp fun i => args i x) =
      fun x => fs.foldl (fun acc f => op acc (f x)) (init x) := by
    funext x
    change (List.ofFn fun i : Fin fs.length => fs[i.val] x).foldl op (init x) = _
    rw [List.ofFn_getElem_eq_map fs (fun f => f x), List.foldl_map]
  rw [← hfun]
  exact full_gate hlen gateOp args hargs

/-- Synthesize a pointwise left fold of `fs` into `init` using at most `b` gates of arity `k`,
whenever `fs.length ≤ b * (k - 1)`.

Each gate folds a chunk of up to `k - 1` functions from `fs` into the running accumulator via
`full_foldl_one`. No algebraic laws are required of `op`. -/
theorem full_foldl_of_length_le (op : U → U → U)
    (fs : List ((Fin n → U) → U)) (init : (Fin n → U) → U)
    (hinit : init ∈ s) (hfs : ∀ f ∈ fs, f ∈ s) (hb : fs.length ≤ b * (k - 1)) :
    Synthesis (fullInterpretation (k := k)) s
      {fun x => fs.foldl (fun acc f => op acc (f x)) (init x)} b := by
  by_cases hk : 1 < k
  · induction b generalizing s init fs with
    | zero =>
      rw [Nat.zero_mul] at hb
      have hnil : fs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hb)
      subst hnil
      exact of_mem hinit
    | succ b ih =>
      let front := fs.take (k - 1)
      let rest := fs.drop (k - 1)
      let next : (Fin n → U) → U := fun x => front.foldl (fun acc f => op acc (f x)) (init x)
      have hfront : ∀ f ∈ front, f ∈ s := fun f hf => hfs f (List.mem_of_mem_take hf)
      have hstep : Synthesis (fullInterpretation (k := k)) s {next} 1 :=
        full_foldl_one op front init hinit hfront (by simp only [front, List.length_take]; omega)
      have hrest_mem : ∀ f ∈ rest, f ∈ s ∪ {next} :=
        fun f hf => Set.mem_union_left _ (hfs f (List.mem_of_mem_drop hf))
      have hrest_len : rest.length ≤ b * (k - 1) := by
        simp only [rest, List.length_drop]
        rw [Nat.succ_mul] at hb
        omega
      have htail : Synthesis (fullInterpretation (k := k)) (s ∪ {next})
          {fun x => rest.foldl (fun acc f => op acc (f x)) (next x)} b :=
        ih rest next (Set.mem_union_right _ rfl) hrest_mem hrest_len
      have hfold :
          (fun x => rest.foldl (fun acc f => op acc (f x)) (next x)) =
            fun x => fs.foldl (fun acc f => op acc (f x)) (init x) := by
        funext x
        rw [← List.foldl_append, List.take_append_drop]
      rw [← hfold, Nat.add_comm]
      exact hstep.trans htail
  · have hnil : fs = [] := by
      have hk0 : k - 1 = 0 := by omega
      rw [hk0, Nat.mul_zero] at hb
      exact List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hb)
    subst hnil
    exact (of_mem hinit).mono Set.Subset.rfl Set.Subset.rfl (Nat.zero_le b)

/-- Synthesize a pointwise left fold of `fs` into `init` using at most `fs.length ⌈/⌉ (k - 1)`
gates of arity `k > 1`. Each gate absorbs up to `k - 1` functions from `fs` into the running
accumulator. No algebraic laws are required of `op`. -/
theorem full_foldl (hk : 1 < k) (op : U → U → U)
    (fs : List ((Fin n → U) → U)) (init : (Fin n → U) → U)
    (hinit : init ∈ s) (hfs : ∀ f ∈ fs, f ∈ s) :
    Synthesis (fullInterpretation (k := k)) s
      {fun x => fs.foldl (fun acc f => op acc (f x)) (init x)} (fs.length ⌈/⌉ (k - 1)) := by
  apply full_foldl_of_length_le op fs init hinit hfs
  have hle := le_smul_ceilDiv (a := k - 1) (b := fs.length) (by omega)
  rw [smul_eq_mul, Nat.mul_comm] at hle
  exact hle

/-- Synthesize the pointwise product of a nonempty list `fs = [f_0, f_1, ..., f_{z-1}]` of
functions in `s` using at most `(fs.length - 1) ⌈/⌉ (k - 1)` gates of arity `k > 1`.

The head `f_0` serves as the initial accumulator, leaving `z - 1` functions to fold into it
(`k - 1` per gate). In particular, a singleton list requires zero gates:

```text
             f_1 ... f_{k-1}                ... f_{z-1}
                |   |   |                      |   |
                v   v   v                      v   v
              +-----------+                +-----------+
 f_0 -------->|  foldl *  |----> ... ----->|  foldl *  |--> f_0 * f_1 * ... * f_{z-1}
              +-----------+                +-----------+
```
-/
@[to_additive
  /-- Synthesize the pointwise sum of a nonempty list `fs = [f_0, f_1, ..., f_{z-1}]` of
  functions in `s` using at most `(fs.length - 1) ⌈/⌉ (k - 1)` gates of arity `k > 1`.

  The head `f_0` serves as the initial accumulator, leaving `z - 1` functions to fold into it
  (`k - 1` per gate). In particular, a singleton list requires zero gates:

  ```text
               f_1 ... f_{k-1}                ... f_{z-1}
                  |   |   |                      |   |
                  v   v   v                      v   v
                +-----------+                +-----------+
   f_0 -------->|  foldl +  |----> ... ----->|  foldl +  |--> f_0 + f_1 + ... + f_{z-1}
                +-----------+                +-----------+
  ```
  -/]
theorem full_prod [Monoid U] (hk : 1 < k) (fs : List ((Fin n → U) → U))
    (hne : fs ≠ []) (hfs : ∀ f ∈ fs, f ∈ s) :
    Synthesis (fullInterpretation (k := k)) s
      {fun x => (fs.map (fun f => f x)).prod} ((fs.length - 1) ⌈/⌉ (k - 1)) := by
  cases fs with
  | nil => exact absurd rfl hne
  | cons init fs =>
    have hprod :
        (fun x => ((init :: fs).map (fun f => f x)).prod) =
          fun x => fs.foldl (fun acc f => acc * f x) (init x) := by
      funext x
      rw [List.prod_eq_foldl, List.map_cons, List.foldl_cons, one_mul, List.foldl_map]
    rw [hprod, List.length_cons, Nat.add_sub_cancel]
    exact full_foldl hk (· * ·) fs init (hfs init List.mem_cons_self)
      (fun f hf => hfs f (List.mem_cons_of_mem init hf))

private theorem foldl_select_eq [Zero U] [DecidableEq U] (values : List U) (seed value : U)
    (hall : ∀ u ∈ seed :: values, u = 0 ∨ u = value)
    (hmem : value ∈ seed :: values) :
    values.foldl (fun a b => if a = 0 then b else a) seed = value := by
  induction values generalizing seed with
  | nil => simpa [eq_comm] using hmem
  | cons head tail ih =>
    simp only [List.foldl_cons]
    apply ih <;> simp only [List.mem_cons, forall_eq_or_imp] at * <;> grind

/-- Select a target from available values that, at each input, are either zero or the target,
with at least one equal to the target. Use the first value as the accumulator, then keep
the first nonzero value while incorporating up to `k - 1` further values per gate. -/
theorem full_select [Zero U] (hk : 1 < k)
    (fs : List ((Fin n → U) → U)) (target : (Fin n → U) → U)
    (hfs : ∀ f ∈ fs, f ∈ s) (hvalues : ∀ x, ∀ f ∈ fs, f x = 0 ∨ f x = target x)
    (hselect : ∀ x, ∃ f ∈ fs, f x = target x) :
    Synthesis (fullInterpretation (k := k)) s {target}
      ((fs.length - 1) ⌈/⌉ (k - 1)) := by
  classical
  cases fs with
  | nil => have := hselect 0; simp at this
  | cons seed fs =>
    have hfold (x : Fin n → U) :
        fs.foldl (fun a f => if a = 0 then f x else a) (seed x) = target x := by
      simpa [List.foldl_map] using
        foldl_select_eq (fs.map (fun f => f x)) (seed x) (target x)
          (by simpa using hvalues x) (by simpa [eq_comm] using hselect x)
    simpa [hfold] using full_foldl hk (fun a b => if a = 0 then b else a) fs seed
      (hfs seed (by simp)) (fun f hf => hfs f (by simp [hf]))

end Cslib.Circuits.Synthesis
