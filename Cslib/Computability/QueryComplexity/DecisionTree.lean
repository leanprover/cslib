/-
Copyright (c) 2026 Coleman Maher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Coleman Maher
-/

module

public import Cslib.Computability.QueryComplexity.Measures
public import Mathlib.Algebra.Ring.Parity

import Mathlib.Data.Fintype.BigOperators

/-!
# Deterministic decision trees and query complexity

This file defines deterministic decision trees computing Boolean functions `BitString n → Bool`,
their depth and decision tree complexity `D(f)`, and proves:

- `certificateComplexity_le_decisionTreeComplexity`: `C(f) ≤ D(f)`, extending the chain in
  `Measures.lean` to `s(f) ≤ bs(f) ≤ C(f) ≤ D(f) ≤ n`.
- `two_pow_sub_depth_dvd_card_true`: for every decision tree `T`, `2 ^ (n - T.depth)` divides the
  number of inputs accepted by `T`, yielding `2 ^ (n - D(f)) ∣ |f⁻¹(true)|`.
- `isEvasive_of_odd_card_true` and `isEvasive_of_odd_card_false`: any Boolean function with an odd
  number of `true` (or `false`) inputs is evasive (`D(f) = n`).

## Main definitions

- `DecisionTree n`: binary decision trees over `n` Boolean input coordinates.
- `DecisionTree.eval`: evaluation of a decision tree on a bit string.
- `DecisionTree.depth`: worst-case query depth of a decision tree.
- `DecisionTree.queriedCoords`: set of coordinates queried on a given input.
- `DecisionTree.Computes`: a decision tree computes a Boolean function.
- `decisionTreeComplexity`: deterministic query complexity `D(f)`.
- `IsEvasive`: `D(f) = n`.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09], Chapter 12.
* [H. Buhrman, R. de Wolf, *Complexity measures and decision tree complexity:
  a survey*][BuhrmanDeWolf2002]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012], Chapter 14.
-/

@[expose] public section

namespace Cslib

namespace QueryComplexity

open BitString

variable {n : ℕ}

/-! ## Deterministic decision trees -/

/-- A deterministic decision tree over `n` Boolean coordinates. -/
inductive DecisionTree (n : ℕ) : Type
  /-- Terminal leaf returning a Boolean output. -/
  | leaf (val : Bool) : DecisionTree n
  /-- Internal node querying `coord` and branching on `false` (`ifFalse`) or `true` (`ifTrue`). -/
  | branch (coord : Fin n) (ifFalse ifTrue : DecisionTree n) : DecisionTree n
  deriving DecidableEq, Repr

namespace DecisionTree

/-- Evaluates a decision tree on an input bit string. -/
def eval : DecisionTree n → BitString n → Bool
  | .leaf b, _ => b
  | .branch i lo hi, x => if x i then hi.eval x else lo.eval x

@[simp]
theorem eval_leaf (b : Bool) (x : BitString n) : (leaf b).eval x = b := rfl

@[simp]
theorem eval_branch (i : Fin n) (lo hi : DecisionTree n) (x : BitString n) :
    (branch i lo hi).eval x = if x i then hi.eval x else lo.eval x := rfl

/-- Worst-case number of coordinate queries along any root-to-leaf path. -/
def depth : DecisionTree n → ℕ
  | .leaf _ => 0
  | .branch _ lo hi => max lo.depth hi.depth + 1

@[simp]
theorem depth_leaf (b : Bool) : (leaf (n := n) b).depth = 0 := rfl

@[simp]
theorem depth_branch (i : Fin n) (lo hi : DecisionTree n) :
    (branch i lo hi).depth = max lo.depth hi.depth + 1 := rfl

/-- Number of leaves in a decision tree. -/
def leaves : DecisionTree n → ℕ
  | .leaf _ => 1
  | .branch _ lo hi => lo.leaves + hi.leaves

@[simp]
theorem leaves_leaf (b : Bool) : (leaf (n := n) b).leaves = 1 := rfl

@[simp]
theorem leaves_branch (i : Fin n) (lo hi : DecisionTree n) :
    (branch i lo hi).leaves = lo.leaves + hi.leaves := rfl

/-- A decision tree of depth `d` has at most `2 ^ d` leaves. -/
theorem leaves_le_two_pow_depth (T : DecisionTree n) : T.leaves ≤ 2 ^ T.depth := by
  induction T with
  | leaf _ => simp
  | branch _ lo hi ihlo ihhi =>
    simp only [leaves_branch, depth_branch, pow_succ, mul_two]
    exact Nat.add_le_add
      (ihlo.trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
      (ihhi.trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))

/-- Negates the output at every leaf of a decision tree. -/
def neg : DecisionTree n → DecisionTree n
  | .leaf b => .leaf (!b)
  | .branch i lo hi => .branch i lo.neg hi.neg

@[simp]
theorem eval_neg (T : DecisionTree n) (x : BitString n) : T.neg.eval x = !(T.eval x) := by
  induction T with
  | leaf b => rfl
  | branch i lo hi ihlo ihhi =>
    simp only [neg, eval_branch]
    cases x i <;> simp [ihlo, ihhi]

@[simp]
theorem depth_neg (T : DecisionTree n) : T.neg.depth = T.depth := by
  induction T with
  | leaf _ => rfl
  | branch _ _ _ ihlo ihhi => simp [neg, ihlo, ihhi]

/-- The set of coordinates queried by `T` along the execution path for `x`. -/
def queriedCoords : DecisionTree n → BitString n → Finset (Fin n)
  | .leaf _, _ => ∅
  | .branch i lo hi, x => insert i (if x i then hi.queriedCoords x else lo.queriedCoords x)

/-- Along any input `x`, `T` queries at most `T.depth` coordinates. -/
theorem card_queriedCoords_le_depth (T : DecisionTree n) (x : BitString n) :
    (T.queriedCoords x).card ≤ T.depth := by
  induction T with
  | leaf _ => simp [queriedCoords]
  | branch i lo hi ihlo ihhi =>
    simp only [queriedCoords, depth_branch]
    refine (Finset.card_insert_le _ _).trans ?_
    cases hx : x i <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact Nat.add_le_add_right (ihlo.trans (le_max_left _ _)) 1
    · exact Nat.add_le_add_right (ihhi.trans (le_max_right _ _)) 1

/-- Two inputs that agree on every coordinate queried by `T` on `x` produce the same output. -/
theorem eval_eq_of_agree_queriedCoords (T : DecisionTree n) {x y : BitString n}
    (h : ∀ i ∈ T.queriedCoords x, y i = x i) : T.eval y = T.eval x := by
  induction T with
  | leaf _ => rfl
  | branch i lo hi ihlo ihhi =>
    have hi_eq : y i = x i := h i (by simp [queriedCoords])
    simp only [eval_branch, hi_eq]
    cases hx : x i <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact ihlo fun j hj => h j (by simp [queriedCoords, hx, hj])
    · exact ihhi fun j hj => h j (by simp [queriedCoords, hx, hj])

/-- The coordinates queried by `T` on `x` form a certificate for `T.eval` at `x`. -/
theorem isCertificate_queriedCoords (T : DecisionTree n) (x : BitString n) :
    IsCertificate T.eval x (T.queriedCoords x) :=
  fun _ hy => T.eval_eq_of_agree_queriedCoords hy

/-- `T` computes the Boolean function `f` if it agrees with `f` on every input. -/
def Computes (T : DecisionTree n) (f : BooleanFunction n) : Prop :=
  ∀ x, T.eval x = f x

theorem Computes.neg {T : DecisionTree n} {f : BooleanFunction n} (h : T.Computes f) :
    T.neg.Computes (fun x => !(f x)) :=
  fun x => by rw [eval_neg, h x]

/-! ## Querying a list of coordinates -/

/-- `ρ'` extends `ρ` if every coordinate fixed by `ρ` keeps the same value in `ρ'`. -/
def Extends (ρ ρ' : PartialAssignment n) : Prop :=
  ∀ i b, ρ i = some b → ρ' i = some b

theorem extends_refl (ρ : PartialAssignment n) : Extends ρ ρ :=
  fun _ _ h => h

theorem extends_trans {ρ₁ ρ₂ ρ₃ : PartialAssignment n}
    (h₁₂ : Extends ρ₁ ρ₂) (h₂₃ : Extends ρ₂ ρ₃) : Extends ρ₁ ρ₃ :=
  fun i b h => h₂₃ i b (h₁₂ i b h)

theorem agrees_of_extends {ρ ρ' : PartialAssignment n} {x : BitString n}
    (hext : Extends ρ ρ') (hag : Agrees ρ' x) : Agrees ρ x :=
  fun i b h => hag i b (hext i b h)

theorem support_subset_of_extends {ρ ρ' : PartialAssignment n} (hext : Extends ρ ρ') :
    support ρ ⊆ support ρ' := by
  intro i hi
  rw [mem_support] at hi ⊢
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hi
  rw [hext i b hb]
  rfl

/-- Extends `ρ` on every unfixed coordinate appearing in `l` using the corresponding bit of `x`. -/
def extendByList (ρ : PartialAssignment n) (l : List (Fin n)) (x : BitString n) :
    PartialAssignment n :=
  fun i => match ρ i with
    | some b => some b
    | none => if i ∈ l then some (x i) else none

theorem extends_extendByList (ρ : PartialAssignment n) (l : List (Fin n)) (x : BitString n) :
    Extends ρ (extendByList ρ l x) := by
  intro i b h
  simp [extendByList, h]

theorem agrees_extendByList {ρ : PartialAssignment n} {x : BitString n} (h : Agrees ρ x)
    (l : List (Fin n)) : Agrees (extendByList ρ l x) x := by
  intro i b hb
  dsimp only [extendByList] at hb
  cases hρ : ρ i with
  | some b' =>
    rw [hρ] at hb
    cases hb
    exact h i b hρ
  | none =>
    rw [hρ] at hb
    by_cases hi : i ∈ l
    · simp only [hi, ↓reduceIte, Option.some.injEq] at hb
      exact hb
    · simp [hi] at hb

theorem support_extendByList (ρ : PartialAssignment n) (l : List (Fin n)) (x : BitString n) :
    support (extendByList ρ l x) = support ρ ∪ l.toFinset := by
  ext i
  simp only [mem_support, Finset.mem_union, List.mem_toFinset, extendByList]
  cases hρ : ρ i with
  | some b => simp
  | none => by_cases hi : i ∈ l <;> simp [hi]

/-- Queries every coordinate of `l` not already fixed by `ρ` and passes the extended partial
assignment to `k`. -/
def queryList (ρ : PartialAssignment n) :
    List (Fin n) → (PartialAssignment n → DecisionTree n) → DecisionTree n
  | [], k => k ρ
  | i :: rest, k =>
    match ρ i with
    | some _ => queryList ρ rest k
    | none =>
      .branch i
        (queryList (Function.update ρ i (some false)) rest k)
        (queryList (Function.update ρ i (some true)) rest k)

/-- Evaluating `queryList ρ l k` on `x` evaluates `k (extendByList ρ l x)` on `x`. -/
theorem eval_queryList (ρ : PartialAssignment n) (l : List (Fin n))
    (k : PartialAssignment n → DecisionTree n) (x : BitString n) :
    (queryList ρ l k).eval x = (k (extendByList ρ l x)).eval x := by
  induction l generalizing ρ with
  | nil =>
    have hEq : extendByList ρ [] x = ρ := by
      funext i; cases hρ : ρ i <;> simp [extendByList, hρ]
    simp [queryList, hEq]
  | cons i rest ih =>
    simp only [queryList]
    cases hρ : ρ i with
    | some b =>
      rw [ih]
      have hEq : extendByList ρ rest x = extendByList ρ (i :: rest) x := by
        funext j
        by_cases hji : j = i
        · subst hji; simp [extendByList, hρ]
        · simp [extendByList, hji]
      rw [hEq]
    | none =>
      simp only [eval_branch]
      cases hx : x i with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ih]
        have hEq : extendByList (Function.update ρ i (some false)) rest x =
            extendByList ρ (i :: rest) x := by
          funext j
          by_cases hji : j = i
          · subst hji; simp [extendByList, hρ, hx]
          · simp [extendByList, hji]
        rw [hEq]
      | true =>
        simp only [↓reduceIte, ih]
        have hEq : extendByList (Function.update ρ i (some true)) rest x =
            extendByList ρ (i :: rest) x := by
          funext j
          by_cases hji : j = i
          · subst hji; simp [extendByList, hρ, hx]
          · simp [extendByList, hji]
        rw [hEq]

/-- Depth bound for `queryList`: querying `l` adds at most `l.length` to the continuation depth. -/
theorem depth_queryList_le {ρ : PartialAssignment n} {l : List (Fin n)}
    {k : PartialAssignment n → DecisionTree n} {d : ℕ}
    (hk : ∀ ρ', Extends ρ ρ' → support ρ' = support ρ ∪ l.toFinset → (k ρ').depth ≤ d) :
    (queryList ρ l k).depth ≤ l.length + d := by
  induction l generalizing ρ with
  | nil =>
    simpa [queryList] using hk ρ (extends_refl ρ) (by simp)
  | cons i rest ih =>
    simp only [queryList, List.length_cons]
    cases hρ : ρ i with
    | some b =>
      have hi_mem : i ∈ support ρ := mem_support.mpr (by simp [hρ])
      have hsup : support ρ ∪ (i :: rest).toFinset = support ρ ∪ rest.toFinset := by
        ext j; simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons]
        constructor
        · rintro (hj | rfl | hj)
          · exact Or.inl hj
          · exact Or.inl hi_mem
          · exact Or.inr hj
        · rintro (hj | hj)
          · exact Or.inl hj
          · exact Or.inr (Or.inr hj)
      exact (ih fun ρ' hext h' => hk ρ' hext (h'.trans hsup.symm)).trans (by omega)
    | none =>
      simp only [depth_branch]
      have hbranch (b : Bool) :
          (queryList (Function.update ρ i (some b)) rest k).depth ≤ rest.length + d := by
        refine ih fun ρ' hext hsup' => hk ρ' ?_ ?_
        · intro j b' hj
          have hji : j ≠ i := fun h => by subst h; simp [hρ] at hj
          exact hext j b' (by rw [Function.update_of_ne hji]; exact hj)
        · rw [hsup']
          ext j
          simp only [Finset.mem_union, mem_support, List.mem_toFinset, List.mem_cons]
          by_cases hji : j = i
          · subst hji; simp
          · simp [hji]
      have h0 := hbranch false
      have h1 := hbranch true
      omega

/-- The full decision tree of depth `n` computing any Boolean function `f`. -/
def full (f : BooleanFunction n) : DecisionTree n :=
  queryList (fun _ => none) (List.finRange n)
    (fun ρ => .leaf (f fun i => (ρ i).getD false))

/-- `full f` computes `f`. -/
theorem full_computes (f : BooleanFunction n) : (full f).Computes f := by
  intro x
  rw [full, eval_queryList, eval_leaf]
  congr 1
  funext i
  simp [extendByList]

/-- `full f` has depth at most `n`. -/
theorem depth_full_le (f : BooleanFunction n) : (full f).depth ≤ n := by
  have h := depth_queryList_le (ρ := fun _ : Fin n => (none : Option Bool))
    (l := List.finRange n) (k := fun ρ => .leaf (f fun i => (ρ i).getD false)) (d := 0)
    (fun _ _ _ => le_rfl)
  simpa [full] using h

end DecisionTree

/-! ## Decision tree complexity `D(f)` -/

/-- Every Boolean function on `n` bits is computed by some decision tree of depth at most `n`. -/
theorem exists_decisionTree_computes (f : BooleanFunction n) :
    ∃ d, ∃ T : DecisionTree n, T.Computes f ∧ T.depth ≤ d :=
  ⟨n, DecisionTree.full f, DecisionTree.full_computes f, DecisionTree.depth_full_le f⟩

/-- The deterministic decision tree complexity `D(f)`: the minimum depth of a decision tree
computing `f`. -/
noncomputable def decisionTreeComplexity (f : BooleanFunction n) : ℕ :=
  letI := Classical.decPred fun d => ∃ T : DecisionTree n, T.Computes f ∧ T.depth ≤ d
  Nat.find (exists_decisionTree_computes f)

/-- `D(f) ≤ d` if and only if some decision tree of depth at most `d` computes `f`. -/
theorem decisionTreeComplexity_le_iff {f : BooleanFunction n} {d : ℕ} :
    decisionTreeComplexity f ≤ d ↔ ∃ T : DecisionTree n, T.Computes f ∧ T.depth ≤ d := by
  classical
  unfold decisionTreeComplexity
  constructor
  · intro h
    obtain ⟨T, hT, hd⟩ := Nat.find_spec (exists_decisionTree_computes f)
    exact ⟨T, hT, hd.trans h⟩
  · intro h
    exact Nat.find_min' (exists_decisionTree_computes f) h

/-- Upper-bound rule for `D(f)`: exhibit one decision tree computing `f`. -/
theorem decisionTreeComplexity_le_of_computes {f : BooleanFunction n} {T : DecisionTree n}
    (hT : T.Computes f) : decisionTreeComplexity f ≤ T.depth :=
  decisionTreeComplexity_le_iff.mpr ⟨T, hT, le_rfl⟩

/-- Lower-bound rule for `D(f)`: a bound that holds for every decision tree computing `f`. -/
theorem le_decisionTreeComplexity {f : BooleanFunction n} {k : ℕ}
    (h : ∀ T : DecisionTree n, T.Computes f → k ≤ T.depth) :
    k ≤ decisionTreeComplexity f := by
  obtain ⟨T, hT, hd⟩ := decisionTreeComplexity_le_iff.mp le_rfl
  exact (h T hT).trans hd

/-- Some decision tree computing `f` attains depth exactly `D(f)`. -/
theorem exists_decisionTree_depth_eq (f : BooleanFunction n) :
    ∃ T : DecisionTree n, T.Computes f ∧ T.depth = decisionTreeComplexity f := by
  obtain ⟨T, hT, hd⟩ := decisionTreeComplexity_le_iff.mp le_rfl
  exact ⟨T, hT, le_antisymm hd (decisionTreeComplexity_le_of_computes hT)⟩

/-- `D(f) ≤ n`: querying all `n` coordinates always suffices. -/
theorem decisionTreeComplexity_le_card (f : BooleanFunction n) :
    decisionTreeComplexity f ≤ n :=
  decisionTreeComplexity_le_iff.mpr
    ⟨DecisionTree.full f, DecisionTree.full_computes f, DecisionTree.depth_full_le f⟩

/-- Pointwise certificate lower bound: `C(f, x) ≤ D(f)`. -/
theorem certificateComplexityAt_le_decisionTreeComplexity (f : BooleanFunction n)
    (x : BitString n) : certificateComplexityAt f x ≤ decisionTreeComplexity f := by
  obtain ⟨T, hT, hd⟩ := exists_decisionTree_depth_eq f
  have hcert : IsCertificate f x (T.queriedCoords x) := by
    intro y hy
    rw [← hT y, ← hT x]
    exact T.eval_eq_of_agree_queriedCoords hy
  exact (certificateComplexityAt_le hcert).trans ((T.card_queriedCoords_le_depth x).trans hd.le)

/-- Certificate complexity lower-bounds decision tree complexity: `C(f) ≤ D(f)`. -/
theorem certificateComplexity_le_decisionTreeComplexity (f : BooleanFunction n) :
    certificateComplexity f ≤ decisionTreeComplexity f :=
  Finset.sup_le fun x _ => certificateComplexityAt_le_decisionTreeComplexity f x

/-- `D(f) = 0` if and only if `f` is constant. -/
theorem decisionTreeComplexity_eq_zero_iff (f : BooleanFunction n) :
    decisionTreeComplexity f = 0 ↔ ∃ b, ∀ x, f x = b := by
  constructor
  · intro h
    obtain ⟨T, hT, hd⟩ := exists_decisionTree_depth_eq f
    rw [h] at hd
    cases T with
    | leaf b => exact ⟨b, fun x => (hT x).symm⟩
    | branch _ _ _ => simp at hd
  · rintro ⟨b, hb⟩
    exact Nat.eq_zero_of_le_zero
      (decisionTreeComplexity_le_of_computes (T := .leaf b) fun x => (hb x).symm)

/-- Negating the output of `f` preserves decision tree complexity: `D(!f) = D(f)`. -/
@[simp]
theorem decisionTreeComplexity_not (f : BooleanFunction n) :
    decisionTreeComplexity (fun x => !(f x)) = decisionTreeComplexity f := by
  apply le_antisymm
  · obtain ⟨T, hT, hd⟩ := exists_decisionTree_depth_eq f
    exact (decisionTreeComplexity_le_of_computes hT.neg).trans (by simp [hd])
  · obtain ⟨T, hT, hd⟩ := exists_decisionTree_depth_eq (fun x => !(f x))
    have hT' : T.neg.Computes f := fun x => by simpa using hT.neg x
    exact (decisionTreeComplexity_le_of_computes hT').trans (by simp [hd])

/-! ## Divisibility and evasiveness

Every leaf at depth `d` of a decision tree accepts a subcube of size `2 ^ (n - d)`. Consequently,
`2 ^ (n - D(f))` divides the number of `true` inputs of `f`, and any Boolean function with an odd
number of `true` (or `false`) inputs is evasive (`D(f) = n`).
-/

/-- A Boolean function on `n` bits is evasive if every decision tree computing it has depth `n`. -/
def IsEvasive (f : BooleanFunction n) : Prop :=
  decisionTreeComplexity f = n

/-- Exactly `2 ^ (n - |support ρ|)` bit strings agree with a partial assignment `ρ`. -/
theorem card_filter_agrees (ρ : PartialAssignment n) :
    (Finset.univ.filter (Agrees ρ)).card = 2 ^ (n - (support ρ).card) := by
  have hbij : (Finset.univ.filter (Agrees ρ)).card =
      (Finset.univ : Finset ({i : Fin n // i ∉ support ρ} → Bool)).card := by
    refine Finset.card_bij
      (fun x _ => fun i : {i : Fin n // i ∉ support ρ} => x i.val)
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro x hx y hy hxy
      have hax : Agrees ρ x := (Finset.mem_filter.mp hx).2
      have hay : Agrees ρ y := (Finset.mem_filter.mp hy).2
      funext i
      cases hρ : ρ i with
      | some b => rw [hax i b hρ, hay i b hρ]
      | none =>
        have hi : i ∉ support ρ := by simp [mem_support, hρ]
        exact congrFun hxy ⟨i, hi⟩
    · intro g _
      let x : BitString n := fun i =>
        (ρ i).getD (if h : i ∉ support ρ then g ⟨i, h⟩ else false)
      refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i b hρ => ?_⟩, ?_⟩
      · simp [x, hρ]
      · funext ⟨i, hi⟩
        have hnone : ρ i = none :=
          Option.not_isSome_iff_eq_none.mp (by simpa [mem_support] using hi)
        simp [x, hnone]
  rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_bool]
  congr 1
  have hcompl : Fintype.card {i : Fin n // i ∉ support ρ} = (support ρ)ᶜ.card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun i => by simp)
  rw [hcompl, Finset.card_compl, Fintype.card_fin]

private theorem two_pow_dvd_card_agrees_and_eval_true (T : DecisionTree n)
    (ρ : PartialAssignment n) :
    2 ^ (n - (support ρ).card - T.depth) ∣
      (Finset.univ.filter fun x => Agrees ρ x ∧ T.eval x = true).card := by
  induction T generalizing ρ with
  | leaf b =>
    cases b with
    | false =>
      simp
    | true =>
      simp only [DecisionTree.eval_leaf, and_true, DecisionTree.depth_leaf, Nat.sub_zero]
      rw [card_filter_agrees]
  | branch i lo hi ihlo ihhi =>
    cases hρ : ρ i with
    | some b =>
      cases b with
      | false =>
        have heq : (Finset.univ.filter fun x =>
            Agrees ρ x ∧ (DecisionTree.branch i lo hi).eval x = true) =
            (Finset.univ.filter fun x => Agrees ρ x ∧ lo.eval x = true) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          simp only [DecisionTree.eval_branch]
          constructor
          · rintro ⟨hag, hval⟩
            rw [hag i false hρ] at hval
            exact ⟨hag, hval⟩
          · rintro ⟨hag, hval⟩
            rw [hag i false hρ]
            exact ⟨hag, hval⟩
        rw [heq]
        refine dvd_trans (Nat.pow_dvd_pow 2 ?_) (ihlo ρ)
        simp only [DecisionTree.depth_branch]
        omega
      | true =>
        have heq : (Finset.univ.filter fun x =>
            Agrees ρ x ∧ (DecisionTree.branch i lo hi).eval x = true) =
            (Finset.univ.filter fun x => Agrees ρ x ∧ hi.eval x = true) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          simp only [DecisionTree.eval_branch]
          constructor
          · rintro ⟨hag, hval⟩
            rw [hag i true hρ] at hval
            exact ⟨hag, hval⟩
          · rintro ⟨hag, hval⟩
            rw [hag i true hρ]
            exact ⟨hag, hval⟩
        rw [heq]
        refine dvd_trans (Nat.pow_dvd_pow 2 ?_) (ihhi ρ)
        simp only [DecisionTree.depth_branch]
        omega
    | none =>
      let ρ₀ := Function.update ρ i (some false)
      let ρ₁ := Function.update ρ i (some true)
      have hcard_upd (b : Bool) :
          (support (Function.update ρ i (some b))).card = (support ρ).card + 1 := by
        have hsup : support (Function.update ρ i (some b)) = insert i (support ρ) := by
          ext j
          by_cases hji : j = i
          · subst hji; simp
          · simp [hji]
        have hi_not : i ∉ support ρ := by simp [mem_support, hρ]
        rw [hsup, Finset.card_insert_of_notMem hi_not]
      have hsplit : (Finset.univ.filter fun x =>
          Agrees ρ x ∧ (DecisionTree.branch i lo hi).eval x = true) =
          (Finset.univ.filter fun x => Agrees ρ₀ x ∧ lo.eval x = true) ∪
          (Finset.univ.filter fun x => Agrees ρ₁ x ∧ hi.eval x = true) := by
        ext x
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        simp only [DecisionTree.eval_branch]
        constructor
        · rintro ⟨hag, hval⟩
          cases hxi : x i with
          | false =>
            left
            refine ⟨fun j b hj => ?_, by simpa [hxi] using hval⟩
            by_cases hji : j = i
            · subst hji; simp only [ρ₀, Function.update_self, Option.some.injEq] at hj
              rw [hxi, hj]
            · simp only [ρ₀, Function.update_of_ne hji] at hj
              exact hag j b hj
          | true =>
            right
            refine ⟨fun j b hj => ?_, by simpa [hxi] using hval⟩
            by_cases hji : j = i
            · subst hji; simp only [ρ₁, Function.update_self, Option.some.injEq] at hj
              rw [hxi, hj]
            · simp only [ρ₁, Function.update_of_ne hji] at hj
              exact hag j b hj
        · rintro (⟨hag, hval⟩ | ⟨hag, hval⟩)
          · have hxi : x i = false := hag i false (by simp [ρ₀])
            refine ⟨fun j b hj => ?_, by simp [hxi, hval]⟩
            have hji : j ≠ i := fun h => by subst h; simp [hρ] at hj
            exact hag j b (by simp [ρ₀, Function.update_of_ne hji, hj])
          · have hxi : x i = true := hag i true (by simp [ρ₁])
            refine ⟨fun j b hj => ?_, by simp [hxi, hval]⟩
            have hji : j ≠ i := fun h => by subst h; simp [hρ] at hj
            exact hag j b (by simp [ρ₁, Function.update_of_ne hji, hj])
      have hdisj : Disjoint
          (Finset.univ.filter fun x => Agrees ρ₀ x ∧ lo.eval x = true)
          (Finset.univ.filter fun x => Agrees ρ₁ x ∧ hi.eval x = true) := by
        rw [Finset.disjoint_left]
        intro x hx0 hx1
        have h0 : x i = false := (Finset.mem_filter.mp hx0).2.1 i false (by simp [ρ₀])
        have h1 : x i = true := (Finset.mem_filter.mp hx1).2.1 i true (by simp [ρ₁])
        rw [h0] at h1
        exact Bool.false_ne_true h1
      rw [hsplit, Finset.card_union_of_disjoint hdisj]
      refine Nat.dvd_add ?_ ?_
      · refine dvd_trans (Nat.pow_dvd_pow 2 ?_) (ihlo ρ₀)
        rw [hcard_upd false, DecisionTree.depth_branch]
        omega
      · refine dvd_trans (Nat.pow_dvd_pow 2 ?_) (ihhi ρ₁)
        rw [hcard_upd true, DecisionTree.depth_branch]
        omega

/-- For any decision tree `T`, `2 ^ (n - T.depth)` divides the number of inputs accepted by `T`. -/
theorem DecisionTree.two_pow_sub_depth_dvd_card_true (T : DecisionTree n) :
    2 ^ (n - T.depth) ∣ (Finset.univ.filter fun x => T.eval x = true).card := by
  have h := two_pow_dvd_card_agrees_and_eval_true T (fun _ => none)
  have hsup : (support (fun _ : Fin n => (none : Option Bool))).card = 0 := by
    simp [support]
  have hag : ∀ x : BitString n, Agrees (fun _ => none) x := fun _ _ _ hb => by simp at hb
  simpa [hsup, hag] using h

/-- `2 ^ (n - D(f))` divides the number of `true` inputs of `f`. -/
theorem two_pow_sub_decisionTreeComplexity_dvd_card_true (f : BooleanFunction n) :
    2 ^ (n - decisionTreeComplexity f) ∣ (Finset.univ.filter fun x => f x = true).card := by
  obtain ⟨T, hT, hd⟩ := exists_decisionTree_depth_eq f
  have hfilt : (Finset.univ.filter fun x => T.eval x = true) =
      (Finset.univ.filter fun x => f x = true) := by
    ext x; simp [hT x]
  rw [← hd, ← hfilt]
  exact T.two_pow_sub_depth_dvd_card_true

/-- Any Boolean function with an odd number of `true` inputs is evasive (`D(f) = n`). -/
theorem isEvasive_of_odd_card_true {f : BooleanFunction n}
    (hodd : Odd (Finset.univ.filter fun x => f x = true).card) : IsEvasive f := by
  apply le_antisymm (decisionTreeComplexity_le_card f)
  by_contra hlt
  have hpos : 1 ≤ n - decisionTreeComplexity f := by omega
  have hdvd2 : 2 ∣ (Finset.univ.filter fun x => f x = true).card :=
    dvd_trans (by simpa using Nat.pow_dvd_pow 2 hpos)
      (two_pow_sub_decisionTreeComplexity_dvd_card_true f)
  exact Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr hdvd2)

/-- Any Boolean function with an odd number of `false` inputs is evasive (`D(f) = n`). -/
theorem isEvasive_of_odd_card_false {f : BooleanFunction n}
    (hodd : Odd (Finset.univ.filter fun x => f x = false).card) : IsEvasive f := by
  have hnot : (Finset.univ.filter fun x => (!(f x)) = true) =
      (Finset.univ.filter fun x => f x = false) := by
    ext x; simp
  rw [IsEvasive, ← decisionTreeComplexity_not]
  exact isEvasive_of_odd_card_true (hnot ▸ hodd)

end QueryComplexity

end Cslib
