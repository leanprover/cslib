/-
Copyright (c) 2026 Patrick Scruggs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Patrick Scruggs
-/
module

public import Cslib.Computability.Circuit.Boolean.Complexity
public import Cslib.Foundations.Data.BitString

import Cslib.Computability.Circuit.Boolean.Counting
import Cslib.Computability.Circuit.Boolean.Synthesis

/-!
# Exact minimum sizes of De Morgan circuits

For `5 ≤ p` and `3 * p + 1 ≤ n`, every integer from zero through `2 ^ p / (4 * p)` is the
minimum gate count of some Boolean function on `n` inputs (`interval`). The basis counts AND,
OR, NOT and constants as gates. Selecting a wire as output is free, so projections cost zero.
The proof gives no efficient procedure for choosing the function.

Disjunctions realize all minima below `n`. For a larger target, counting circuits gives a
function `g` on `p` inputs whose minimum exceeds the target. Starting from the constant false
function, we add the minterms of `g` one at a time. Each step increases the minimum by at
most `2 * p + 2` gates, so we can stop at most `2 * p + 1` gates below the target. Disjoining
each fresh input with the resulting nonconstant function increases its minimum by exactly
one (`complexity_pad`). Extra inputs may be ignored (`complexity_rewire_eq`).

The lower bound for padding uses `complexity_restrict_lt`. If fixing inputs leaves a
nonconstant function and changing the fixed values can affect the output, at least one gate
can be removed. A single synthesis for the whole program preserves sharing across wires.
-/

public section

namespace Cslib.Circuits.Boolean.ExactSize

/-! ### Eliminating gates by restriction -/

section Restriction

variable {m n g : ℕ}

/- We track two valuations at once. On the first, a wire is constant or is carried
by the new program. In the latter case, if the gate count has not yet decreased,
the second valuation must give exactly the same function on that wire. -/
private def Kept (S : Set (BooleanFunction n)) (sameCost : Prop)
    (a b : BooleanFunction n) : Prop :=
  (∃ c, a = fun _ => c) ∨ a ∈ S ∧ (sameCost → a = b)

private theorem Kept.mono {S T : Set (BooleanFunction n)} {P Q : Prop}
    {a b : BooleanFunction n} (h : Kept S P a b) (hST : S ⊆ T) (hPQ : Q → P) :
    Kept T Q a b :=
  h.imp id fun ⟨ha, he⟩ => ⟨hST ha, he ∘ hPQ⟩

/- A gate with a constant argument collapses to a constant or an old wire.
Even NOT costs nothing here, since its only input must be constant. -/
private theorem collapse {S : Set (BooleanFunction n)} (op : Op)
    (a : Fin (signature.Arity op) → BooleanFunction n)
    (ha : ∀ i, (∃ c, a i = fun _ => c) ∨ a i ∈ S)
    (i : Fin (signature.Arity op)) (c : Bool) (hi : a i = fun _ => c) :
    (∃ d, (fun x => interpretation op (fun j => a j x)) = fun _ => d) ∨
      (fun x => interpretation op (fun j => a j x)) ∈ S := by
  cases op with
  | const _ => exact Fin.elim0 i
  | not =>
    have : i = 0 := Subsingleton.elim _ _
    subst i
    exact .inl ⟨!c, by simp [interpretation, hi]⟩
  | and =>
    have e : i = 0 ∨ i = 1 := (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) i
    rcases e with rfl | rfl
    · cases c
      · exact .inl ⟨false, by simp [interpretation, hi]⟩
      · simpa [interpretation, hi] using ha 1
    · cases c
      · exact .inl ⟨false, by simp [interpretation, hi]⟩
      · simpa [interpretation, hi] using ha 0
  | or =>
    have e : i = 0 ∨ i = 1 := (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) i
    rcases e with rfl | rfl
    · cases c
      · simpa [interpretation, hi] using ha 1
      · exact .inl ⟨true, by simp [interpretation, hi]⟩
    · cases c
      · simpa [interpretation, hi] using ha 0
      · exact .inl ⟨true, by simp [interpretation, hi]⟩

private theorem step {S : Set (BooleanFunction n)} {k : ℕ} (hk : k ≤ g) (op : Op)
    (a b : Fin (signature.Arity op) → BooleanFunction n)
    (h : ∀ i, Kept S (k = g) (a i) (b i)) :
    ∃ (t : ℕ) (T : Set (BooleanFunction n)), t ≤ 1 ∧ Synthesis interpretation S T t ∧
      Kept (S ∪ T) (k + t = g + 1) (fun x => interpretation op (fun i => a i x))
        (fun x => interpretation op (fun i => b i x)) := by
  by_cases hall : ∀ i, a i ∈ S ∧ (k = g → a i = b i)
  · refine ⟨1, _, le_rfl, Synthesis.gate (I := interpretation) op a (fun i => (hall i).1),
      .inr ⟨Set.mem_union_right _ (Set.mem_singleton_self _), ?_⟩⟩
    intro he
    have : a = b := funext fun i => (hall i).2 (by omega)
    rw [this]
  obtain ⟨i, hi⟩ := not_forall.mp hall
  obtain ⟨c, hc⟩ := (h i).resolve_right hi
  have hfree := collapse op a (fun j => (h j).imp id And.left) i c hc
  refine ⟨0, S, by omega, Synthesis.of_subset Set.Subset.rfl, ?_⟩
  exact hfree.imp id fun ha => ⟨Set.mem_union_left _ ha, fun hkg => by omega⟩

private theorem simulate (p : Program signature m g) (u v : BitString n → BitString m)
    (h : ∀ i, Kept (inputs n) True (fun x => u x i) (fun x => v x i)) :
    ∃ (k : ℕ) (S : Set (BooleanFunction n)), k ≤ g ∧
      Synthesis interpretation (inputs n) S k ∧
      ∀ w, Kept S (k = g) (fun x => p.trace interpretation (u x) w)
        (fun x => p.trace interpretation (v x) w) := by
  induction p with
  | empty =>
    refine ⟨0, inputs n, le_rfl, Synthesis.of_subset Set.Subset.rfl, ?_⟩
    rintro (i | w)
    · exact (h i).mono Set.Subset.rfl (fun _ => trivial)
    · exact Fin.elim0 w
  | @gate g p line ih =>
    obtain ⟨k, S, hk, hs, hw⟩ := ih
    obtain ⟨t, T, ht, hT, hlast⟩ := step hk line.op
      (fun i x => p.trace interpretation (u x) (line.wires i))
      (fun i x => p.trace interpretation (v x) (line.wires i))
      (fun i => hw (line.wires i))
    refine ⟨k + t, S ∪ T, by omega, hs.comp
      (hT.mono Set.subset_union_right Set.Subset.rfl le_rfl), ?_⟩
    intro w
    induction w using Wire.lastCases with
    | castSucc w =>
      simp only [Program.trace_gate_castSucc]
      exact (hw w).mono Set.subset_union_left (by omega)
    | last =>
      simp only [Program.trace, Wire.elim_gate, Program.eval_gate_last]
      exact hlast

/-- Fix or identify any inputs. If the resulting function is nonconstant and changing
the fixed inputs can change its value, the restriction saves at least one gate.
The alternative values of the fixed inputs may depend on the remaining inputs. -/
theorem complexity_restrict_lt (f : BooleanFunction m) (u v : BitString n → BitString m)
    (hw : ∀ i, (∃ b, ∀ x, u x i = b) ∨ (∃ j, ∀ x, u x i = x j ∧ v x i = x j))
    (hn : ∃ x y, f (u x) ≠ f (u y)) (hd : ∃ x, f (u x) ≠ f (v x)) :
    complexity interpretation (single (f ∘ u)) < complexity interpretation (single f) := by
  obtain ⟨c, hc, hsize⟩ := exists_computes_size_eq_complexity
    (I := interpretation) (f := single f)
  have h (i) : Kept (inputs n) True (fun x => u x i) (fun x => v x i) := by
    rcases hw i with ⟨b, h⟩ | ⟨j, h⟩
    · exact .inl ⟨b, funext h⟩
    · exact .inr ⟨⟨j, funext fun x => (h x).1.symm⟩,
        fun _ => funext fun x => (h x).1.trans (h x).2.symm⟩
  obtain ⟨k, S, hk, hs, hkeep⟩ := simulate c.program u v h
  have he (x) : c.program.trace interpretation x (c.outputs 0) = f x := congrFun (hc x) 0
  have h' := hkeep (c.outputs 0)
  simp only [he] at h'
  rcases h' with ⟨b, hb⟩ | ⟨hm, heq⟩
  · obtain ⟨x, y, hxy⟩ := hn
    exact (hxy ((congrFun hb x).trans (congrFun hb y).symm)).elim
  · have hle : complexity interpretation (single (f ∘ u)) ≤ k :=
      (hs.mono Set.Subset.rfl (Set.singleton_subset_iff.mpr hm) le_rfl).complexity_le
    rw [← hsize]
    refine hle.trans_lt (lt_of_le_of_ne hk ?_)
    obtain ⟨x, hx⟩ := hd
    exact fun hkg => hx (congrFun (heq hkg) x)

end Restriction

/-! ### Rewiring and padding -/

variable {p n s : ℕ}

/-- Replacing each input by a projection costs no gates. -/
theorem complexity_rewire_le (i : Fin p → Fin n) (f : BooleanFunction p) :
    complexity interpretation (single (fun x => f (x ∘ i))) ≤
      complexity interpretation (single f) := by
  have h := complexity_comp_le (I := interpretation) (fun x => x ∘ i) (single f)
  rw [complexity_wiring, zero_add] at h
  exact h

/-- For functions of positive arity, injective rewiring preserves the minimum gate count.
In particular, adding unused input wires does not reduce that count. -/
theorem complexity_rewire_eq (i : Fin p → Fin n) (hi : Function.Injective i)
    (hp : 0 < p) (f : BooleanFunction p) :
    complexity interpretation (single (fun x => f (x ∘ i))) =
      complexity interpretation (single f) := by
  let : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  obtain ⟨j, hj⟩ := Function.Injective.hasLeftInverse hi
  refine le_antisymm (complexity_rewire_le i f) ?_
  have h := complexity_rewire_le j (fun x => f (x ∘ i))
  have e (x : BitString p) : (x ∘ j) ∘ i = x := funext fun a => congrArg x (hj a)
  simpa only [e] using h

/-- Computing a disjunction costs at most the two individual complexities and one gate. -/
private theorem complexity_or_le (f g : BooleanFunction n) :
    complexity interpretation (single (fun x => f x || g x)) ≤
      complexity interpretation (single f) + complexity interpretation (single g) + 1 := by
  let l := Fin.castAdd 1 (0 : Fin 1)
  let r := Fin.natAdd 1 (0 : Fin 1)
  let join : BooleanFunction (1 + 1) := fun x => x l || x r
  have proj (i : Fin (1 + 1)) :
      Synthesis interpretation (inputs (1 + 1)) {fun x => x i} 0 :=
    Synthesis.of_mem ⟨i, rfl⟩
  have hj : complexity interpretation (single join) ≤ 1 := ((proj l).or (proj r)).complexity_le
  have h := complexity_comp_le (I := interpretation)
    (fun x => Fin.append (single f x) (single g x)) (single join)
  have h' := h.trans (Nat.add_le_add (complexity_append_le (single f) (single g)) hj)
  have e : single join ∘ (fun x => Fin.append (single f x) (single g x)) =
      single (fun x => f x || g x) := by
    funext x i
    simp only [Function.comp_apply, single_apply, join, l, r, Fin.append_left, Fin.append_right]
  rwa [e] at h'

/-- Adjoin a fresh input by disjunction. -/
@[expose] def pad (f : BooleanFunction n) : BooleanFunction (n + 1) :=
  fun x => f (x ∘ Fin.succ) || x 0

/-- Evaluating the padded function with the first input fixed. -/
@[simp] theorem pad_cons (f : BooleanFunction n) (b : Bool) (x : BitString n) :
    pad f (Fin.cons b x) = (f x || b) := by
  have e : (Fin.cons b x : BitString (n + 1)) ∘ Fin.succ = x := by
    funext i
    simp
  simp [pad, e]

/-- Disjoining a fresh variable increases the exact minimum by one for every
nonconstant function. This also covers projections, whose complexity is zero. -/
theorem complexity_pad (f : BooleanFunction n) (hf : ∃ x y, f x ≠ f y) :
    complexity interpretation (single (pad f)) = complexity interpretation (single f) + 1 := by
  apply le_antisymm
  · have h := complexity_or_le (fun x => f (x ∘ Fin.succ)) (fun x => x 0)
    have hz : complexity interpretation (single (fun x : BitString (n + 1) => x 0)) = 0 :=
      complexity_wiring (fun _ => 0)
    rw [hz] at h
    exact h.trans (Nat.add_le_add_right (complexity_rewire_le Fin.succ f) _)
  · have hw (i : Fin (n + 1)) :
        (∃ b, ∀ x : BitString n, (Fin.cons false x : BitString (n + 1)) i = b) ∨
        (∃ j, ∀ x : BitString n, (Fin.cons false x : BitString (n + 1)) i = x j ∧
          (Fin.cons true x : BitString (n + 1)) i = x j) := by
      induction i using Fin.cases with
      | zero => exact .inl ⟨false, by simp⟩
      | succ i => exact .inr ⟨i, by simp⟩
    have hn : ∃ x y, pad f (Fin.cons false x) ≠ pad f (Fin.cons false y) := by
      simpa using hf
    have hd : ∃ x, pad f (Fin.cons false x) ≠ pad f (Fin.cons true x) := by
      obtain ⟨x, y, hxy⟩ := hf
      by_cases hx : f x = true
      · exact ⟨y, by simpa [hx] using hxy.symm⟩
      · exact ⟨x, by simpa using hx⟩
    have h := complexity_restrict_lt (pad f)
      (fun x : BitString n => Fin.cons false x) (fun x => Fin.cons true x) hw hn hd
    simpa [Function.comp_def] using h

private theorem iterated_pad (f : BooleanFunction n) (hf : ∃ x y, f x ≠ f y) (k : ℕ) :
    ∃ g : BooleanFunction (n + k), (∃ x y, g x ≠ g y) ∧
      complexity interpretation (single g) = complexity interpretation (single f) + k := by
  induction k with
  | zero => exact ⟨f, hf, rfl⟩
  | succ k ih =>
    obtain ⟨g, hg, he⟩ := ih
    refine ⟨pad g, ?_, by rw [complexity_pad g hg, he, Nat.add_assoc]⟩
    obtain ⟨x, y, hxy⟩ := hg
    exact ⟨Fin.cons false x, Fin.cons false y, by simpa using hxy⟩

private theorem extend (hp : 0 < p) (hn : p ≤ n) (f : BooleanFunction p)
    (h : complexity interpretation (single f) = s) :
    ∃ g : BooleanFunction n, complexity interpretation (single g) = s := by
  have hi : Function.Injective (Fin.castLE hn) :=
    fun _ _ he => Fin.ext (congrArg (@Fin.val n) he)
  exact ⟨_, (complexity_rewire_eq (Fin.castLE hn) hi hp f).trans h⟩

/-- Every minimum strictly below the number of inputs is realized by a disjunction. -/
theorem exists_of_lt_arity (h : s < n) :
    ∃ f : BooleanFunction n, complexity interpretation (single f) = s := by
  let f : BooleanFunction 1 := fun x => x 0
  have hf : ∃ x y, f x ≠ f y := ⟨fun _ => false, fun _ => true, by decide⟩
  have hz : complexity interpretation (single f) = 0 := complexity_wiring (fun _ => 0)
  obtain ⟨g, _, hg⟩ := iterated_pad f hf s
  exact extend (by omega) (by omega) g (by simpa [hz] using hg)

/-! ### Counting and exact attainment -/

/- At this budget each gate has at most 2^(2p) descriptions and the two outer
factors in the counting bound are at most 2^p. -/
private theorem count_lt (hp : 5 ≤ p) (hs : s ≤ 2 ^ p / (4 * p)) :
    (computableFunctions p s).ncard < 2 ^ 2 ^ p := by
  have hpow : 5 * (p + 1) ≤ 2 ^ p := by
    clear hs
    induction p, hp using Nat.le_induction with
    | base => decide
    | succ p hp ih => rw [pow_succ]; omega
  have hmul := (Nat.le_div_iff_mul_le (by omega : 0 < 4 * p)).mp hs
  rw [Nat.mul_comm s] at hmul
  have h20 : 20 * s ≤ 2 ^ p := (Nat.mul_le_mul_right s (by omega : 20 ≤ 4 * p)).trans hmul
  have hw : 3 * (p + s + 1) ≤ 2 ^ p := by omega
  have hgate : 5 * (p + s + 1) ^ 2 ≤ 2 ^ (2 * p) := calc
    _ ≤ 3 ^ 2 * (p + s + 1) ^ 2 := Nat.mul_le_mul_right _ (by decide)
    _ = (3 * (p + s + 1)) ^ 2 := (mul_pow _ _ _).symm
    _ ≤ (2 ^ p) ^ 2 := Nat.pow_le_pow_left hw _
    _ = _ := by rw [← pow_mul, Nat.mul_comm p]
  have hexp : p + 2 * p * s + p < 2 ^ p := by
    rw [Nat.mul_assoc] at hmul
    rw [Nat.mul_assoc]
    omega
  calc
    _ ≤ (computableFunctions p s).ncard * s.factorial :=
      Nat.le_mul_of_pos_right _ (Nat.factorial_pos s)
    _ ≤ (s + 1) * (5 * (p + s + 1) ^ 2) ^ s * (p + s) :=
      card_computableFunctions_mul_factorial_le p s
    _ ≤ 2 ^ p * (2 ^ (2 * p)) ^ s * 2 ^ p :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hgate _)) (by omega)
    _ = 2 ^ (p + 2 * p * s + p) := by rw [← pow_mul, ← pow_add, ← pow_add]
    _ < _ := Nat.pow_lt_pow_right (by decide) hexp

/-- For every arity `p ≥ 5`, some function needs more than `2 ^ p / (4 * p)` gates. -/
theorem exists_hard_function (hp : 5 ≤ p) :
    ∃ f : BooleanFunction p, 2 ^ p / (4 * p) < complexity interpretation (single f) := by
  have h := count_lt hp (s := 2 ^ p / (4 * p)) le_rfl
  obtain ⟨f, _, hf⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard
    (s := computableFunctions p (2 ^ p / (4 * p))) (t := Set.univ)
    (by simpa [BooleanFunction, BitString, Nat.card_fun] using h)
  exact ⟨f, lt_of_not_ge fun hle =>
    hf (mem_computableFunctions.mpr (complexity_le_iff.mp hle))⟩

/-- As soon as some function exceeds a positive budget, some function exceeds
it by at most `2 * p + 2` gates. Follow the construction by minterms up to the
first step outside the budget. -/
theorem exists_in_gap (hs : 1 ≤ s)
    (hard : ∃ g : BooleanFunction p, s < complexity interpretation (single g)) :
    ∃ f : BooleanFunction p, s < complexity interpretation (single f) ∧
      complexity interpretation (single f) ≤ s + 2 * p + 2 := by
  classical
  by_contra none
  have all (A : Finset (BitString p)) :
      complexity interpretation (single (fun x => decide (x ∈ A))) ≤ s := by
    induction A using Finset.induction_on with
    | empty =>
      have h := (Synthesis.const (s := inputs p) false).complexity_le
      simpa using h.trans hs
    | insert a A _ ih =>
      let f : BooleanFunction p := fun x => decide (x ∈ insert a A)
      have hmin : complexity interpretation (single (fun x => decide (x = a))) ≤
          2 * p + 1 := (synthesis_minterm id a).complexity_le
      have he : f = fun x => decide (x ∈ A) || decide (x = a) := by
        funext x
        simp [f, Bool.or_comm]
      have hcost : complexity interpretation (single f) ≤ s + 2 * p + 2 := by
        rw [he]
        refine (complexity_or_le _ _).trans ?_
        exact (Nat.add_le_add_right (Nat.add_le_add ih hmin) 1).trans (by omega)
      exact le_of_not_gt fun h => none ⟨f, h, hcost⟩
  obtain ⟨g, hg⟩ := hard
  have h := all (Finset.univ.filter (fun x => g x = true))
  exact hg.not_ge (by simpa using h)

/-- Every integer in the stated interval occurs as the minimum number of gates
of a single-output De Morgan circuit. Constants cost a gate. Inputs and the output
designation are free. The function may depend on the target size. -/
theorem interval (hp : 5 ≤ p) (room : 3 * p + 1 ≤ n) (bd : s ≤ 2 ^ p / (4 * p)) :
    ∃ f : BooleanFunction n, complexity interpretation (single f) = s := by
  by_cases hsmall : s < n
  · exact exists_of_lt_arity hsmall
  let j := s - (2 * p + 2)
  have hj : 1 ≤ j := by dsimp [j]; omega
  obtain ⟨g, hg⟩ := exists_hard_function hp
  obtain ⟨f, hlo, hhi⟩ := exists_in_gap hj
    ⟨g, ((Nat.sub_le _ _).trans bd).trans_lt hg⟩
  have hnc : ∃ x y, f x ≠ f y := by
    by_contra! hc
    let x : BitString p := fun _ => false
    have h := (Synthesis.const (s := inputs p) (f x)).complexity_le
    have he : (fun _ : BitString p => f x) = f := funext (hc x)
    rw [he] at h
    omega
  let k := s - complexity interpretation (single f)
  obtain ⟨f', _, h'⟩ := iterated_pad f hnc k
  dsimp [j] at hlo hhi
  dsimp [k] at h'
  apply extend (by omega) (by dsimp [k]; omega) f'
  omega

end Cslib.Circuits.Boolean.ExactSize
