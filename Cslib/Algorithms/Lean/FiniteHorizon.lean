/-
Copyright (c) 2027 Patrick Scruggs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Patrick Scruggs
-/

module

public import Cslib.Init
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.List.MinMax

/-!
# Finite-horizon planning with observed actions

Each round has a move, a reply that sees the realized move, and a public
chance outcome. States can include time, remaining resources and observations.
Only the local menus and chance trees need to be finite. Use a forced move
and an absorbing state for early termination.

The two policies may randomize and inspect the full public history.
The payoff is the expected terminal reward to the first player. The algorithm
computes a value by backward induction. `Game.guarantee` and `Game.ceiling`
show that deterministic choices using the state and clock suffice against
every such opponent. `Game.can_force_iff` turns a strategy question into a
comparison of rational numbers.

The finite tree representation keeps evaluation executable without requiring a
finite state type or a global enumeration of actions. The recursion expands
successors on demand and does not memoize repeated states.

For the dynamic programming principle see D. P. Bertsekas, *Dynamic Programming:
Deterministic and Stochastic Models*, Chapter 1. Here the minimizing reply is
chosen after observing the realized move.
-/

@[expose] public section

namespace Cslib.Planning

/-- A finite tree of rational choices. The first subtree has probability `p`.
Nesting represents conditional probabilities, including after earlier outcomes. -/
inductive Lottery (α : Type) where
  | certain (x : α)
  | mix (p : ℚ) (yes no : Lottery α) (lo : 0 ≤ p) (hi : p ≤ 1)

namespace Lottery

variable {α : Type}

/-- Each branch carries its own continuation. -/
def expect (d : Lottery α) (f : α → ℚ) : ℚ :=
  match d with
  | .certain x => f x
  | .mix p y n _ _ => p * y.expect f + (1 - p) * n.expect f

/-- A constant payoff is unchanged by any sequence of draws. -/
theorem expect_const (d : Lottery α) (c : ℚ) : d.expect (fun _ => c) = c := by
  induction d with
  | certain => rfl
  | mix p y n lo hi iy ineg =>
    rw [expect, iy, ineg, ← add_mul, add_sub_cancel, one_mul]

/-- Increasing each terminal payoff increases the expectation weakly. -/
theorem expect_mono (d : Lottery α) {f g : α → ℚ} (h : ∀ x, f x ≤ g x) :
    d.expect f ≤ d.expect g := by
  induction d with
  | certain x => exact h x
  | mix p y n lo hi iy ineg =>
    exact add_le_add (mul_le_mul_of_nonneg_left iy lo)
      (mul_le_mul_of_nonneg_left ineg (sub_nonneg.mpr hi))

/-- A pointwise lower bound also holds in expectation. -/
theorem le_expect (d : Lottery α) {f : α → ℚ} {c : ℚ} (h : ∀ x, c ≤ f x) :
    c ≤ d.expect f :=
  (d.expect_const c).symm.le.trans (d.expect_mono h)

/-- A pointwise upper bound also holds in expectation. -/
theorem expect_le (d : Lottery α) {f : α → ℚ} {c : ℚ} (h : ∀ x, f x ≤ c) :
    d.expect f ≤ c :=
  (d.expect_mono h).trans (d.expect_const c).le

end Lottery

/-- The order fixes how to break ties. Repeated entries are harmless. -/
structure Menu (α : Type) where
  /-- Legal options in tie-breaking order. -/
  items : List α
  /-- At least one option is available. -/
  nonempty : items ≠ []

/-- A game with public state `S`, moves `A` and replies `B`.
Transitions on illegal inputs never contribute to play. -/
structure Game (S A B : Type) where
  /-- Legal moves in the current state. -/
  moves : S → Menu A
  /-- Legal replies after observing the first player’s move. -/
  replies : S → A → Menu B
  /-- Distribution of the next public state given both actions. -/
  step : S → A → B → Lottery S
  /-- Terminal payoff to the first player. -/
  reward : S → ℚ

namespace Game

variable {S A B : Type} (G : Game S A B)

/-- Most recent round first. The next state is supplied separately. -/
abbrev History (S A B : Type) := List (S × A × B)

/-- The clock counts rounds left **after** the current round. -/
abbrev Policy := ℕ → History S A B → (s : S) → Lottery {a // a ∈ (G.moves s).items}

/-- The opponent sees the move before choosing a legal reply. -/
abbrev Response :=
  ℕ → History S A B → (s : S) → (a : A) → Lottery {b // b ∈ (G.replies s a).items}

/-- Expected reward at a specified horizon, including the current round. -/
def play (π : G.Policy) (ρ : G.Response) : ℕ → History S A B → S → ℚ
  | 0, _, s => G.reward s
  | n + 1, hist, s =>
    (π n hist s).expect fun a =>
      (ρ n hist s a.val).expect fun b =>
        (G.step s a.val b.val).expect (play π ρ n ((s, a.val, b.val) :: hist))

end Game

/-! ## Backward induction with legal, deterministic choices -/

namespace Menu

variable {α : Type} (m : Menu α) (f : α → ℚ)

/-- Return the first maximizer, with a certificate of membership. -/
def maximize : {a // a ∈ m.items} :=
  let h := Option.isSome_iff_ne_none.mpr (mt List.argmax_eq_none.mp m.nonempty :
    m.items.argmax f ≠ none)
  ⟨_, List.argmax_mem (Option.get_mem h)⟩

/-- Return the first minimizer, with a certificate of membership. -/
def minimize : {a // a ∈ m.items} :=
  let h := Option.isSome_iff_ne_none.mpr (mt List.argmin_eq_none.mp m.nonempty :
    m.items.argmin f ≠ none)
  ⟨_, List.argmin_mem (Option.get_mem h)⟩

/-- Every legal option scores at most as much as the selected maximizer. -/
theorem le_maximize (x : {a // a ∈ m.items}) : f x.val ≤ f (m.maximize f).val :=
  List.le_of_mem_argmax x.property (Option.get_mem _)

/-- Every legal option scores at least as much as the selected minimizer. -/
theorem minimize_le (x : {a // a ∈ m.items}) : f (m.minimize f).val ≤ f x.val :=
  List.le_of_mem_argmin x.property (Option.get_mem _)

end Menu

namespace Game

variable {S A B : Type} (G : Game S A B)

/-- Continuation score when both actions are fixed. -/
def score (v : S → ℚ) (s : S) (a : A) (b : B) : ℚ := (G.step s a b).expect v

/-- A worst legal reply to a specified move. -/
def counter (v : S → ℚ) (s : S) (a : A) :=
  (G.replies s a).minimize (G.score v s a)

/-- Score guaranteed by `a` for continuation values `v`. -/
def secure (v : S → ℚ) (s : S) (a : A) : ℚ :=
  G.score v s a (G.counter v s a).val

/-- Best legal move when the opponent sees it before replying. -/
def choose (v : S → ℚ) (s : S) := (G.moves s).maximize (G.secure v s)

/-- One more round of planning. -/
def backup (v : S → ℚ) (s : S) : ℚ := G.secure v s (G.choose v s).val

/-- Exact rational value for `n` remaining rounds. -/
def value : ℕ → S → ℚ
  | 0 => G.reward
  | n + 1 => G.backup (value n)

/-- The selection is pure and does not need the history. -/
def optimal : G.Policy := fun n _ s => .certain (G.choose (G.value n) s)

/-- The response is pure but may depend on the realized move. -/
def defense : G.Response := fun n _ s a => .certain (G.counter (G.value n) s a)

/-- A particular legal reply can only improve on the worst-case score. -/
theorem secure_le (v : S → ℚ) (s : S) (a : A) (b : {b // b ∈ (G.replies s a).items}) :
    G.secure v s a ≤ G.score v s a b.val :=
  (G.replies s a).minimize_le _ b

/-- The Bellman update dominates the guarantee of each legal move. -/
theorem le_backup (v : S → ℚ) (s : S) (a : {a // a ∈ (G.moves s).items}) :
    G.secure v s a.val ≤ G.backup v s :=
  (G.moves s).le_maximize _ a

/-- A lower certificate needs one legal move against every legal reply. -/
theorem le_backup_iff (v : S → ℚ) (s : S) (c : ℚ) :
    c ≤ G.backup v s ↔
      ∃ a ∈ (G.moves s).items, ∀ b ∈ (G.replies s a).items, c ≤ G.score v s a b := by
  constructor
  · intro h
    exact ⟨_, (G.choose v s).property, fun b hb => h.trans (G.secure_le v s _ ⟨b, hb⟩)⟩
  · rintro ⟨a, ha, h⟩
    exact (h _ (G.counter v s a).property).trans (G.le_backup v s ⟨a, ha⟩)

/-- An upper certificate can give a different reply for each move. -/
theorem backup_le_iff (v : S → ℚ) (s : S) (c : ℚ) :
    G.backup v s ≤ c ↔
      ∀ a ∈ (G.moves s).items, ∃ b ∈ (G.replies s a).items, G.score v s a b ≤ c := by
  constructor
  · intro h a ha
    exact ⟨_, (G.counter v s a).property, (G.le_backup v s ⟨a, ha⟩).trans h⟩
  · intro h
    obtain ⟨b, hb, le⟩ := h _ (G.choose v s).property
    exact (G.secure_le v s _ ⟨b, hb⟩).trans le

/-- A lower bound against every randomized, history-dependent response. -/
theorem guarantee (ρ : G.Response) (n : ℕ) (hist : History S A B) (s : S) :
    G.value n s ≤ G.play G.optimal ρ n hist s := by
  induction n generalizing hist s with
  | zero => exact le_rfl
  | succ n ih =>
    rw [play, value]
    simp only [optimal, Lottery.expect]
    apply Lottery.le_expect
    intro b
    exact (G.secure_le (G.value n) s (G.choose (G.value n) s).val b).trans
      (Lottery.expect_mono _ (ih _))

/-- An upper bound even if the first player uses the full history and randomizes. -/
theorem ceiling (π : G.Policy) (n : ℕ) (hist : History S A B) (s : S) :
    G.play π G.defense n hist s ≤ G.value n s := by
  induction n generalizing hist s with
  | zero => exact le_rfl
  | succ n ih =>
    rw [play, value]
    apply Lottery.expect_le
    intro a
    simp only [defense, Lottery.expect]
    exact (Lottery.expect_mono _ (ih _)).trans (G.le_backup (G.value n) s a)

/-- The selected pair of strategies attains the value after every history. -/
theorem optimal_play (n : ℕ) (hist : History S A B) (s : S) :
    G.play G.optimal G.defense n hist s = G.value n s :=
  le_antisymm (G.ceiling _ n hist s) (G.guarantee _ n hist s)

/-- Decide a threshold question without searching over strategies. -/
theorem can_force_iff (n : ℕ) (hist : History S A B) (s : S) (c : ℚ) :
    (∃ π : G.Policy, ∀ ρ : G.Response, c ≤ G.play π ρ n hist s) ↔ c ≤ G.value n s := by
  constructor
  · rintro ⟨π, h⟩
    exact (h G.defense).trans (G.ceiling π n hist s)
  · intro h
    exact ⟨G.optimal, fun ρ => h.trans (G.guarantee ρ n hist s)⟩

end Game
end Cslib.Planning
