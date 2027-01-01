/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module

public import Cslib.Init
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Appending tuples

Lemmas about `Fin.append` not (yet) in Mathlib: the two parts of an appended tuple never overlap,
appending constant tuples with the same value gives a constant tuple, appending preserves entrywise
membership, and appending commutes with post-composition and with updating an entry on either side.
`Fin.append_addNat` is `Fin.append_right` in the form that `simp` gives to an index of
`Fin (n + n)`.
-/

@[expose] public section

namespace Fin

variable {α β : Sort*} {m n : ℕ}

/-- The two parts of `Fin.append` never overlap. -/
theorem castAdd_ne_natAdd (i : Fin m) (j : Fin n) : castAdd n i ≠ natAdd m j :=
  Fin.ne_of_lt ((castAdd_lt n i).trans_le (Nat.le_add_right m j))

/-- `Fin.append_right` on `Fin (n + n)`, where `simp` rewrites `natAdd n i` to `i.addNat n`. -/
@[simp]
theorem append_addNat (a b : Fin n → α) (i : Fin n) : append a b (i.addNat n) = b i := by
  rw [← natAdd_eq_addNat, append_right]

/-- Appending two constant tuples with the same value gives a constant tuple. -/
@[simp]
theorem append_const (a : α) : append (fun _ : Fin m => a) (fun _ : Fin n => a) = fun _ => a :=
  append_castAdd_natAdd (f := fun _ => a)

/-- Entrywise membership is preserved by `Fin.append`. -/
theorem append_mem_append {α γ : Type*} [Membership α γ] {a : Fin m → α} {b : Fin n → α}
    {s : Fin m → γ} {t : Fin n → γ} (ha : ∀ i, a i ∈ s i) (hb : ∀ i, b i ∈ t i) (j : Fin (m + n)) :
    append a b j ∈ append s t j := by
  cases j using addCases <;> simp [ha, hb]

/-- Post-composition commutes with `Fin.append`. -/
theorem comp_append (f : α → β) (a : Fin m → α) (b : Fin n → α) :
    f ∘ append a b = append (f ∘ a) (f ∘ b) := by
  funext i
  cases i using addCases <;> simp

/-- Updating an entry of the left tuple is updating the appended tuple at `castAdd`. -/
theorem append_update_left (a : Fin m → α) (b : Fin n → α) (i : Fin m) (x : α) :
    append (Function.update a i x) b = Function.update (append a b) (castAdd n i) x := by
  funext l
  cases l using addCases with
  | left j => simp [Function.update_apply]
  | right j => simp [Function.update_of_ne (castAdd_ne_natAdd i j).symm]

/-- Updating an entry of the right tuple is updating the appended tuple at `natAdd`. -/
theorem append_update_right (a : Fin m → α) (b : Fin n → α) (i : Fin n) (x : α) :
    append a (Function.update b i x) = Function.update (append a b) (natAdd m i) x := by
  funext l
  cases l using addCases with
  | left j => simp [Function.update_of_ne (castAdd_ne_natAdd j i)]
  | right j => simp [Function.update_apply]

end Fin
