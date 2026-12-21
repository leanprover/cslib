/-
Copyright (c) 2026 Erik Demaine, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Samuel Schlesinger
-/

module

public import Cslib.Computability.Machines.WordRAM.Execution

/-!
# Word-width resizing and monotonicity for word RAMs

Defines word-width resizing (`Data.setWidth`, `State.setWidth`, zero-extending when widening and
truncating when narrowing) and width-monotonicity (`Semantics.WidthMono`, `Instr.WidthMono`,
`Program.WidthMono`), showing that halting executions of width-monotonic programs lift to every
larger word width `w' ≥ w` with zero-extended final data and output and the same exact instruction
count (`Terminates.mono_width`, `Terminates.mono_width_init`).
-/

@[expose] public section

namespace Cslib.WordRAM

universe u

variable {σ : Signature.{u}} {w r : ℕ}

/-! ## Width-monotonic operations -/

/-- Operation `f` is width-monotonic under `S`: whenever `f` produces a `w`-bit result `val` from
`w`-bit arguments `args`, evaluating `f` on the zero-extended arguments at any larger width
`w' ≥ w` returns `val.setWidth w'`. -/
def Semantics.WidthMono (S : Semantics σ) (f : σ.Op) : Prop :=
  ∀ ⦃w w' : ℕ⦄ ⦃args : Fin (σ.Arity f) → BitVec w⦄ ⦃val : BitVec w⦄,
    S.interp w f args = some val → w ≤ w' →
    S.interp w' f (fun i => (args i).setWidth w') = some (val.setWidth w')

/-- `shiftLeftChecked` is monotonic under zero-extension to `w' ≥ w`. -/
theorem shiftLeftChecked_mono {w' : ℕ} {x y val : BitVec w}
    (h : shiftLeftChecked x y = some val) (hw : w ≤ w') :
    shiftLeftChecked (x.setWidth w') (y.setWidth w') = some (val.setWidth w') := by
  obtain ⟨hov, rfl⟩ := shiftLeftChecked_eq_some_iff.1 h
  have hovw' : x.toNat <<< y.toNat < 2 ^ w' :=
    hov.trans_le (Nat.pow_le_pow_right Nat.two_pos hw)
  have hov' : (x.setWidth w').toNat <<< (y.setWidth w').toNat < 2 ^ w' := by
    simpa [BitVec.toNat_setWidth_of_le hw] using hovw'
  refine shiftLeftChecked_eq_some_iff.2 ⟨hov', BitVec.eq_of_toNat_eq ?_⟩
  simp [BitVec.toNat_setWidth_of_le hw, Nat.mod_eq_of_lt hov, Nat.mod_eq_of_lt hovw']

/-- `BinOp.evalTotalNat` is monotonic under zero-extension to `w' ≥ w`. -/
theorem BinOp.evalTotalNat_mono {w' : ℕ} {f : BinOp} {x y val : BitVec w}
    (h : f.evalTotalNat x y = some val) (hw : w ≤ w') :
    f.evalTotalNat (x.setWidth w') (y.setWidth w') = some (val.setWidth w') := by
  have hpow : 2 ^ w ≤ 2 ^ w' := Nat.pow_le_pow_right Nat.two_pos hw
  have htoNat : ∀ z : BitVec w, (z.setWidth w').toNat = z.toNat := fun z =>
    BitVec.toNat_setWidth_of_le hw
  cases f with
  | add | mul =>
    simp only [evalTotalNat] at h ⊢
    split at h
    · next hov =>
      cases h
      simp only [htoNat, hov.trans_le hpow, ↓reduceIte, Option.some.injEq]
      exact BitVec.eq_of_toNat_eq (by
        simp [htoNat, Nat.mod_eq_of_lt hov, Nat.mod_eq_of_lt (hov.trans_le hpow)])
    · cases h
  | sub =>
    cases h
    simp only [evalTotalNat, BitVec.setWidth_le_setWidth_iff_of_le hw, Option.some.injEq]
    split
    · next hle =>
      exact BitVec.eq_of_toNat_eq (by
        rw [BitVec.toNat_sub_of_le ((BitVec.setWidth_le_setWidth_iff_of_le hw).2 hle),
          htoNat, htoNat, htoNat, BitVec.toNat_sub_of_le hle])
    · simp
  | shiftLeft => exact shiftLeftChecked_mono h hw
  | div | mod | and | or | xor | shiftRight =>
    cases h; exact congrArg some (BitVec.eq_of_toNat_eq (by simp [htoNat]))

/-- `BinOp.evalExact` is monotonic under zero-extension to `w' ≥ w`. -/
theorem BinOp.evalExact_mono {w' : ℕ} {f : BinOp} {x y val : BitVec w}
    (h : f.evalExact x y = some val) (hw : w ≤ w') :
    f.evalExact (x.setWidth w') (y.setWidth w') = some (val.setWidth w') := by
  have htot := BinOp.evalTotalNat_mono (BinOp.evalTotalNat_of_evalExact_eq_some h) hw
  cases f with
  | sub =>
    simp only [evalExact] at h ⊢
    split at h
    · next hle =>
      have hle' : y.setWidth w' ≤ x.setWidth w' := (BitVec.setWidth_le_setWidth_iff_of_le hw).2 hle
      simpa only [evalTotalNat, hle', ↓reduceIte] using htot
    · cases h
  | div | mod =>
    simp only [evalExact] at h ⊢
    split at h
    · cases h
    · next hne =>
      have hne' : y.setWidth w' ≠ 0#w' := by
        simpa [BitVec.toNat_eq, BitVec.toNat_setWidth_of_le hw] using hne
      simpa only [evalTotalNat, hne', ↓reduceIte] using htot
  | add | mul | and | or | xor | shiftLeft | shiftRight => exact htot

/-- Under `Semantics.ofBinOp eval` with width-monotonic binary operations, a standard operation is
width-monotonic iff it is not `.width`. -/
theorem Semantics.ofBinOp_widthMono_iff
    {eval : BinOp → {w : ℕ} → BitVec w → BitVec w → Option (BitVec w)}
    (mono : ∀ {w w' : ℕ} {f : BinOp} {x y val : BitVec w},
      eval f x y = some val → w ≤ w' →
      eval f (x.setWidth w') (y.setWidth w') = some (val.setWidth w'))
    {f : StandardOp} : (Semantics.ofBinOp eval).WidthMono f ↔ f ≠ .width := by
  constructor
  · rintro h rfl
    have h01 := h (w := 0) (w' := 1) (args := Fin.elim0) (val := 0#0) rfl (Nat.zero_le 1)
    simp at h01
  · intro hf w w' args val h hw
    cases f with
    | bin _ => exact mono h hw
    | const n =>
      simp only [ofBinOp_interp_const] at h ⊢
      split at h
      · next hn =>
        cases h
        rw [ite_eq_left (hn.trans_le (Nat.pow_le_pow_right Nat.two_pos hw)),
          BitVec.setWidth_ofNat_of_le_of_lt hw hn]
      · cases h
    | width => exact absurd rfl hf

/-- Under `Semantics.exact`, an operation is width-monotonic iff it is not `.width`. -/
@[simp]
theorem Semantics.exact_widthMono_iff {f : StandardOp} :
    Semantics.exact.WidthMono f ↔ f ≠ .width :=
  Semantics.ofBinOp_widthMono_iff BinOp.evalExact_mono

/-- Under `Semantics.totalNat`, an operation is width-monotonic iff it is not `.width`. -/
@[simp]
theorem Semantics.totalNat_widthMono_iff {f : StandardOp} :
    Semantics.totalNat.WidthMono f ↔ f ≠ .width :=
  Semantics.ofBinOp_widthMono_iff BinOp.evalTotalNat_mono

/-! ## Resizing data and states -/

/-- Resize the registers and memory to `w'` bits. Widening zero-extends each word and sets
new addresses to zero. Narrowing truncates each word and drops addresses that no longer fit. -/
@[simps regs]
def Data.setWidth (w' : ℕ) (x : Data w r) : Data w' r where
  regs i := (x.regs i).setWidth w'
  mem a := if a.toNat < 2 ^ w then (x.mem (a.setWidth w)).setWidth w' else 0#w'

/-- Reading address `0#w'` from `x.setWidth w'` returns `(x.mem 0#w).setWidth w'`. -/
@[simp]
theorem Data.setWidth_mem_zero {w' : ℕ} (x : Data w r) :
    (x.setWidth w').mem 0#w' = (x.mem 0#w).setWidth w' := by
  simp [setWidth, Nat.two_pow_pos]

/-- Addresses at or above `2 ^ w` hold `0#w'` in `x.setWidth w'`. -/
theorem Data.setWidth_mem_of_le {w' : ℕ} (x : Data w r) {a : BitVec w'} (ha : 2 ^ w ≤ a.toNat) :
    (x.setWidth w').mem a = 0#w' := by
  simp [setWidth, Nat.not_lt_of_ge ha]

/-- At `w ≤ w'`, reading a widened address `a.setWidth w'` from `x.setWidth w'` returns
`(x.mem a).setWidth w'`. -/
theorem Data.setWidth_mem_setWidth {w' : ℕ} (x : Data w r) (a : BitVec w) (hw : w ≤ w') :
    (x.setWidth w').mem (a.setWidth w') = (x.mem a).setWidth w' := by
  have hlt : (a.setWidth w').toNat < 2 ^ w := by
    rw [BitVec.toNat_setWidth_of_le hw]
    exact a.isLt
  simp only [setWidth, hlt, ↓reduceIte, BitVec.setWidth_setWidth_of_le _ hw, BitVec.setWidth_eq]

/-- Resizing `Data` to its own width is the identity. -/
@[simp]
theorem Data.setWidth_self (x : Data w r) : x.setWidth w = x := by
  ext i : 2
  · simp [setWidth]
  · simp [setWidth, i.isLt]

/-- `Data.setWidth` commutes with `Data.setReg`. -/
theorem Data.setWidth_setReg (w' : ℕ) (x : Data w r) (i : Fin r) (val : BitVec w) :
    (x.setReg i val).setWidth w' = (x.setWidth w').setReg i (val.setWidth w') := by
  ext j : 2
  · simp [Function.apply_update (fun _ => BitVec.setWidth w'), setWidth]
  · rfl

/-- At `w ≤ w'`, `Data.setWidth` commutes with `Data.setMem`. -/
theorem Data.setWidth_setMem {w' : ℕ} (x : Data w r) (addr val : BitVec w) (hw : w ≤ w') :
    (x.setMem addr val).setWidth w' =
      (x.setWidth w').setMem (addr.setWidth w') (val.setWidth w') := by
  ext a : 2
  · rfl
  · by_cases heq : a = addr.setWidth w'
    · subst heq
      simp [setWidth_mem_setWidth _ _ hw]
    · simp only [setWidth, setMem_mem, Function.update_of_ne heq]
      split_ifs with hlt
      · have hne : a.setWidth w ≠ addr := fun h => heq <| BitVec.eq_of_toNat_eq <| by
          rw [BitVec.toNat_setWidth_of_le hw, ← h, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt]
        rw [Function.update_of_ne hne]
      · rfl

/-- Resize the machine data, preserving the program counter. -/
@[simps]
def State.setWidth (w' : ℕ) (s : State w r) : State w' r := ⟨s.pc, s.data.setWidth w'⟩

/-- Resizing a `State` to its own width is the identity. -/
@[simp]
theorem State.setWidth_self (s : State w r) : s.setWidth w = s := by
  ext <;> simp

/-- Zero-extension to `w' ≥ w` preserves and reflects branch conditions. -/
theorem Cond.holds_setWidth_iff {w' : ℕ} {c : Cond r} {x : Data w r} (hw : w ≤ w') :
    c.Holds (x.setWidth w') ↔ c.Holds x := by
  cases c with
  | eq i j =>
    simp only [Cond.Holds, Data.setWidth_regs, BitVec.toNat_eq, BitVec.toNat_setWidth_of_le hw]
  | lt i j => exact BitVec.setWidth_lt_setWidth_iff_of_le hw

/-- Widening `Data.init input hlen` to `w' ≥ w` yields `Data.init` on the zero-extended input. -/
theorem Data.setWidth_init {w' : ℕ} {input : List (BitVec w)} (hlen : input.length < 2 ^ w)
    (hw : w ≤ w') :
    (Data.init input hlen : Data w r).setWidth w' =
      Data.init (input.map (BitVec.setWidth w'))
        (by simpa only [List.length_map] using
          hlen.trans_le (Nat.pow_le_pow_right Nat.two_pos hw)) := by
  ext a : 2
  · simp [setWidth, init]
  · by_cases ha0 : a = 0#w'
    · subst ha0
      simp [BitVec.setWidth_ofNat_of_le_of_lt hw hlen]
    · by_cases hlt : a.toNat < 2 ^ w
      · have hne : a.setWidth w ≠ 0#w := by
          simpa [BitVec.toNat_eq, Nat.mod_eq_of_lt hlt] using ha0
        simp only [setWidth, hlt, ↓reduceIte, init_mem_of_ne_zero _ hne,
          init_mem_of_ne_zero _ ha0, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt,
          List.getElem?_map]
        cases input[a.toNat - 1]? <;> simp
      · have hge : input.length ≤ a.toNat - 1 := by lia
        simp only [setWidth, hlt, ↓reduceIte, init_mem_of_ne_zero _ ha0, List.getElem?_map,
          List.getElem?_eq_none hge, Option.map_none, Option.getD_none]

/-- Widening `State.init input hlen` to `w' ≥ w` yields `State.init` on the zero-extended input. -/
theorem State.setWidth_init {w' : ℕ} {input : List (BitVec w)} (hlen : input.length < 2 ^ w)
    (hw : w ≤ w') :
    (State.init input hlen : State w r).setWidth w' =
      State.init (input.map (BitVec.setWidth w'))
        (by simpa only [List.length_map] using
          hlen.trans_le (Nat.pow_le_pow_right Nat.two_pos hw)) :=
  State.ext rfl (Data.setWidth_init hlen hw)

/-! ## Word-size monotonicity of execution -/

/-- Whether an instruction is width-monotonic under semantics `S` (trivially true for every
non-ALU instruction, and `S.WidthMono f` for `alu f dst args`). -/
@[simp]
def Instr.WidthMono : Instr σ r → Semantics σ → Prop
  | .alu f _ _, S => S.WidthMono f
  | .copy _ _, _ | .load _ _, _ | .store _ _, _ | .jump _, _ | .branch _ _, _ | .halt _, _ => True

/-- Whether every instruction in program `p` is width-monotonic under semantics `S`. -/
def Program.WidthMono (p : Program σ r) (S : Semantics σ) : Prop :=
  ∀ i ∈ p, i.WidthMono S

/-- The empty program is width-monotonic under every semantics. -/
@[simp]
theorem Program.widthMono_nil (S : Semantics σ) :
    Program.WidthMono ([] : Program σ r) S := by
  simp [Program.WidthMono]

/-- A cons program is width-monotonic iff its head and tail are. -/
@[simp]
theorem Program.widthMono_cons {S : Semantics σ} {i : Instr σ r} {p : Program σ r} :
    Program.WidthMono (i :: p) S ↔ i.WidthMono S ∧ Program.WidthMono p S := by
  simp [Program.WidthMono]

/-- A concatenated program is width-monotonic iff both parts are. -/
@[simp]
theorem Program.widthMono_append {S : Semantics σ} {p q : Program σ r} :
    Program.WidthMono (p ++ q) S ↔ Program.WidthMono p S ∧ Program.WidthMono q S := by
  simp [Program.WidthMono, or_imp, forall_and]

section MonoWidth

variable {S : Semantics σ} {w' : ℕ} {p : Program σ r} {s t : State w r} {d : Data w r}
  {val : BitVec w} {n : ℕ}

/-- A continuing step of a width-monotonic program lifts via `State.setWidth` to every larger
word width `w' ≥ w`. -/
theorem Next.mono_width (h : Next S w p s t) (hp : p.WidthMono S) (hw : w ≤ w') :
    Next S w' p (s.setWidth w') (t.setWidth w') := by
  unfold Next step at h
  cases hpc : p[s.pc]? with
  | none => simp [hpc] at h
  | some instr =>
    cases instr with
    | copy dst src =>
      simp only [hpc, Outcome.next.injEq] at h
      subst h
      simpa only [State.setWidth, Data.setWidth_setReg, Data.setWidth_regs] using
        Next.of_copy (S := S) (s := s.setWidth w') hpc
    | alu f dst args =>
      simp only [hpc] at h
      cases hf : S.interp w f (s.data.regs ∘ args) with
      | none => simp [hf] at h
      | some val =>
        simp only [hf, Outcome.next.injEq] at h
        subst h
        have hm : S.WidthMono f := hp _ (List.mem_of_getElem? hpc)
        simpa only [State.setWidth, Data.setWidth_setReg] using
          Next.of_alu (S := S) (s := s.setWidth w') hpc (hm hf hw)
    | load dst addr =>
      simp only [hpc, Outcome.next.injEq] at h
      subst h
      simpa only [State.setWidth, Data.setWidth_setReg, Data.setWidth_regs,
        Data.setWidth_mem_setWidth _ _ hw] using
        Next.of_load (S := S) (s := s.setWidth w') hpc
    | store addr src =>
      simp only [hpc, Outcome.next.injEq] at h
      subst h
      simpa only [State.setWidth, Data.setWidth_setMem _ _ _ hw, Data.setWidth_regs] using
        Next.of_store (S := S) (s := s.setWidth w') hpc
    | jump target =>
      simp only [hpc, Outcome.next.injEq] at h
      subst h
      exact Next.of_jump (S := S) (s := s.setWidth w') hpc
    | branch c target =>
      simp only [hpc, Outcome.next.injEq] at h
      subst h
      simpa only [State.setWidth, Cond.holds_setWidth_iff hw] using
        Next.of_branch (S := S) (s := s.setWidth w') hpc
    | halt _ => simp [hpc] at h

/-- Word-size monotonicity: a halting execution of a width-monotonic program succeeds with
zero-extended final data and output and the same exact instruction count at every larger word
width `w' ≥ w`. -/
theorem Terminates.mono_width (h : Terminates S w p s (.halt d val) n) (hp : p.WidthMono S)
    (hw : w ≤ w') :
    Terminates S w' p (s.setWidth w') (.halt (d.setWidth w') (val.setWidth w')) n := by
  obtain ⟨q, rfl, ht, rfl⟩ := h
  obtain ⟨rfl, i, hpc, rfl⟩ := step_eq_halt_iff.1 ht
  exact ⟨q.map ⟨State.setWidth w', fun hstep => hstep.mono_width hp hw⟩, rfl, step_halt hpc, rfl⟩

/-- Word-size monotonicity for halting executions from `State.init`. -/
theorem Terminates.mono_width_init {input : List (BitVec w)} {hlen : input.length < 2 ^ w}
    (h : Terminates S w p (State.init input hlen) (.halt d val) n)
    (hp : p.WidthMono S) (hw : w ≤ w') :
    Terminates S w' p
      (State.init (input.map (BitVec.setWidth w'))
        (by simpa only [List.length_map] using
          hlen.trans_le (Nat.pow_le_pow_right Nat.two_pos hw)))
      (.halt (d.setWidth w') (val.setWidth w')) n :=
  State.setWidth_init hlen hw ▸ h.mono_width hp hw

end MonoWidth

-- Standalone `attribute [scoped grind =]` attaches these dotted declarations (`Data.*`, `Cond.*`,
-- `State.*`) to `Cslib.WordRAM` rather than their inner prefix sub-namespaces, so
-- `open Cslib.WordRAM` activates them.
attribute [scoped grind =]
  Data.setWidth_regs Data.setWidth_mem_zero Data.setWidth_mem_setWidth
  Data.setWidth_self Data.setWidth_setReg
  State.setWidth_pc State.setWidth_data State.setWidth_self
  Cond.holds_setWidth_iff

end Cslib.WordRAM
