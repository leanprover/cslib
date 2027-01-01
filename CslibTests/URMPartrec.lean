/-
Copyright (c) 2026 Coleman Maher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Coleman Maher
-/

import Cslib.Computability.URM.Partrec

namespace CslibTests.URMPartrec

open Cslib.URM

/-- Sequential composition of `[S 0]` and `[S 0]` adds 2 to register 0. -/
example (x : ℕ) : eval (Program.seq [Instr.S 0] [Instr.S 0]) [x] = Part.some (x + 2) := by
  rw [eval_eq_evalRegs_output, evalRegs_seq, evalRegs_S]
  apply Part.ext; intro v
  simp [evalRegs_S, Regs.output, Regs.write, Regs.read, Regs.ofInputs]

/-- Every `Nat.Primrec` function is URM-computable via `urmComputable_iff_natPartrec`. -/
example : Computable 1 fun v => Part.some (v 0 * v 0 + 1) := by
  rw [urmComputable_iff_natPartrec (fun n => Part.some (n * n + 1))]
  exact Nat.Partrec.of_primrec
    (Primrec.nat_iff.mp (Primrec.succ.comp (Primrec.nat_mul.comp Primrec.id Primrec.id)))

/-- Conversely, every unary URM program defines a `Nat.Partrec` function. -/
example (p : Program) : Nat.Partrec fun x => eval p [x] :=
  eval_unary_natPartrec p

/-- Addition, multiplication, and `Nat.pair` are URM-computable. -/
example : Computable 2 fun v => Part.some (v 0 + v 1) := Computable.add
example : Computable 2 fun v => Part.some (v 0 * v 1) := Computable.mul
example : Computable 2 fun v => Part.some (Nat.pair (v 0) (v 1)) := Computable.natPair

end CslibTests.URMPartrec
