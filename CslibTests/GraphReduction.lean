/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ashish Bora
-/
import Cslib.Algorithms.Lean.GraphReduction.YDelta
import Cslib.Algorithms.Lean.GraphReduction.Kennelly
import Cslib.Algorithms.Lean.GraphReduction.SeriesParallel

/-! # Tests for Y-Δ / Δ-Y Graph Reductions and Series-Parallel Reducer -/

set_option linter.hashCommand false

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.TimeM
open Cslib.Algorithms.Lean.GraphReduction

/-- Helper to build a decidable complete graph on `[0, ..., n-1]`. -/
private def mkComplete (n : ℕ) : DecActiveGraph ℕ where
  toActiveGraph := ActiveGraph.completeGraph (List.range n) List.nodup_range
  decAdj x y := by
    dsimp [ActiveGraph.completeGraph]
    infer_instance

-- Triangle K₃ reduces completely to 0 vertices in 3 series-parallel ticks.
#guard ⟪(mkComplete 3).spReduce⟫.verts == []
#guard (mkComplete 3).spReduce.time == 3

-- K₄ is not series-parallel (every vertex has degree 3), so spReduce performs 0 ticks.
#guard ⟪(mkComplete 4).spReduce⟫.verts.length == 4
#guard (mkComplete 4).spReduce.time == 0

-- Compile-time checks exercising soundness, linear time bound, and maximality.
example (G : DecActiveGraph ℕ) :
    ActiveGraph.YDeltaReachable G.toActiveGraph ⟪G.spReduce⟫.toActiveGraph :=
  G.spReduce_sound

example (G : DecActiveGraph ℕ) :
    G.spReduce.time ≤ G.verts.length :=
  G.spReduce_time_le

example (G : DecActiveGraph ℕ) :
    ∀ v ∈ ⟪G.spReduce⟫.verts, 3 ≤ (⟪G.spReduce⟫.neighbors v).length :=
  G.spReduce_irreducible

-- Compile-time check exercising Kennelly's Y → Δ theorem over `ℚ`.
example (x y z : ℚ) :
    let u := Kennelly.wyeEquilibrium (1 : ℚ) 2 3 x y z
    1 * (x - u) * (x - u) + 2 * (y - u) * (y - u) + 3 * (z - u) * (z - u) =
      (1 * 2 / (1 + 2 + 3)) * (x - y) * (x - y) +
      (2 * 3 / (1 + 2 + 3)) * (y - z) * (y - z) +
      (3 * 1 / (1 + 2 + 3)) * (z - x) * (z - x) :=
  Kennelly.kennelly_y_delta_energy_eq (by decide) x y z
