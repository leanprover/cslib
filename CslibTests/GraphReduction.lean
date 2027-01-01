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

-- Compile-time check exercising Kennelly's Y → Δ theorem over any field.
example {K : Type*} [Lean.Grind.Field K] {gₐ g_b g_c : K} (hS : gₐ + g_b + g_c ≠ 0) (x y z : K) :
    let u := Kennelly.wyeEquilibrium gₐ g_b g_c x y z
    let S := gₐ + g_b + g_c
    gₐ * (x - u) * (x - u) + g_b * (y - u) * (y - u) + g_c * (z - u) * (z - u) =
      (gₐ * g_b / S) * (x - y) * (x - y) +
      (g_b * g_c / S) * (y - z) * (y - z) +
      (g_c * gₐ / S) * (z - x) * (z - x) :=
  Kennelly.kennelly_y_delta_energy_eq hS x y z
