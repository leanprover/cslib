/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ashish Bora
-/

module

public import Cslib.Init

/-!
# Kennelly's Electrical Equivalence Theorem (Y-Δ / Δ-Y, Series, Parallel)

This file proves the exact algebraic invariance of electrical resistor networks
(Dirichlet energy / power dissipation and boundary currents / Schur complement of the
graph Laplacian) over any field `K` (`Lean.Grind.Field K`) under:
- Parallel edge combination
- Series vertex elimination
- Wye-Delta (Y → Δ) transformation (Kennelly's theorem)
- Delta-Wye (Δ → Y) inverse transformation

## Main results

- `series_energy_eq`, `series_current_eq`: Series reduction preserves Dirichlet energy and
  boundary current at Kirchhoff equilibrium.
- `kennelly_y_delta_energy_eq`, `kennelly_y_delta_current_a`: Y → Δ preserves Dirichlet energy
  and boundary currents at Kirchhoff equilibrium.
- `kennelly_delta_y_left_inv`, `kennelly_y_delta_right_inv`: Y → Δ and Δ → Y are exact
  algebraic inverses.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.GraphReduction.Kennelly

variable {K : Type u} [Lean.Grind.Field K]

/-- Parallel reduction preserves Dirichlet energy identically. -/
theorem parallel_energy_eq (g₁ g₂ x y : K) :
    g₁ * (x - y) * (x - y) + g₂ * (x - y) * (x - y) =
      (g₁ + g₂) * (x - y) * (x - y) := by
  grind

/-- Harmonic (Kirchhoff equilibrium) potential of a degree-2 internal vertex. -/
def seriesEquilibrium (g₁ g₂ x y : K) : K :=
  (g₁ * x + g₂ * y) / (g₁ + g₂)

/-- At Kirchhoff equilibrium, the net current leaving a degree-2 internal vertex is zero. -/
theorem series_kirchhoff_zero {g₁ g₂ : K} (h : g₁ + g₂ ≠ 0) (x y : K) :
    let u := seriesEquilibrium g₁ g₂ x y
    g₁ * (u - x) + g₂ * (u - y) = 0 := by
  dsimp only [seriesEquilibrium]
  grind

/-- Series reduction preserves Dirichlet energy at Kirchhoff equilibrium. -/
theorem series_energy_eq {g₁ g₂ : K} (h : g₁ + g₂ ≠ 0) (x y : K) :
    let u := seriesEquilibrium g₁ g₂ x y
    g₁ * (x - u) * (x - u) + g₂ * (y - u) * (y - u) =
      ((g₁ * g₂) / (g₁ + g₂)) * (x - y) * (x - y) := by
  dsimp only [seriesEquilibrium]
  grind

/-- Series reduction preserves boundary current at terminal `x`. -/
theorem series_current_eq {g₁ g₂ : K} (h : g₁ + g₂ ≠ 0) (x y : K) :
    let u := seriesEquilibrium g₁ g₂ x y
    g₁ * (x - u) = ((g₁ * g₂) / (g₁ + g₂)) * (x - y) := by
  dsimp only [seriesEquilibrium]
  grind

/-- Harmonic (Kirchhoff equilibrium) potential of the center vertex of a Y-star. -/
def wyeEquilibrium (gₐ g_b g_c x y z : K) : K :=
  (gₐ * x + g_b * y + g_c * z) / (gₐ + g_b + g_c)

/-- At Kirchhoff equilibrium, the net current leaving the center of a Y-star is zero. -/
theorem wye_kirchhoff_zero {gₐ g_b g_c : K} (hS : gₐ + g_b + g_c ≠ 0) (x y z : K) :
    let u := wyeEquilibrium gₐ g_b g_c x y z
    gₐ * (u - x) + g_b * (u - y) + g_c * (u - z) = 0 := by
  dsimp only [wyeEquilibrium]
  grind

/-- Kennelly's Energy Theorem (Y → Δ): Dirichlet energy of a Y-star at Kirchhoff equilibrium
equals the Dirichlet energy of the equivalent Δ-triangle. -/
theorem kennelly_y_delta_energy_eq {gₐ g_b g_c : K} (hS : gₐ + g_b + g_c ≠ 0) (x y z : K) :
    let u := wyeEquilibrium gₐ g_b g_c x y z
    let S := gₐ + g_b + g_c
    gₐ * (x - u) * (x - u) + g_b * (y - u) * (y - u) + g_c * (z - u) * (z - u) =
      (gₐ * g_b / S) * (x - y) * (x - y) +
      (g_b * g_c / S) * (y - z) * (y - z) +
      (g_c * gₐ / S) * (z - x) * (z - x) := by
  dsimp only [wyeEquilibrium]
  grind

/-- Kennelly's Current Theorem (Y → Δ): boundary current at terminal `a` is invariant. -/
theorem kennelly_y_delta_current_a {gₐ g_b g_c : K} (hS : gₐ + g_b + g_c ≠ 0) (x y z : K) :
    let u := wyeEquilibrium gₐ g_b g_c x y z
    let S := gₐ + g_b + g_c
    gₐ * (x - u) = (gₐ * g_b / S) * (x - y) + (g_c * gₐ / S) * (x - z) := by
  dsimp only [wyeEquilibrium]
  grind

/-- Kennelly Inversion Theorem (left inverse): Δ → Y after Y → Δ recovers `(gₐ, g_b, g_c)`. -/
theorem kennelly_delta_y_left_inv {gₐ g_b g_c : K}
    (ha : gₐ ≠ 0) (hb : g_b ≠ 0) (hc : g_c ≠ 0) (hS : gₐ + g_b + g_c ≠ 0) :
    let S := gₐ + g_b + g_c
    let gab := gₐ * g_b / S
    let gbc := g_b * g_c / S
    let gca := g_c * gₐ / S
    let P := gab * gbc + gbc * gca + gca * gab
    P / gbc = gₐ ∧ P / gca = g_b ∧ P / gab = g_c := by
  dsimp only
  grind

/-- Kennelly Inversion Theorem (right inverse): Y → Δ after Δ → Y recovers `(gab, gbc, gca)`. -/
theorem kennelly_y_delta_right_inv {gab gbc gca : K}
    (hab : gab ≠ 0) (hbc : gbc ≠ 0) (hca : gca ≠ 0)
    (hP : gab * gbc + gbc * gca + gca * gab ≠ 0) :
    let P := gab * gbc + gbc * gca + gca * gab
    let gₐ := P / gbc
    let g_b := P / gca
    let g_c := P / gab
    let S := gₐ + g_b + g_c
    gₐ * g_b / S = gab ∧ g_b * g_c / S = gbc ∧ g_c * gₐ / S = gca := by
  dsimp only
  grind

end Cslib.Algorithms.Lean.GraphReduction.Kennelly
