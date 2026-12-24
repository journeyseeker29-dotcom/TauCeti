/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Covering.DyadicCubes.Doubling
public import Mathlib.MeasureTheory.Integral.Average

/-! # Use test -/

public section

namespace TauCeti.DyadicSystem

open MeasureTheory Metric Set
open scoped ENNReal NNReal

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X}
  (𝒟 : DyadicSystem X μ) {D : ℝ≥0}

/-- Any two cubes are disjoint or nested. -/
theorem use_nested {k l : ℤ} (z : 𝒟.centers k) (w : 𝒟.centers l) :
    Disjoint (𝒟.cube k z) (𝒟.cube l w) ∨ 𝒟.cube k z ⊆ 𝒟.cube l w ∨ 𝒟.cube l w ⊆ 𝒟.cube k z := by
  rcases le_total k l with h | h
  · rcases 𝒟.cube_subset_or_disjoint h w z with h' | h'
    exacts [.inr (.inr h'), .inl h'.symm]
  · rcases 𝒟.cube_subset_or_disjoint h z w with h' | h'
    exacts [.inr (.inl h'), .inl h']

/-- The step of the Calderón–Zygmund decomposition: the average over a cube is at most a constant
times the average over its parent. -/
theorem use_average (hD : IsDoubling μ D) (hD0 : 0 < D) (f : X → ℝ≥0∞) (k : ℤ)
    (w : 𝒟.centers (k + 1)) :
    ⨍⁻ x in 𝒟.cube (k + 1) w, f x ∂μ ≤
      ENNReal.ofReal (D * (2 * 𝒟.C₀ / (𝒟.c₀ * 𝒟.δ)) ^ Real.logb 2 D) *
        ⨍⁻ x in 𝒟.cube k (𝒟.parent k w), f x ∂μ := by
  have h1 := 𝒟.C₀_pos
  have h2 := 𝒟.c₀_pos
  have h3 := 𝒟.δ_pos
  have hD0' : (0 : ℝ) < D := hD0
  have h := 𝒟.measure_cube_parent_le hD k w
  set C := ENNReal.ofReal (D * (2 * 𝒟.C₀ / (𝒟.c₀ * 𝒟.δ)) ^ Real.logb 2 D)
  have hC0 : C ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hCt : C ≠ ∞ := ENNReal.ofReal_ne_top
  have hinv : (μ (𝒟.cube (k + 1) w))⁻¹ ≤ C * (μ (𝒟.cube k (𝒟.parent k w)))⁻¹ := by
    have h' := ENNReal.inv_le_inv.2 h
    rw [ENNReal.mul_inv (.inl hC0) (.inl hCt)] at h'
    calc (μ (𝒟.cube (k + 1) w))⁻¹ = C * (C⁻¹ * (μ (𝒟.cube (k + 1) w))⁻¹) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel hC0 hCt, one_mul]
      _ ≤ _ := by gcongr
  rw [setLAverage_eq, setLAverage_eq, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ← mul_assoc]
  gcongr
  exact 𝒟.cube_subset_parent k w

/-- `n` generations up. -/
theorem use_ancestor (hD : IsDoubling μ D) (l : ℤ) (n : ℕ) (w : 𝒟.centers l) :
    μ (𝒟.cube (l - n) (𝒟.centerOf (l - n) w.val)) ≤
      ENNReal.ofReal (D * (2 * 𝒟.C₀ / (𝒟.c₀ * 𝒟.δ ^ n)) ^ Real.logb 2 D) * μ (𝒟.cube l w) := by
  simpa using 𝒟.measure_cube_le_of_inter_nonempty hD (k := l - n) (by lia)
    ⟨w.val, 𝒟.center_mem_cube l w, 𝒟.mem_cube_centerOf _ _⟩

end TauCeti.DyadicSystem
