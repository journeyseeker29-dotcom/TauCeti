/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.CalderonZygmund.T1.Cutoff

/-!
# Almost-Orthogonality Estimates for the `T(1)` Theorem

This file begins the David–Journé almost-orthogonality estimates for the wavelet matrix entries
`B (dyadicWaveletAt k y) (dyadicWaveletAt j x)` of a Schwartz bilinear form `B` with standard
kernel `K`. It records the two pointwise ingredients of the far off-diagonal regime
(`j ≤ k`, `4 * 2 ^ (-j) ≤ dist x y`).

## Main results

* `TauCeti.integral_kernel_dyadicWaveletAt_sub_center`: by the cancellation `∫ ψ_k^y = 0`,
  subtracting `K u y` inside the `v`-integral does not change it.
* `TauCeti.norm_kernel_sub_far_le`: the kernel difference `‖K u v - K u y‖` is bounded by
  `(5 / 3) ^ (n + δ) * C_K * s ^ δ / (r + dist x y) ^ (n + δ)` for `u` near `x`, `v` near `y`.
-/

public section

open MeasureTheory Metric SchwartzMap Set Topology
open scoped ENNReal NNReal

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-! ### Far off-diagonal regime -/

/-- For `j ≤ k` and `4 * 2 ^ (-j) ≤ dist x y`, subtracting `K u y` inside the `v`-integral
leaves `∫ v, K u v * ψ_k^y(v) * ψ_j^x(u)` unchanged because `∫ ψ_k^y = 0`. -/
theorem integral_kernel_dyadicWaveletAt_sub_center
    {K : V → V → ℂ} {C_K : ℝ≥0} {δ : ℝ} (hK : IsStandardKernel K C_K δ)
    {j k : ℤ} (hjk : j ≤ k) {x y : V} (hfar : 4 * (2 : ℝ) ^ (-j) ≤ dist x y) (u : V) :
    (∫ v, K u v * dyadicWaveletAt k y v * dyadicWaveletAt j x u) =
      ∫ v, (K u v - K u y) * dyadicWaveletAt k y v * dyadicWaveletAt j x u := by
  set r : ℝ := (2 : ℝ) ^ (-j)
  set s : ℝ := (2 : ℝ) ^ (-k)
  have hr : 0 < r := zpow_pos (by norm_num) _
  have hsr : s ≤ r := zpow_le_zpow_right₀ (by norm_num) (neg_le_neg hjk)
  by_cases hu : u ∈ tsupport (dyadicWaveletAt j x)
  · have hint1 : Integrable (fun v ↦ K u v * dyadicWaveletAt k y v * dyadicWaveletAt j x u) := by
      have hku : ContinuousOn (fun v ↦ K u v) (closedBall y s) :=
        hK.continuousOn_uncurry.comp (continuous_const.prodMk continuous_id).continuousOn
          fun v hv hEq ↦ by
            dsimp only [id_eq] at hEq
            have h1 : dist u y ≤ s := hEq ▸ hv
            have h2 : dist u x ≤ r := tsupport_dyadicWaveletAt_subset_closedBall j x hu
            linarith [dist_triangle_left x y u]
      have hsupp : Function.support
          (fun v ↦ K u v * dyadicWaveletAt k y v * dyadicWaveletAt j x u) ⊆ closedBall y s :=
        fun v hv ↦ tsupport_dyadicWaveletAt_subset_closedBall k y
          (subset_tsupport _ fun h0 ↦ hv (by simp [h0]))
      exact (integrableOn_iff_integrable_of_support_subset hsupp).1
        (((hku.mul (dyadicWaveletAt k y).continuous.continuousOn).mul
          continuousOn_const).integrableOn_compact (isCompact_closedBall y s))
    have hint2 : Integrable (fun v ↦ K u y * dyadicWaveletAt k y v * dyadicWaveletAt j x u) := by
      simpa [mul_assoc] using
        (((dyadicWaveletAt k y).integrable (μ := volume)).const_mul (K u y)).mul_const
          (dyadicWaveletAt j x u)
    have hzero : ∫ v, K u y * dyadicWaveletAt k y v * dyadicWaveletAt j x u = 0 := by
      simp_rw [mul_assoc, integral_const_mul, mul_comm (dyadicWaveletAt k y _),
        integral_const_mul, integral_dyadicWaveletAt, mul_zero]
    rw [← sub_zero (∫ v, _), ← hzero, ← integral_sub hint1 hint2]
    refine integral_congr_ae (ae_of_all _ fun v ↦ by dsimp only; ring)
  · have h0 : dyadicWaveletAt j x u = 0 :=
      (notMem_tsupport_iff_eventuallyEq.1 hu).self_of_nhds
    simp [h0]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Pointwise kernel difference bound in the far off-diagonal regime. -/
theorem norm_kernel_sub_far_le
    {K : V → V → ℂ} {C_K : ℝ≥0} {δ : ℝ} (hδ : 0 < δ) (hK : IsStandardKernel K C_K δ)
    {r s : ℝ} {x y u v : V} (hr : 0 < r) (hsr : s ≤ r) (hfar : 4 * r ≤ dist x y)
    (hux : dist u x ≤ r) (hvy : dist v y ≤ s) :
    ‖K u v - K u y‖ ≤ (5 / 3 : ℝ) ^ ((Module.finrank ℝ V : ℝ) + δ) * (C_K : ℝ) * s ^ δ /
      (r + dist x y) ^ ((Module.finrank ℝ V : ℝ) + δ) := by
  have huy : 3 / 4 * dist x y ≤ dist u y := by linarith [dist_triangle_left x y u]
  have hden : r + dist x y ≤ 5 / 3 * dist u y := by linarith
  have huy_pos : 0 < dist u y := by linarith
  have h2 : 2 * dist y v < dist u y := by rw [dist_comm y v]; linarith
  have hKv := hK.norm_sub_right_le h2
  rw [norm_sub_rev, dist_comm y v] at hKv
  have hs0 : 0 ≤ s := dist_nonneg.trans hvy
  have h1 : dist v y ^ δ ≤ s ^ δ := Real.rpow_le_rpow dist_nonneg hvy hδ.le
  have h3 : (r + dist x y) ^ ((Module.finrank ℝ V : ℝ) + δ) ≤
      (5 / 3 : ℝ) ^ ((Module.finrank ℝ V : ℝ) + δ) *
        dist u y ^ ((Module.finrank ℝ V : ℝ) + δ) := by
    rw [← Real.mul_rpow (by positivity) huy_pos.le]
    exact Real.rpow_le_rpow (by positivity) hden (by positivity)
  refine hKv.trans ?_
  rw [div_le_div_iff₀ (Real.rpow_pos_of_pos huy_pos _) (Real.rpow_pos_of_pos (by positivity) _)]
  calc (C_K : ℝ) * dist v y ^ δ * (r + dist x y) ^ ((Module.finrank ℝ V : ℝ) + δ)
      ≤ (C_K : ℝ) * s ^ δ * ((5 / 3 : ℝ) ^ ((Module.finrank ℝ V : ℝ) + δ) *
          dist u y ^ ((Module.finrank ℝ V : ℝ) + δ)) := by gcongr
    _ = _ := by ring

end TauCeti
