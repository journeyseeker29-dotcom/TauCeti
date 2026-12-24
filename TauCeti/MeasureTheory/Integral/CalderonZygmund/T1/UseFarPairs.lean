/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.CalderonZygmund.T1.AlmostOrthogonality
public import TauCeti.MeasureTheory.Integral.CalderonZygmund.T1.Basic

/-! Throwaway use test. -/

public section

open MeasureTheory Metric SchwartzMap
open scoped NNReal

namespace TauCeti

#check @IsStandardKernel.norm_integral_smul_le_of_dist_le
#check @IsStandardKernel.norm_integral_smul_left_le_of_dist_le
#check @IsStandardKernel.norm_integral_integral_mul_mul_le_of_dist_le

/-- Dyadic scales: the decay in `k - j`. -/
theorem use_dyadic {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]
    {K : V → V → ℂ} {C : ℝ≥0} {δ : ℝ} (h : IsStandardKernel K (Module.finrank ℝ V) C δ)
    {j k : ℤ} (hjk : j ≤ k) {x y : V} (hfar : 4 * (2 : ℝ) ^ (-j) ≤ dist x y) (φ ψ : 𝓢(V, ℂ))
    (hφ : tsupport φ ⊆ closedBall y (2 ^ (-k))) (h0 : ∫ v, φ v ∂μ = 0)
    (hψ : tsupport ψ ⊆ closedBall x (2 ^ (-j))) :
    ‖∫ u, ∫ v, K u v * φ v * ψ u ∂μ ∂μ‖ ≤
      (5 / 3 : ℝ) ^ ((Module.finrank ℝ V : ℝ) + δ) * C * ((2 : ℝ) ^ (-k)) ^ δ /
        ((2 : ℝ) ^ (-j) + dist x y) ^ ((Module.finrank ℝ V : ℝ) + δ) * (∫ v, ‖φ v‖ ∂μ) *
          ∫ u, ‖ψ u‖ ∂μ :=
  h.norm_integral_integral_mul_mul_le_of_dist_le
    (add_nonneg (Nat.cast_nonneg _) h.exponent_pos.le)
    (lt_of_lt_of_le (by positivity) hfar)
    (zpow_le_zpow_right₀ one_le_two (neg_le_neg hjk)) hfar φ.integrable
    (ae_of_all _ fun v hv ↦ image_eq_zero_of_notMem_tsupport fun hv' ↦ hv (hφ hv')) h0
    ψ.integrable
    (ae_of_all _ fun v hv ↦ image_eq_zero_of_notMem_tsupport fun hv' ↦ hv (hψ hv'))

/-- One point `u`: decay away from the support, vector valued, real kernel. -/
theorem use_point {X E : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {K : X → X → ℝ} {n δ s : ℝ} {C : ℝ≥0} {u y : X}
    (h : IsStandardKernel K n C δ) (hn : 0 ≤ n + δ) (huy : 0 < dist u y) (hs : 0 ≤ s)
    (hsu : 4 * s ≤ dist u y) {φ : X → E} (hφ : Integrable φ μ)
    (hφs : ∀ᵐ v ∂μ, v ∉ closedBall y s → φ v = 0) (h0 : ∫ v, φ v ∂μ = 0) :
    ‖∫ v, K u v • φ v ∂μ‖ ≤
      (5 / 3 : ℝ) ^ (n + δ) * C * s ^ δ / (s + dist u y) ^ (n + δ) * ∫ v, ‖φ v‖ ∂μ :=
  h.norm_integral_smul_le_of_dist_le hn huy le_rfl hsu (by simpa using hs) hφ hφs h0

/-- Matrix-valued kernels acting on vectors through a normed algebra of operators. -/
example {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : X → X → F →L[ℝ] F} {n δ r s : ℝ} {C : ℝ≥0}
    {x y u : X} (h : IsStandardKernel K n C δ) (hn : 0 ≤ n + δ) (hxy : 0 < dist x y) (hsr : s ≤ r)
    (hfar : 4 * r ≤ dist x y) (hux : dist u x ≤ r) {φ : X → F} (hφ : Integrable φ μ)
    (hφs : ∀ᵐ v ∂μ, v ∉ closedBall y s → φ v = 0) (h0 : ∫ v, φ v ∂μ = 0) :
    ‖∫ v, K v u (φ v) ∂μ‖ ≤
      (5 / 3 : ℝ) ^ (n + δ) * C * s ^ δ / (r + dist x y) ^ (n + δ) * ∫ v, ‖φ v‖ ∂μ := by
  have : IsBoundedSMul (F →L[ℝ] F) F := .of_norm_smul_le fun f v ↦ f.le_opNorm v
  simpa only [ContinuousLinearMap.smul_def] using
    h.norm_integral_smul_left_le_of_dist_le hn hxy hsr hfar hux hφ hφs h0

end TauCeti
