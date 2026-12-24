/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.CalderonZygmund.StandardKernel
import TauCeti.Topology.Instances.RealVectorSpace

/-!
# Almost orthogonality for standard kernels: far pairs

This file bounds a standard kernel `K` tested against a function `φ` of integral zero. Let `K` have
values in a normed ring, growth exponent `n`, constant `C` and smoothness exponent `δ`, with
`0 ≤ n + δ`, on a pseudometric space with a measure. Let `φ` be integrable, vanish almost everywhere
off `closedBall y s`, and satisfy `∫ φ = 0`. Let `s ≤ r`, `0 < dist x y` and `4 * r ≤ dist x y`,
and put `A = (5 / 3) ^ (n + δ) * C * s ^ δ / (r + dist x y) ^ (n + δ)`.

* `TauCeti.IsStandardKernel.norm_integral_smul_le_of_dist_le`: `‖∫ v, K u v • φ v‖ ≤ A * ‖φ‖₁` for
  every `u` with `dist u x ≤ r`, where `φ` has values in a real normed space on which the ring acts
  boundedly.
* `TauCeti.IsStandardKernel.norm_integral_smul_left_le_of_dist_le`: the same bound for
  `∫ v, K v u • φ v`.
* `TauCeti.IsStandardKernel.norm_integral_integral_mul_mul_le_of_dist_le`: if `K`, `φ` and `ψ` have
  values in a normed real algebra and `ψ` is integrable and vanishes almost everywhere off
  `closedBall x r`, then `‖∫ u, ∫ v, K u v * φ v * ψ u‖ ≤ A * ‖φ‖₁ * ‖ψ‖₁`.
* `TauCeti.IsStandardKernel.norm_integral_integral_mul_mul_left_le_of_dist_le`: the same bound for
  `∫ u, ∫ v, K v u * φ v * ψ u`, where `φ` is integrated against the first variable of `K`.

Since `∫ φ = 0`, the kernel `K u v` may be replaced by `K u v - K u y`, and the smoothness of `K`
gives the factor `s ^ δ`. For `s = 2 ^ (-k)`, `r = 2 ^ (-j)` and `j ≤ k`, it is the decay
`2 ^ (-(k - j) * δ)` in the difference of the scales, relative to `r ^ δ`, from which the
almost-orthogonality estimates in the proof of the `T(1)` theorem start.

## References

* G. David, J.-L. Journé, *A boundedness criterion for generalized Calderón–Zygmund operators*,
  Ann. of Math. 120 (1984), 371–397.
-/

public section

open MeasureTheory Metric
open scoped NNReal

namespace TauCeti.IsStandardKernel

variable {X 𝕜 E : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ ν : Measure X}
  [NormedRing 𝕜] {K : X → X → 𝕜} {n δ r s : ℝ} {C : ℝ≥0} {x y : X}

section SMul

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
  {u : X} {φ : X → E}

/-- **Far decay against a function of integral zero.** Let `K` be a standard kernel with values in
a normed ring and `0 ≤ n + δ`, and let `s ≤ r`, `0 < dist x y` and `4 * r ≤ dist x y`. Let `φ` have
values in a real normed space on which the ring acts boundedly, be integrable, vanish almost
everywhere off `closedBall y s`, and have integral zero. Then, for `dist u x ≤ r`,
`‖∫ v, K u v • φ v‖ ≤ (5 / 3) ^ (n + δ) * C * s ^ δ / (r + dist x y) ^ (n + δ) * ∫ v, ‖φ v‖`. -/
theorem norm_integral_smul_le_of_dist_le (h : IsStandardKernel K n C δ) (hn : 0 ≤ n + δ)
    (hxy : 0 < dist x y) (hsr : s ≤ r) (hfar : 4 * r ≤ dist x y) (hux : dist u x ≤ r)
    (hφ : Integrable φ μ) (hsupp : ∀ᵐ v ∂μ, v ∉ closedBall y s → φ v = 0)
    (hmean : ∫ v, φ v ∂μ = 0) :
    ‖∫ v, K u v • φ v ∂μ‖ ≤
      (5 / 3 : ℝ) ^ (n + δ) * C * s ^ δ / (r + dist x y) ^ (n + δ) * ∫ v, ‖φ v‖ ∂μ := by
  have hle : ∀ᵐ v ∂μ, ‖K u v • φ v - K u y • φ v‖ ≤
      (5 / 3 : ℝ) ^ (n + δ) * C * s ^ δ / (r + dist x y) ^ (n + δ) * ‖φ v‖ := by
    filter_upwards [hsupp] with v hv
    by_cases hvy : v ∈ closedBall y s
    · rw [← sub_smul]
      refine (norm_smul_le _ _).trans ?_
      gcongr
      exact h.norm_sub_le_of_dist_le hn hxy hsr hfar hux (mem_closedBall.1 hvy)
    · simp [hv hvy]
  rw [← integral_const_mul]
  by_cases hint : Integrable (fun v ↦ K u v • φ v) μ
  · -- A bounded additive action on a real normed space is automatically real linear.
    have := ContinuousConstSMul.smulCommClass_real 𝕜 E
    have := SMulCommClass.symm 𝕜 ℝ E
    have hzero : ∫ v, K u y • φ v ∂μ = 0 := by rw [hφ.integral_smul, hmean, smul_zero]
    calc ‖∫ v, K u v • φ v ∂μ‖ = ‖∫ v, (K u v • φ v - K u y • φ v) ∂μ‖ := by
          rw [integral_sub hint (hφ.fun_smul (K u y)), hzero, sub_zero]
      _ ≤ _ := norm_integral_le_of_norm_le (hφ.norm.const_mul _) hle
  · rw [integral_undef hint, norm_zero]
    exact integral_nonneg_of_ae (hle.mono fun v hv ↦ (norm_nonneg _).trans hv)

/-- First-variable counterpart of `norm_integral_smul_le_of_dist_le`: under the same hypotheses,
`‖∫ v, K v u • φ v‖ ≤ (5 / 3) ^ (n + δ) * C * s ^ δ / (r + dist x y) ^ (n + δ) * ∫ v, ‖φ v‖`. -/
theorem norm_integral_smul_left_le_of_dist_le (h : IsStandardKernel K n C δ) (hn : 0 ≤ n + δ)
    (hxy : 0 < dist x y) (hsr : s ≤ r) (hfar : 4 * r ≤ dist x y) (hux : dist u x ≤ r)
    (hφ : Integrable φ μ) (hsupp : ∀ᵐ v ∂μ, v ∉ closedBall y s → φ v = 0)
    (hmean : ∫ v, φ v ∂μ = 0) :
    ‖∫ v, K v u • φ v ∂μ‖ ≤
      (5 / 3 : ℝ) ^ (n + δ) * C * s ^ δ / (r + dist x y) ^ (n + δ) * ∫ v, ‖φ v‖ ∂μ :=
  h.swap.norm_integral_smul_le_of_dist_le hn hxy hsr hfar hux hφ hsupp hmean

end SMul

/-- **Almost orthogonality of far pairs.** Let `K` be a standard kernel with values in a normed real
algebra and `0 ≤ n + δ`, and let `s ≤ r`, `0 < dist x y` and `4 * r ≤ dist x y`. Let `φ` and `ψ`
have values in the same algebra and be integrable, let `φ` vanish almost everywhere off
`closedBall y s` and have integral zero, and let `ψ` vanish almost everywhere off `closedBall x r`.
Then `‖∫ u, ∫ v, K u v * φ v * ψ u‖` is at most
`(5 / 3) ^ (n + δ) * C * s ^ δ / (r + dist x y) ^ (n + δ) * (∫ v, ‖φ v‖) * ∫ u, ‖ψ u‖`. -/
theorem norm_integral_integral_mul_mul_le_of_dist_le [NormedAlgebra ℝ 𝕜]
    (h : IsStandardKernel K n C δ) (hn : 0 ≤ n + δ) (hxy : 0 < dist x y) (hsr : s ≤ r)
    (hfar : 4 * r ≤ dist x y) {φ ψ : X → 𝕜} (hφ : Integrable φ μ)
    (hφs : ∀ᵐ v ∂μ, v ∉ closedBall y s → φ v = 0) (hmean : ∫ v, φ v ∂μ = 0)
    (hψ : Integrable ψ ν) (hψs : ∀ᵐ u ∂ν, u ∉ closedBall x r → ψ u = 0) :
    ‖∫ u, ∫ v, K u v * φ v * ψ u ∂μ ∂ν‖ ≤
      (5 / 3 : ℝ) ^ (n + δ) * C * s ^ δ / (r + dist x y) ^ (n + δ) * (∫ v, ‖φ v‖ ∂μ) *
        ∫ u, ‖ψ u‖ ∂ν := by
  obtain hs | hs := lt_or_ge s 0
  · -- The ball `closedBall y s` is empty, so `φ` vanishes almost everywhere.
    have hφ0 : ∀ᵐ v ∂μ, φ v = 0 := hφs.mono fun v hv ↦ hv (by simp [closedBall_eq_empty.2 hs])
    have hK0 (u : X) : ∫ v, K u v * φ v * ψ u ∂μ = 0 :=
      integral_eq_zero_of_ae (hφ0.mono fun v hv ↦ by simp [hv])
    simp only [hK0, integral_zero, norm_zero]
    rw [integral_eq_zero_of_ae (hφ0.mono fun v hv ↦ by simp [hv]), mul_zero, zero_mul]
  have hr : 0 ≤ r := hs.trans hsr
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hψ.norm.const_mul _) ?_
  filter_upwards [hψs] with u hu
  by_cases hux : u ∈ closedBall x r
  · -- `v ↦ φ v * ψ u` is integrable, vanishes where `φ` does, and has integral zero.
    have hmean' : ∫ v, φ v * ψ u ∂μ = 0 := by
      rw [integral_mul_const_of_integrable hφ, hmean, zero_mul]
    have hle := h.norm_integral_smul_le_of_dist_le hn hxy hsr hfar (mem_closedBall.1 hux)
      (hφ.mul_const (ψ u)) (hφs.mono fun v hv hvy ↦ by rw [hv hvy, zero_mul]) hmean'
    simp only [smul_eq_mul, ← mul_assoc] at hle
    refine hle.trans ?_
    rw [mul_assoc _ (∫ v, ‖φ v‖ ∂μ), ← integral_mul_const]
    exact mul_le_mul_of_nonneg_left (integral_mono (hφ.mul_const _).norm (hφ.norm.mul_const _)
      fun v ↦ norm_mul_le _ _) (by positivity)
  · simp [hu hux]

/-- First-variable counterpart of `norm_integral_integral_mul_mul_le_of_dist_le`: under the same
hypotheses, `‖∫ u, ∫ v, K v u * φ v * ψ u‖` is at most
`(5 / 3) ^ (n + δ) * C * s ^ δ / (r + dist x y) ^ (n + δ) * (∫ v, ‖φ v‖) * ∫ u, ‖ψ u‖`. The function
`φ` of integral zero is integrated first, against the first variable of `K`. -/
theorem norm_integral_integral_mul_mul_left_le_of_dist_le [NormedAlgebra ℝ 𝕜]
    (h : IsStandardKernel K n C δ) (hn : 0 ≤ n + δ) (hxy : 0 < dist x y) (hsr : s ≤ r)
    (hfar : 4 * r ≤ dist x y) {φ ψ : X → 𝕜} (hφ : Integrable φ μ)
    (hφs : ∀ᵐ v ∂μ, v ∉ closedBall y s → φ v = 0) (hmean : ∫ v, φ v ∂μ = 0)
    (hψ : Integrable ψ ν) (hψs : ∀ᵐ u ∂ν, u ∉ closedBall x r → ψ u = 0) :
    ‖∫ u, ∫ v, K v u * φ v * ψ u ∂μ ∂ν‖ ≤
      (5 / 3 : ℝ) ^ (n + δ) * C * s ^ δ / (r + dist x y) ^ (n + δ) * (∫ v, ‖φ v‖ ∂μ) *
        ∫ u, ‖ψ u‖ ∂ν :=
  h.swap.norm_integral_integral_mul_mul_le_of_dist_le hn hxy hsr hfar hφ hφs hmean hψ hψs

end TauCeti.IsStandardKernel
