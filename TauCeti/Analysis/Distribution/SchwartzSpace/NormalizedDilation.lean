/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import TauCeti.Analysis.Distribution.SchwartzSpace.Dilation
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.MeasureTheory.Integral.Dilation

/-!
# The normalized dilation of a Schwartz function

For a Schwartz function `f` on a real normed space `E` of dimension `n` and `c ≠ 0`, the normalized
dilate is `x ↦ |c ^ n| • f (c • x)`.

## Main results

* `SchwartzMap.integral_abs_smul_dilate`: it has the same integral as `f`, for every additive Haar
  measure on `E`.
* `SchwartzMap.integral_norm_abs_smul_dilate`: it has the same `L¹` norm as `f`.
* `SchwartzMap.integral_compSubConstCLM_abs_smul_dilate`,
  `SchwartzMap.integral_norm_compSubConstCLM_abs_smul_dilate`: the integral and the `L¹` norm of its
  translates.
* `SchwartzMap.tsupport_compSubConstCLM_abs_smul_dilate_subset`: if `f` has its topological support
  in `closedBall 0 r`, the translate by `a` has it in `closedBall a (|c|⁻¹ * r)`.
* `SchwartzMap.fourier_abs_smul_dilate_apply`: if `E` is an inner product space, its Fourier
  transform is `y ↦ 𝓕 f (c⁻¹ • y)`.
-/

public section

open MeasureTheory Metric Module
open scoped FourierTransform SchwartzMap

namespace SchwartzMap

/-- For `c ≠ 0`, the normalized dilate `x ↦ |c ^ dim E| • f (c • x)` has the same integral as `f`
for every additive Haar measure. -/
theorem integral_abs_smul_dilate {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {μ : Measure E} [μ.IsAddHaarMeasure] (f : 𝓢(E, F)) {c : ℝ} (hc : c ≠ 0) :
    ∫ x, (|c ^ finrank ℝ E| • f.dilate hc) x ∂μ = ∫ x, f x ∂μ := by
  simp only [smul_apply, dilate_apply]
  rw [integral_smul, Measure.integral_comp_smul μ f c, abs_inv,
    smul_inv_smul₀ (abs_ne_zero.2 (pow_ne_zero _ hc))]

/-- For `c ≠ 0`, the normalized dilate `x ↦ |c ^ dim E| • f (c • x)` has the same `L¹` norm as `f`
for every additive Haar measure. -/
theorem integral_norm_abs_smul_dilate {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {μ : Measure E} [μ.IsAddHaarMeasure] (f : 𝓢(E, F)) {c : ℝ} (hc : c ≠ 0) :
    ∫ x, ‖(|c ^ finrank ℝ E| • f.dilate hc) x‖ ∂μ = ∫ x, ‖f x‖ ∂μ := by
  simpa only [_root_.smul_apply, dilate_apply, norm_smul, Real.norm_eq_abs, abs_abs, inv_pow,
    inv_inv] using
    TauCeti.integral_norm_inv_pow_finrank_smul_comp_inv_smul (μ := μ) f (inv_ne_zero hc)

/-- For `c ≠ 0`, every translate of the normalized dilate `x ↦ |c ^ dim E| • f (c • x)` has the same
integral as `f` for every additive Haar measure. -/
theorem integral_compSubConstCLM_abs_smul_dilate {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] {μ : Measure E}
    [μ.IsAddHaarMeasure] (f : 𝓢(E, F)) {c : ℝ} (hc : c ≠ 0) (a : E) :
    ∫ x, (|c ^ finrank ℝ E| • f.dilate hc).compSubConstCLM 𝕜 a x ∂μ = ∫ x, f x ∂μ := by
  simp only [compSubConstCLM_apply]
  exact (integral_sub_right_eq_self (⇑(|c ^ finrank ℝ E| • f.dilate hc)) a).trans
    (f.integral_abs_smul_dilate hc)

/-- For `c ≠ 0`, every translate of the normalized dilate `x ↦ |c ^ dim E| • f (c • x)` has the same
`L¹` norm as `f` for every additive Haar measure. -/
theorem integral_norm_compSubConstCLM_abs_smul_dilate {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] {μ : Measure E}
    [μ.IsAddHaarMeasure] (f : 𝓢(E, F)) {c : ℝ} (hc : c ≠ 0) (a : E) :
    ∫ x, ‖(|c ^ finrank ℝ E| • f.dilate hc).compSubConstCLM 𝕜 a x‖ ∂μ = ∫ x, ‖f x‖ ∂μ := by
  simp only [compSubConstCLM_apply]
  exact (integral_sub_right_eq_self (fun x ↦ ‖(|c ^ finrank ℝ E| • f.dilate hc) x‖) a).trans
    (f.integral_norm_abs_smul_dilate hc)

/-- If the topological support of `f` lies in `closedBall 0 r` and `c ≠ 0`, that of the translate by
`a` of the normalized dilate `x ↦ |c ^ dim E| • f (c • x)` lies in `closedBall a (|c|⁻¹ * r)`. -/
theorem tsupport_compSubConstCLM_abs_smul_dilate_subset {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedSpace 𝕜 F] {f : 𝓢(E, F)} {r : ℝ} (hf : tsupport f ⊆ closedBall 0 r) {c : ℝ}
    (hc : c ≠ 0) (a : E) :
    tsupport ((|c ^ finrank ℝ E| • f.dilate hc).compSubConstCLM 𝕜 a) ⊆
      closedBall a (|c|⁻¹ * r) := by
  have he : ⇑((|c ^ finrank ℝ E| • f.dilate hc).compSubConstCLM 𝕜 a) =
      fun x ↦ |c ^ finrank ℝ E| • f (c • (x - a)) :=
    funext fun x ↦ by simp only [compSubConstCLM_apply, _root_.smul_apply, dilate_apply]
  rw [he]
  refine (tsupport_smul_subset_right (fun _ ↦ |c ^ finrank ℝ E|) _).trans fun x hx ↦ ?_
  have hx' : c • (x - a) ∈ closedBall (0 : E) r :=
    hf (tsupport_comp_subset_preimage f (f := fun x ↦ c • (x - a)) (by fun_prop) hx)
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs] at hx'
  rwa [mem_closedBall_iff_norm, inv_mul_eq_div, le_div_iff₀' (abs_pos.2 hc)]

/-- For `c ≠ 0`, the Fourier transform of the normalized dilate `x ↦ |c ^ dim E| • f (c • x)` is
`y ↦ 𝓕 f (c⁻¹ • y)`. -/
theorem fourier_abs_smul_dilate_apply {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (f : 𝓢(E, F)) {c : ℝ} (hc : c ≠ 0) (y : E) :
    𝓕 (|c ^ finrank ℝ E| • f.dilate hc) y = 𝓕 f (c⁻¹ • y) := by
  rw [FourierTransform.fourier_smul, smul_apply, fourier_dilate_apply,
    smul_inv_smul₀ (abs_ne_zero.2 (pow_ne_zero _ hc))]

end SchwartzMap
