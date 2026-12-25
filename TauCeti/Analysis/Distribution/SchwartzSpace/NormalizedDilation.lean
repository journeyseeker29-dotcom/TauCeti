/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import TauCeti.Analysis.Distribution.SchwartzSpace.Dilation
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.MeasureTheory.Function.Lp.Dilation

/-!
# The normalized dilation of a Schwartz function

For a Schwartz function `f` on a real normed space `E` of dimension `n` and `c ≠ 0`, the normalized
dilate is `x ↦ |c ^ n| • f (c • x)`.

## Main results

* `SchwartzMap.integral_abs_pow_finrank_smul_dilate`: it has the same integral as `f`, for every
  additive Haar measure on `E`.
* `SchwartzMap.fourier_abs_pow_finrank_smul_dilate_apply`: if `E` is an inner product space, its
  Fourier transform is `y ↦ 𝓕 f (c⁻¹ • y)`.
* `SchwartzMap.exists_one_add_mul_norm_pow_mul_norm_abs_pow_finrank_smul_dilate_le`,
  `SchwartzMap.exists_norm_abs_pow_finrank_smul_dilate_sub_le`: its size `|c| ^ n` and its
  smoothness at the scale `|c|⁻¹`, with decay of every order and constants that do not depend on
  `c`.
* `SchwartzMap.integral_one_add_mul_norm_pow_mul_norm_abs_pow_finrank_smul_dilate`: the integral of
  `(1 + |c| * ‖x‖) ^ N` times its norm does not depend on `c`.
* `SchwartzMap.tsupport_compSubConstCLM_abs_pow_finrank_smul_dilate_subset`,
  `SchwartzMap.integral_compSubConstCLM_abs_pow_finrank_smul_dilate`,
  `SchwartzMap.eLpNorm_compSubConstCLM_abs_pow_finrank_smul_dilate`: the support, the integral and
  the `Lᵖ` seminorms of its translates.
-/

public section

open MeasureTheory Module
open scoped FourierTransform NNReal SchwartzMap

namespace SchwartzMap

/-- For `c ≠ 0`, the normalized dilate `x ↦ |c ^ dim E| • f (c • x)` has the same integral as `f`
for every additive Haar measure. -/
theorem integral_abs_pow_finrank_smul_dilate {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F]
    [NormedSpace ℝ F] {μ : Measure E} [μ.IsAddHaarMeasure] (f : 𝓢(E, F)) {c : ℝ} (hc : c ≠ 0) :
    ∫ x, (|c ^ finrank ℝ E| • f.dilate hc) x ∂μ = ∫ x, f x ∂μ := by
  simp only [smul_apply, dilate_apply]
  rw [integral_smul, Measure.integral_comp_smul μ f c, abs_inv,
    smul_inv_smul₀ (abs_ne_zero.2 (pow_ne_zero _ hc))]

/-- For `c ≠ 0`, the Fourier transform of the normalized dilate `x ↦ |c ^ dim E| • f (c • x)` is
`y ↦ 𝓕 f (c⁻¹ • y)`. -/
theorem fourier_abs_pow_finrank_smul_dilate_apply {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (f : 𝓢(E, F)) {c : ℝ} (hc : c ≠ 0) (y : E) :
    𝓕 (|c ^ finrank ℝ E| • f.dilate hc) y = 𝓕 f (c⁻¹ • y) := by
  rw [FourierTransform.fourier_smul, smul_apply, fourier_dilate_apply,
    smul_inv_smul₀ (abs_ne_zero.2 (pow_ne_zero _ hc))]

/-- The norm of the normalized dilate at `x`, weighted at the scale `|c|⁻¹`, is `|c ^ dim E|` times
that of `f` at `c • x`, weighted at the scale `1`. -/
private theorem one_add_mul_norm_pow_mul_norm_abs_pow_finrank_smul_dilate {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : 𝓢(E, F)) (N : ℕ) {c : ℝ} (hc : c ≠ 0) (x : E) :
    (1 + |c| * ‖x‖) ^ N * ‖(|c ^ finrank ℝ E| • f.dilate hc) x‖ =
      |c ^ finrank ℝ E| * ((1 + ‖c • x‖) ^ N * ‖f (c • x)‖) := by
  rw [smul_apply, dilate_apply, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs,
    mul_left_comm]

/-- **Size of the normalized dilates, with decay.** For every `N` there is a constant `S` such that
the normalized dilates `f_c x = |c ^ dim E| • f (c • x)` satisfy
`(1 + |c| * ‖x‖) ^ N * ‖f_c x‖ ≤ S * |c| ^ dim E` for all `c ≠ 0` and all `x`. -/
theorem exists_one_add_mul_norm_pow_mul_norm_abs_pow_finrank_smul_dilate_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : 𝓢(E, F)) (N : ℕ) :
    ∃ S : ℝ≥0, ∀ {c : ℝ} (hc : c ≠ 0) (x : E),
      (1 + |c| * ‖x‖) ^ N * ‖(|c ^ finrank ℝ E| • f.dilate hc) x‖ ≤ S * |c| ^ finrank ℝ E := by
  obtain ⟨S, hS⟩ : ∃ S : ℝ≥0, ∀ u, (1 + ‖u‖) ^ N * ‖iteratedFDeriv ℝ 0 f u‖ ≤ S :=
    ⟨_, fun u ↦ (one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (N, 0)) le_rfl le_rfl f u).trans
      (Real.le_coe_toNNReal _)⟩
  simp only [norm_iteratedFDeriv_zero] at hS
  refine ⟨S, fun {c} hc x ↦ ?_⟩
  rw [one_add_mul_norm_pow_mul_norm_abs_pow_finrank_smul_dilate, abs_pow]
  exact (mul_le_mul_of_nonneg_left (hS (c • x)) (by positivity)).trans_eq (mul_comm _ _)

/-- **Smoothness of the normalized dilates, with decay.** For every `N` there is a constant `S` such
that the normalized dilates `f_c x = |c ^ dim E| • f (c • x)` satisfy
`‖f_c x - f_c y‖ ≤ S * ‖x - y‖ * |c| ^ (dim E + 1) * (1 + |c| * r) ^ (-N)` for all `c ≠ 0` and all
`x`, `y`, if the segment from `x` to `y` has distance at least `r ≥ 0` from the origin. -/
theorem exists_norm_abs_pow_finrank_smul_dilate_sub_le {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (f : 𝓢(E, F)) (N : ℕ) :
    ∃ S : ℝ≥0, ∀ {c : ℝ} (hc : c ≠ 0) {x y : E} {r : ℝ}, 0 ≤ r →
      (∀ z ∈ segment ℝ x y, r ≤ ‖z‖) →
      ‖(|c ^ finrank ℝ E| • f.dilate hc) x - (|c ^ finrank ℝ E| • f.dilate hc) y‖ ≤
        S * ‖x - y‖ * |c| ^ (finrank ℝ E + 1) * ((1 + |c| * r) ^ N)⁻¹ := by
  obtain ⟨S, hS⟩ : ∃ S : ℝ≥0, ∀ u, (1 + ‖u‖) ^ N * ‖iteratedFDeriv ℝ 1 f u‖ ≤ S :=
    ⟨_, fun u ↦ (one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (N, 1)) le_rfl le_rfl f u).trans
      (Real.le_coe_toNNReal _)⟩
  simp only [norm_iteratedFDeriv_one] at hS
  refine ⟨S, fun {c} hc {x y r} hr h ↦ ?_⟩
  -- The derivative of `f` decays on the segment from `c • x` to `c • y`.
  have hd : ∀ q ∈ segment ℝ (c • x) (c • y), ‖fderiv ℝ f q‖ ≤ S * ((1 + |c| * r) ^ N)⁻¹ := by
    rintro _ ⟨a, b, ha, hb, hab, rfl⟩
    have hu := hS (c • (a • x + b • y))
    rw [norm_smul, Real.norm_eq_abs] at hu
    rw [show a • c • x + b • c • y = c • (a • x + b • y) by module, ← div_eq_mul_inv,
      le_div_iff₀' (by positivity)]
    refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ N)
      (norm_nonneg _)) hu
    gcongr
    exact h _ ⟨a, b, ha, hb, hab, rfl⟩
  have hf := (convex_segment (𝕜 := ℝ) (c • x) (c • y)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun q _ ↦ f.differentiableAt) hd (right_mem_segment ℝ _ _) (left_mem_segment ℝ _ _)
  rw [← smul_sub, norm_smul, Real.norm_eq_abs] at hf
  simp only [smul_apply, dilate_apply]
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_abs, abs_pow]
  refine (mul_le_mul_of_nonneg_left hf (by positivity)).trans_eq ?_
  ring

/-- For `c ≠ 0`, the norm of the normalized dilate `x ↦ |c ^ dim E| • f (c • x)` times
`(1 + |c| * ‖x‖) ^ N` is integrable for every additive Haar measure. -/
theorem integrable_one_add_mul_norm_pow_mul_norm_abs_pow_finrank_smul_dilate {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure E} [μ.IsAddHaarMeasure]
    (f : 𝓢(E, F)) (N : ℕ) {c : ℝ} (hc : c ≠ 0) :
    Integrable (fun x ↦ (1 + |c| * ‖x‖) ^ N * ‖(|c ^ finrank ℝ E| • f.dilate hc) x‖) μ := by
  have hi : Integrable (fun x ↦ (1 + ‖x‖) ^ N * ‖f x‖) μ := by
    refine (((f.integrable (μ := μ)).norm.add (f.integrable_pow_mul μ N)).const_mul
      (2 ^ (N - 1))).mono' ((((continuous_const.add continuous_norm).pow N).mul
        f.continuous.norm).aestronglyMeasurable) (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_right (add_pow_le zero_le_one (norm_nonneg x) N)
      (norm_nonneg (f x))).trans_eq ?_
    simp only [Pi.add_apply, one_pow]
    ring
  exact ((hi.comp_smul hc).const_mul |c ^ finrank ℝ E|).congr
    (.of_forall fun x ↦ (one_add_mul_norm_pow_mul_norm_abs_pow_finrank_smul_dilate f N hc x).symm)

/-- For `c ≠ 0`, the integral of `(1 + |c| * ‖x‖) ^ N` times the norm of the normalized dilate
`x ↦ |c ^ dim E| • f (c • x)` does not depend on `c`, for every additive Haar measure. -/
theorem integral_one_add_mul_norm_pow_mul_norm_abs_pow_finrank_smul_dilate {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure E} [μ.IsAddHaarMeasure]
    (f : 𝓢(E, F)) (N : ℕ) {c : ℝ} (hc : c ≠ 0) :
    ∫ x, (1 + |c| * ‖x‖) ^ N * ‖(|c ^ finrank ℝ E| • f.dilate hc) x‖ ∂μ =
      ∫ x, (1 + ‖x‖) ^ N * ‖f x‖ ∂μ := by
  simp only [one_add_mul_norm_pow_mul_norm_abs_pow_finrank_smul_dilate]
  rw [integral_const_mul, Measure.integral_comp_smul μ (fun x ↦ (1 + ‖x‖) ^ N * ‖f x‖) c,
    smul_eq_mul, abs_inv, mul_inv_cancel_left₀ (abs_ne_zero.2 (pow_ne_zero _ hc))]

/-! ### Translates of the normalized dilate -/

/-- If `f` has topological support in `ball 0 R` and `c > 0`, the translate
`u ↦ |c ^ dim E| • f (c • (u - x))` of the normalized dilate has topological support in
`ball x (c⁻¹ * R)`. -/
theorem tsupport_compSubConstCLM_abs_pow_finrank_smul_dilate_subset {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 F] {f : 𝓢(E, F)} {R : ℝ}
    (hf : tsupport f ⊆ Metric.ball 0 R) {c : ℝ} (hc : 0 < c) (x : E) :
    tsupport ((|c ^ finrank ℝ E| • f.dilate hc.ne').compSubConstCLM 𝕜 x) ⊆
      Metric.ball x (c⁻¹ * R) := fun u hu ↦ by
  have hs : Function.support ((|c ^ finrank ℝ E| • f.dilate hc.ne').compSubConstCLM 𝕜 x) ⊆
      Function.support fun y : E ↦ f (c • (y - x)) := fun y hy (h0 : f (c • (y - x)) = 0) ↦
    Function.mem_support.1 hy (by
      rw [compSubConstCLM_apply, smul_apply, dilate_apply, h0, smul_zero])
  have h := mem_ball_zero_iff.1 (hf (tsupport_comp_subset_preimage f
    (f := fun y : E ↦ c • (y - x)) (by fun_prop) (closure_mono hs hu)))
  rw [norm_smul, Real.norm_of_nonneg hc.le] at h
  rwa [mem_ball_iff_norm, lt_inv_mul_iff₀ hc]

/-- For `c ≠ 0`, the translate `u ↦ |c ^ dim E| • f (c • (u - x))` of the normalized dilate has the
same integral as `f` for every additive Haar measure. -/
theorem integral_compSubConstCLM_abs_pow_finrank_smul_dilate {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 F]
    {μ : Measure E} [μ.IsAddHaarMeasure] (f : 𝓢(E, F)) {c : ℝ} (hc : c ≠ 0) (x : E) :
    ∫ u, (|c ^ finrank ℝ E| • f.dilate hc).compSubConstCLM 𝕜 x u ∂μ = ∫ u, f u ∂μ := by
  simp only [compSubConstCLM_apply]
  rw [integral_sub_right_eq_self (⇑(|c ^ finrank ℝ E| • f.dilate hc)) x,
    integral_abs_pow_finrank_smul_dilate]

/-- For `c > 0`, the translate `u ↦ |c ^ n| • f (c • (u - x))` of the normalized dilate, where
`n = dim E`, has the `Lᵖ` seminorm `c ^ (n - n / p) * ‖f‖_p` for every additive Haar measure. -/
theorem eLpNorm_compSubConstCLM_abs_pow_finrank_smul_dilate {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 F]
    {μ : Measure E} [μ.IsAddHaarMeasure] (f : 𝓢(E, F)) {c : ℝ} (hc : 0 < c) (x : E)
    (p : ENNReal) :
    eLpNorm ((|c ^ finrank ℝ E| • f.dilate hc.ne').compSubConstCLM 𝕜 x) p μ =
      ENNReal.ofReal (c ^ ((finrank ℝ E : ℝ) - finrank ℝ E / p.toReal)) * eLpNorm f p μ := by
  have hpow (a : ℝ) : c⁻¹ ^ (-a) = c ^ a := by
    rw [Real.inv_rpow hc.le, ← Real.rpow_neg hc.le, neg_neg]
  have he : ⇑((|c ^ finrank ℝ E| • f.dilate hc.ne').compSubConstCLM 𝕜 x) =
      fun u ↦ ((1 : ℝ) * c⁻¹ ^ (-(finrank ℝ E : ℝ))) • f (c⁻¹⁻¹ • (u - x)) := by
    ext u
    simp only [compSubConstCLM_apply, smul_apply, dilate_apply]
    rw [hpow, inv_inv, one_mul, Real.rpow_natCast, abs_of_pos (pow_pos hc _)]
  have hexp : -(finrank ℝ E : ℝ) + finrank ℝ E / p.toReal =
      -((finrank ℝ E : ℝ) - finrank ℝ E / p.toReal) := by ring
  rw [he, Measure.eLpNorm_smul_comp_inv_smul_sub (μ := μ) f zero_le_one (inv_pos.2 hc), one_mul,
    hexp, hpow]

end SchwartzMap
