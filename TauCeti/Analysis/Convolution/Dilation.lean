/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convolution
public import TauCeti.MeasureTheory.Integral.Dilation

/-!
# Dilation covariance of convolution

For `L¹`-normalized dilations `φ_t x = t⁻ⁿ φ (t⁻¹ • x)` (`TauCeti.dilationKernel`) on a
finite-dimensional real normed space `E` of dimension `n = finrank ℝ E` equipped with an additive
Haar measure `μ`, convolution against any continuous `𝕜`-bilinear map `L : F₁ →L[𝕜] F₂ →L[𝕜] F₃`
satisfies the scaling identity

`(φ_t ⋆[L, μ] f_s) y = s⁻ⁿ • (φ_{t / s} ⋆[L, μ] f) (s⁻¹ • y)`

for every nonnegative scale `s ≥ 0` (`TauCeti.convolution_dilationKernel_dilationKernel`).

## Main declarations

* `TauCeti.convolution_dilationKernel_dilationKernel`: dilation covariance of convolution with
  `TauCeti.dilationKernel`.
-/

public section

open MeasureTheory Module ContinuousLinearMap
open scoped Convolution

namespace TauCeti

variable {E 𝕜 F₁ F₂ F₃ : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [Module ℝ F₁] [IsScalarTower ℝ 𝕜 F₁]
  [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] [Module ℝ F₂] [IsScalarTower ℝ 𝕜 F₂]
  [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] [NormedSpace 𝕜 F₃] [IsScalarTower ℝ 𝕜 F₃]

/-- **Dilation covariance of convolution.** For nonnegative scale `s ≥ 0`,
`(φ_t ⋆[L, μ] f_s) y = s⁻ⁿ • (φ_{t / s} ⋆[L, μ] f) (s⁻¹ • y)`. -/
theorem convolution_dilationKernel_dilationKernel (L : F₁ →L[𝕜] F₂ →L[𝕜] F₃)
    (φ : E → F₁) (f : E → F₂) {t s : ℝ} (hs : 0 ≤ s) (y : E) :
    (dilationKernel t φ ⋆[L, μ] dilationKernel s f) y =
      ((s ^ finrank ℝ E)⁻¹ : ℝ) •
        (dilationKernel (t / s) φ ⋆[L, μ] f) (s⁻¹ • y) := by
  rcases hs.eq_or_lt with rfl | hs
  · by_cases hn : finrank ℝ E = 0
    · have : Subsingleton E := Module.finrank_zero_iff.mp hn
      simp [convolution_def, dilationKernel_def, hn, Subsingleton.elim _ (0 : E)]
    · simp [convolution_def, dilationKernel_def, zero_pow hn]
  · simp only [convolution_def, dilationKernel_def]
    simp_rw [map_smul_of_tower, integral_smul]
    congr 1
    have hcomp := Measure.integral_comp_smul_of_nonneg (μ := μ)
      (fun z : E => ((t ^ finrank ℝ E)⁻¹ • L (φ (t⁻¹ • z))) (f (s⁻¹ • (y - z)))) s (hR := hs.le)
    rw [eq_inv_smul_iff₀ (pow_ne_zero _ hs.ne')] at hcomp
    rw [← hcomp, ← integral_smul]
    congr 1; ext w
    have hsub : s⁻¹ • (y - s • w) = s⁻¹ • y - w := by
      rw [smul_sub, inv_smul_smul₀ hs.ne']
    have hts : t⁻¹ • (s • w) = (t / s)⁻¹ • w := by
      rw [smul_smul, div_eq_mul_inv, mul_inv, inv_inv, mul_comm]
    have hpow : (s ^ finrank ℝ E : ℝ) * (t ^ finrank ℝ E)⁻¹ = ((t / s) ^ finrank ℝ E)⁻¹ := by
      rw [div_pow, inv_div, div_eq_mul_inv, mul_comm]
    simp only [ContinuousLinearMap.smul_apply]
    rw [hsub, hts, smul_smul, hpow]

end TauCeti
