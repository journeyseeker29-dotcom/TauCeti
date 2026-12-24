/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.Convolution
public import TauCeti.Analysis.Distribution.SchwartzSpace.Dilation
public import TauCeti.MeasureTheory.Integral.CalderonZygmund.T1.Basic

/-! Foundation stub. -/

public section

open ContinuousLinearMap MeasureTheory Metric Module SchwartzMap
open scoped NNReal Pointwise

namespace TauCeti

section Kernel

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **The kernel of a dyadic paraproduct is a standard kernel.** Let `Φ` and `θ` be Schwartz
functions of compact support on a real normed space `V` of finite dimension `n`, and let `μ` be an
additive Haar measure. There is `C` such that, for all `A ≥ 0` and all a.e. strongly measurable
functions `b j`, `j ∈ ℤ`, with `‖b j x‖ ≤ A` for almost every `x`, the kernel
`∑ j, ∫ x, b j x * Φ_j (x - y) * θ_j (x - z)` of the variables `z` and `y`, where
`g_j x = |(2 ^ j) ^ n| * g (2 ^ j x)`, is standard of growth exponent `n`, with constant `C * A` and
smoothness exponent `1`. -/
theorem _root_.HasCompactSupport.exists_isStandardKernel_tsum_integral_mul_dilate {Φ θ : 𝓢(V, ℂ)}
    (hΦ : HasCompactSupport Φ) (hθ : HasCompactSupport θ) (μ : Measure V) [μ.IsAddHaarMeasure] :
    ∃ C : ℝ≥0, ∀ {b : ℤ → V → ℂ} {A : ℝ≥0}, (∀ j, AEStronglyMeasurable (b j) μ) →
      (∀ j, ∀ᵐ x ∂μ, ‖b j x‖ ≤ A) →
      letI Q (j : ℤ) (h : 𝓢(V, ℂ)) : 𝓢(V, ℂ) :=
        |((2 : ℝ) ^ j) ^ finrank ℝ V| • h.dilate (zpow_ne_zero j two_ne_zero)
      IsStandardKernel (fun z y ↦ ∑' j, ∫ x, b j x * Q j Φ (x - y) * Q j θ (x - z) ∂μ)
        (finrank ℝ V) (C * A) 1 := by
  sorry

end Kernel

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **The kernel of a dyadic paraproduct.** Let `Φ` and `θ` be Schwartz functions of compact support
on a real inner product space `V` of finite dimension `n`, and let
`g_j x = |(2 ^ j) ^ n| * g (2 ^ j x)`.
Let the functions `b j`, `j ∈ ℤ`, be a.e. strongly measurable with `‖b j x‖ ≤ A` for almost every
`x`, and let the bilinear form `P` satisfy
`P f g = ∑ j, ∫ x, b j x * (Φ_j ⋆ f) x * (θ_j ⋆ g) x` for all Schwartz functions `f` and `g`, with
a convergent sum. Then `P` has the off-diagonal kernel
`(z, y) ↦ ∑ j, ∫ x, b j x * Φ_j (x - y) * θ_j (x - z)`. -/
theorem _root_.HasCompactSupport.hasOffDiagKernel_of_hasSum_integral_mul_convolution
    {Φ θ : 𝓢(V, ℂ)} (hΦ : HasCompactSupport Φ) (hθ : HasCompactSupport θ) {b : ℤ → V → ℂ}
    {A : ℝ≥0} {P : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ} (hbm : ∀ j, AEStronglyMeasurable (b j))
    (hb : ∀ j, ∀ᵐ x, ‖b j x‖ ≤ A) :
    letI Q (j : ℤ) (h : 𝓢(V, ℂ)) : 𝓢(V, ℂ) :=
      |((2 : ℝ) ^ j) ^ finrank ℝ V| • h.dilate (zpow_ne_zero j two_ne_zero)
    (∀ f g, HasSum (fun j ↦ ∫ x, b j x * SchwartzMap.convolution (lsmul ℂ ℂ) (Q j Φ) f x *
      SchwartzMap.convolution (lsmul ℂ ℂ) (Q j θ) g x) (P f g)) →
    HasOffDiagKernel P (fun z y ↦ ∑' j, ∫ x, b j x * Q j Φ (x - y) * Q j θ (x - z)) volume := by
  sorry

end TauCeti
