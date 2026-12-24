/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.Convolution
public import TauCeti.Analysis.Distribution.SchwartzSpace.Dilation

/-! Foundation stub. -/

set_option warningAsError false

public section

open ContinuousLinearMap MeasureTheory Metric Module
open scoped Convolution ENNReal NNReal SchwartzMap

namespace SchwartzMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **The `L²` bound of a dyadic paraproduct.** Let `Φ` be a Schwartz function of compact support
and `θ` a Schwartz function with `∫ θ = 0` on a real inner product space `V` of dimension `n`. There
is a constant `C` with the following property. Let the almost everywhere strongly measurable
functions `b j`, `j ∈ ℤ`, satisfy the Carleson condition
`∑ j ∈ s, ∫_(ball x₀ r) |b j| ^ 2 ≤ A² r ^ n` for every ball of radius `r > 0` and every finite set
`s` of integers `j` with `2 ^ (-j) ≤ r`. Then there is a bilinear form `P` on the Schwartz functions
such that `∑ j, ∫ b j (Φ_j ⋆ f) (θ_j ⋆ g)` converges to `P f g` and `|P f g| ≤ C A ‖f‖₂ ‖g‖₂`, where
`φ_j x = |(2 ^ j) ^ n| φ (2 ^ j x)`. -/
theorem exists_linearMap_hasSum_paraproduct_and_norm_le {Φ θ : 𝓢(V, ℂ)}
    (hΦ : HasCompactSupport Φ) (hθ : ∫ x, θ x = 0) :
    ∃ C : ℝ≥0, ∀ {b : ℤ → V → ℂ} {A : ℝ≥0}, (∀ j, AEStronglyMeasurable (b j)) →
      (∀ (x₀ : V) (r : ℝ), 0 < r → ∀ s : Finset ℤ, (∀ j ∈ s, (2 : ℝ) ^ (-j) ≤ r) →
        ∑ j ∈ s, ∫⁻ x in ball x₀ r, ‖b j x‖ₑ ^ 2 ≤ A ^ 2 * ENNReal.ofReal (r ^ finrank ℝ V)) →
      ∃ P : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ,
        (∀ f g, HasSum (fun j : ℤ ↦ ∫ x, b j x *
          convolution (lsmul ℂ ℂ)
            (|((2 : ℝ) ^ j) ^ finrank ℝ V| • Φ.dilate (zpow_ne_zero j two_ne_zero)) f x *
          convolution (lsmul ℂ ℂ)
            (|((2 : ℝ) ^ j) ^ finrank ℝ V| • θ.dilate (zpow_ne_zero j two_ne_zero)) g x)
          (P f g)) ∧
        ∀ f g, ‖P f g‖ ≤ C * A * (eLpNorm f 2 volume).toReal * (eLpNorm g 2 volume).toReal := by
  sorry

end SchwartzMap
