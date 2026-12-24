/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.Convolution
public import TauCeti.Analysis.Distribution.SchwartzSpace.Dilation

/-!
# Discrete Carleson embedding (statement only, the proof is in the folder t1-para-embedding)
-/

public section

open ContinuousLinearMap MeasureTheory Metric Module
open scoped ENNReal NNReal SchwartzMap

namespace SchwartzMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Discrete Carleson embedding. -/
theorem exists_tsum_lintegral_mul_enorm_convolution_sq_le {Φ : 𝓢(V, ℂ)}
    (hΦ : HasCompactSupport Φ) :
    ∃ C : ℝ≥0, ∀ {b : ℤ → V → ℂ} {A : ℝ≥0}, (∀ j, AEStronglyMeasurable (b j)) →
      (∀ (x₀ : V) (r : ℝ), 0 < r → ∀ s : Finset ℤ, (∀ j ∈ s, (2 : ℝ) ^ (-j) ≤ r) →
        ∑ j ∈ s, ∫⁻ x in ball x₀ r, ‖b j x‖ₑ ^ 2 ≤ A ^ 2 * ENNReal.ofReal (r ^ finrank ℝ V)) →
      ∀ f : 𝓢(V, ℂ), ∑' j : ℤ, ∫⁻ x, ‖b j x‖ₑ ^ 2 * ‖convolution (lsmul ℂ ℂ)
        (|((2 : ℝ) ^ j) ^ finrank ℝ V| • Φ.dilate (zpow_ne_zero j two_ne_zero)) f x‖ₑ ^ 2 ≤
          C * A ^ 2 * eLpNorm f 2 volume ^ 2 := by
  sorry

end SchwartzMap
