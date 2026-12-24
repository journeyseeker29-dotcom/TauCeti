/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.SchwartzSpace.Dilation
public import TauCeti.Analysis.Distribution.TemperedDistribution.Regularization

/-! Foundation stub. -/

set_option warningAsError false

public section

open ContinuousLinearMap Function MeasureTheory Metric Module
open scoped ComplexConjugate ContDiff FourierTransform NNReal SchwartzMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace TauCeti

end TauCeti

namespace TemperedDistribution

end TemperedDistribution

namespace SchwartzMap

/-- **The local square function bound for dyadic dilates.** Let `ψ` be a Schwartz function on a
space `E` of dimension `n`, of integral zero and supported in the closed unit ball, and let
`ψ_j x = |(2 ^ j) ^ n| ψ (2 ^ j x)`. There is a constant `C`, depending only on `ψ`, such that for
every tempered distribution `u` with `‖u g‖ ≤ A √r ^ n ‖g‖₂` for all Schwartz functions `g` of
integral zero with topological support in `ball x₀ (3 r)`, `r > 0`,
`∑ j ∈ s, ∫_{ball x₀ r} ‖u (ψ_j (· - x))‖ ^ 2 dx ≤ C A ^ 2 r ^ n` for every finite set `s` of
integers `j` with `2 ^ (-j) ≤ r`. -/
theorem exists_sum_setIntegral_norm_apply_dilate_two_zpow_sq_le (ψ : 𝓢(E, ℂ))
    (hψs : support ψ ⊆ closedBall 0 1) (hψ : ∫ x, ψ x = 0) :
    ∃ C : ℝ≥0, ∀ {u : 𝓢'(E, ℂ)} {A : ℝ} {x₀ : E} {r : ℝ}, 0 < r →
      (∀ g : 𝓢(E, ℂ), tsupport g ⊆ ball x₀ (3 * r) → ∫ x, g x = 0 →
        ‖u g‖ ≤ A * √r ^ finrank ℝ E * (eLpNorm g 2).toReal) →
      ∀ s : Finset ℤ, (∀ j ∈ s, (2 : ℝ) ^ (-j) ≤ r) →
        ∑ j ∈ s, ∫ x in ball x₀ r, ‖u ((|((2 : ℝ) ^ j) ^ finrank ℝ E| •
          ψ.dilate (zpow_ne_zero j two_ne_zero)).compSubConstCLM ℂ x)‖ ^ 2 ≤
            C * A ^ 2 * r ^ finrank ℝ E := by
  sorry

end SchwartzMap
