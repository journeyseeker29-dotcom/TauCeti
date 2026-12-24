/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.SchwartzSpace.DyadicWavelet
public import TauCeti.MeasureTheory.Integral.CalderonZygmund.T1.AlmostOrthogonality

/-! # Use test -/

public section

open MeasureTheory Metric Module SchwartzMap
open scoped NNReal ENNReal

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ} {K : V → V → ℂ} {C : ℝ≥0}
  {δ : ℝ}

/-- The entries against the dyadic wavelets, in the form of the hypothesis of the scale sum. -/
theorem use_dyadicWavelet (hB : HasOffDiagKernel B K volume)
    (hK : IsStandardKernel K (finrank ℝ V) C δ) (j k : ℤ) (x y : V)
    (hxy : 4 * (2 : ℝ) ^ (-min j k) ≤ ‖x - y‖) :
    ‖B (((2 : ℝ) ^ k) ^ finrank ℝ V •
          ((dyadicWavelet V).dilate (zpow_ne_zero k two_ne_zero)).compSubConstCLM ℝ y)
        (((2 : ℝ) ^ j) ^ finrank ℝ V •
          ((dyadicWavelet V).dilate (zpow_ne_zero j two_ne_zero)).compSubConstCLM ℝ x)‖ₑ ≤
      ENNReal.ofReal ((5 / 3 : ℝ) ^ ((finrank ℝ V : ℝ) + δ) * C *
        ((∫ u, ‖dyadicWavelet V u‖) * ∫ u, ‖dyadicWavelet V u‖) *
        ((2 : ℝ) ^ (-δ)) ^ (j - k).natAbs *
        (((2 : ℝ) ^ (-min j k)) ^ δ /
          ((2 : ℝ) ^ (-min j k) + ‖x - y‖) ^ ((finrank ℝ V : ℝ) + δ))) := by
  rw [← ofReal_norm]
  have hδ := hK.exponent_pos
  exact ENNReal.ofReal_le_ofReal <| hB.norm_apply_dilate_le hK (by positivity)
    tsupport_dyadicWavelet_subset_closedBall tsupport_dyadicWavelet_subset_closedBall
    ((le_total j k).imp (⟨·, integral_dyadicWavelet⟩) (⟨·, integral_dyadicWavelet⟩)) hxy

end TauCeti
