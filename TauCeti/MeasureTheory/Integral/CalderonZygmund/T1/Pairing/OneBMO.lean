/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.CalderonZygmund.T1.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.BandLimited

/-!
# The condition `T1 ∈ BMO` on bounded functions

`TauCeti.HasPairingOneBMO` bounds the pairing `⟨T1, g⟩`, for `g` of integral zero with topological
support in a ball of radius `R`, by the `L²` norm of `g`. If `‖g‖ ≤ M`, the pairing is at most a
constant times `R ^ n * M`, where `n` is the dimension of the space
(`TauCeti.HasPairingOneBMO.norm_pairingOne_le`).
-/

public section

open MeasureTheory Metric Module
open scoped SchwartzMap

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ} {K : V → V → ℂ}
  {μ : Measure V} [μ.IsAddHaarMeasure] {A R M : ℝ} {x₀ : V} {η g : 𝓢(V, ℂ)}

/-- **The condition `T1 ∈ BMO` on bounded functions.** Let `T1 ∈ BMO` with constant `A`, let `g`
have integral zero and topological support in `ball x₀ R`, and let `‖g‖ ≤ M`. Then
`‖⟨T1, g⟩‖ ≤ |A| * √(μ (ball 0 1)) * (R ^ n * M)`, where `n = dim V`. The pairing is
`TauCeti.pairingOne` with a cutoff `η` of compact support that is `1` on `ball x₀ (2 * R)`. -/
theorem HasPairingOneBMO.norm_pairingOne_le (hT : HasPairingOneBMO B K μ A) (hR : 0 ≤ R)
    (hηc : HasCompactSupport η) (hη : ∀ y ∈ ball x₀ (2 * R), η y = 1)
    (hg : tsupport g ⊆ ball x₀ R) (hg0 : ∫ x, g x ∂μ = 0) (hM : ∀ x, ‖g x‖ ≤ M) :
    ‖pairingOne B K μ x₀ η g‖ ≤
      |A| * √(μ.real (ball (0 : V) 1)) * (R ^ finrank ℝ V * M) := by
  have h2 : (eLpNorm g 2 μ).toReal ≤ M * √(μ.real (ball (0 : V) 1)) * √R ^ finrank ℝ V := by
    have h := g.norm_toLp_two_le_of_support_subset_closedBall hR
      ((subset_tsupport g).trans (hg.trans ball_subset_closedBall)) hM μ
    rwa [SchwartzMap.norm_toLp, Real.rpow_div_two_eq_sqrt _ hR, Real.rpow_natCast] at h
  have hpow : √R ^ finrank ℝ V * √R ^ finrank ℝ V = R ^ finrank ℝ V := by
    rw [← mul_pow, Real.mul_self_sqrt hR]
  calc
    _ ≤ A * √R ^ finrank ℝ V * (eLpNorm g 2 μ).toReal :=
      hasPairingOneBMO_iff.1 hT hηc hη hg hg0
    _ ≤ |A| * √R ^ finrank ℝ V * (M * √(μ.real (ball (0 : V) 1)) * √R ^ finrank ℝ V) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity)) h2
        ENNReal.toReal_nonneg (by positivity)
    _ = _ := by
      rw [← hpow]
      ring

end TauCeti
