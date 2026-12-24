/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Carleson.AreaFunctional.Basic

/-!
# A localized bound for the area functional

A localized bound for the area functional `A(F)`
(`MeasureTheory.Measure.areaFunctional`).

## Main results

In the namespace `MeasureTheory.Measure`:

* `setLIntegral_enorm_sq_le_mul_setLIntegral_areaFunctional_sq`: if `μ` is finite on balls and
  `μ (B(p.1, p.2)) ≤ c * μ (B(p.1, p.2) ∩ E')` for every `p ∈ S` with `0 < p.2`, then
  `∫⁻ p ∈ S, ‖F p‖ₑ² dμ dt / t ≤ c * ∫⁻ x ∈ E', A(F)(x)² ∂μ`, for measurable `S` and `‖F ·‖ₑ`
  a.e. measurable for `dμ dt / t`, when `X` is second countable with measurable open sets.

## References

* R. R. Coifman, Y. Meyer, E. M. Stein, *Some new function spaces and their applications to
  harmonic analysis*, J. Funct. Anal. **62** (1985), 304–335.

-/

public section

open MeasureTheory Metric Set TauCeti.Carleson
open scoped ENNReal

namespace MeasureTheory.Measure

variable {X E : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [ENorm E] {μ : Measure X}

variable [OpensMeasurableSpace X] [SecondCountableTopology X]

/-- **Localized bound for the area functional.** Let `X` be second countable with measurable open
sets and let `μ` be finite on balls. If `‖F ·‖ₑ` is a.e. measurable for `dμ dt / t`, `S` is
measurable, and
`μ (B(p.1, p.2)) ≤ c * μ (B(p.1, p.2) ∩ E')` for every `p ∈ S` with `0 < p.2`, then
`∫⁻ p ∈ S, ‖F p‖ₑ² dμ dt / t ≤ c * ∫⁻ x ∈ E', A(F)(x)² ∂μ`. -/
theorem setLIntegral_enorm_sq_le_mul_setLIntegral_areaFunctional_sq
    (hfin : ∀ (x : X) (r : ℝ), μ (ball x r) ≠ ∞) {F : X × ℝ → E}
    (hF : AEMeasurable (fun p => ‖F p‖ₑ) μ.upperHalfSpaceMeasure) {S : Set (X × ℝ)}
    (hS : MeasurableSet S) {E' : Set X} {c : ℝ≥0∞}
    (hdens : ∀ p ∈ S, 0 < p.2 → μ (ball p.1 p.2) ≤ c * μ (ball p.1 p.2 ∩ E')) :
    ∫⁻ p in S, ‖F p‖ₑ ^ 2 ∂μ.upperHalfSpaceMeasure ≤
      c * ∫⁻ x in E', μ.areaFunctional F x ^ 2 ∂μ := by
  have : IsLocallyFiniteMeasure μ :=
    ⟨fun x => ⟨ball x 1, ball_mem_nhds x one_pos, (hfin x 1).lt_top⟩⟩
  obtain ⟨g, hg, hFg⟩ := hF
  -- Measurability of `p ↦ μ (B(p.1, p.2))`.
  have hbm : Measurable fun p : X × ℝ => μ (ball p.1 p.2) := by
    simpa only [one_mul] using measurable_measure_ball_mul (μ := μ) 1
  have hFS : ∫⁻ p in S, ‖F p‖ₑ ^ 2 ∂μ.upperHalfSpaceMeasure =
      ∫⁻ p in S, g p ^ 2 ∂μ.upperHalfSpaceMeasure :=
    lintegral_congr_ae <| (ae_restrict_of_ae hFg).mono fun p hp => by dsimp only at hp ⊢; rw [hp]
  have hA (x : X) : μ.areaFunctional F x ^ 2 =
      ∫⁻ p in coneAt 1 x, g p ^ 2 / μ (ball p.1 p.2) ∂μ.upperHalfSpaceMeasure := by
    rw [areaFunctional_sq]
    exact lintegral_congr_ae <| (ae_restrict_of_ae hFg).mono fun p hp => by
      dsimp only at hp ⊢; rw [hp]
  have hgm : Measurable fun p => g p ^ 2 / μ (ball p.1 p.2) :=
    (hg.pow_const 2).div hbm
  have hswap : ∫⁻ x in E', ∫⁻ p in coneAt 1 x, g p ^ 2 / μ (ball p.1 p.2)
      ∂μ.upperHalfSpaceMeasure ∂μ =
      ∫⁻ p, g p ^ 2 / μ (ball p.1 p.2) * μ (ball p.1 p.2 ∩ E')
        ∂μ.upperHalfSpaceMeasure := by
    simpa only [one_mul] using setLIntegral_setLIntegral_coneAt (μ := μ) measurable_dist
      hgm.aemeasurable 1 E'
  -- Almost every ball `B(p.1, p.2)` has positive measure.
  have hsupp : ∀ᵐ p ∂μ.upperHalfSpaceMeasure, μ (ball p.1 p.2) ≠ 0 := by
    simpa only [one_mul] using ae_measure_ball_mul_ne_zero (μ := μ) hfin one_pos
  rw [hFS]
  simp_rw [hA]
  rw [hswap]
  rw [← lintegral_indicator hS]
  have hEq (p : X × ℝ) :
      μ (ball p.1 p.2 ∩ E') = μ (ball p.1 p.2 ∩ toMeasurable μ E') := by
    rw [inter_comm, inter_comm _ (toMeasurable μ E'),
      measure_toMeasurable_inter_of_sfinite measurableSet_ball]
  have hmeas : Measurable fun p : X × ℝ =>
      g p ^ 2 / μ (ball p.1 p.2) * μ (ball p.1 p.2 ∩ E') := by
    have hm : Measurable fun p : X × ℝ => μ (ball p.1 p.2 ∩ toMeasurable μ E') := by
      simpa only [one_mul] using measurable_measure_ball_mul_inter (μ := μ) 1
        (measurableSet_toMeasurable μ E')
    simp_rw [hEq]
    exact hgm.mul hm
  refine le_trans (b := ∫⁻ p, c * (g p ^ 2 / μ (ball p.1 p.2) * μ (ball p.1 p.2 ∩ E'))
    ∂μ.upperHalfSpaceMeasure) (lintegral_mono_ae ?_) ?_
  · -- Pointwise density bound, almost everywhere.
    filter_upwards [hsupp] with p hB0
    by_cases hpS : p ∈ S
    · rw [indicator_of_mem hpS]
      have hpt : 0 < p.2 := by
        by_contra h
        exact hB0 (by rw [ball_eq_empty.2 (not_lt.1 h), measure_empty])
      calc g p ^ 2 = g p ^ 2 / μ (ball p.1 p.2) * μ (ball p.1 p.2) :=
            (ENNReal.div_mul_cancel hB0 (hfin _ _)).symm
        _ ≤ g p ^ 2 / μ (ball p.1 p.2) * (c * μ (ball p.1 p.2 ∩ E')) := by
            gcongr
            exact hdens p hpS hpt
        _ = c * (g p ^ 2 / μ (ball p.1 p.2) * μ (ball p.1 p.2 ∩ E')) := by ring
    · rw [indicator_of_notMem hpS]
      exact zero_le
  · exact (lintegral_const_mul'' c hmeas.aemeasurable).le
end MeasureTheory.Measure
