/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Carleson.AreaFunctional.Basic
import Mathlib.MeasureTheory.Measure.Support

/-!
# The area functional of a tent space

A localized bound for the area functional `A(F)`
(`MeasureTheory.Measure.areaFunctional`).

## Main results

In the namespace `MeasureTheory.Measure`:

* `setLIntegral_enorm_sq_le_mul_setLIntegral_areaFunctional_sq`: if `μ` is finite on balls and
  `μ (B(p.1, p.2)) ≤ c * μ (B(p.1, p.2) ∩ E)` for every `p ∈ S` with `0 < p.2`, then
  `∫⁻ p ∈ S, ‖F p‖ₑ² dμ dt / t ≤ c * ∫⁻ x ∈ E, A(F)(x)² ∂μ`, for measurable `S` and `‖F ·‖ₑ`
  a.e. measurable for `dμ dt / t`, when `X` is second countable with measurable open sets.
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
`μ (B(p.1, p.2)) ≤ c * μ (B(p.1, p.2) ∩ E)` for every `p ∈ S` with `0 < p.2`, then
`∫⁻ p ∈ S, ‖F p‖ₑ² dμ dt / t ≤ c * ∫⁻ x ∈ E, A(F)(x)² ∂μ`. -/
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
  have hS' : MeasurableSet {q : (X × ℝ) × X | dist q.2 q.1.1 < q.1.2} :=
    measurableSet_lt (measurable_snd.dist measurable_fst.fst) measurable_fst.snd
  have hbm : Measurable fun p : X × ℝ => μ (ball p.1 p.2) := by
    simpa only [preimage_ofPred_eq, ball] using measurable_measure_prodMk_left (ν := μ) hS'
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
  have hsupp : ∀ᵐ p ∂μ.upperHalfSpaceMeasure, p.1 ∈ μ.support := by
    rw [upperHalfSpaceMeasure_def]
    exact Measure.quasiMeasurePreserving_fst.ae Measure.support_mem_ae
  have hpos : ∀ᵐ p ∂μ.upperHalfSpaceMeasure, 0 < p.2 := μ.ae_snd_pos_upperHalfSpaceMeasure
  rw [hFS]
  simp_rw [hA]
  rw [hswap]
  rw [← lintegral_indicator hS]
  refine le_trans (b := ∫⁻ p, c * (g p ^ 2 / μ (ball p.1 p.2) * μ (ball p.1 p.2 ∩ E'))
    ∂μ.upperHalfSpaceMeasure) (lintegral_mono_ae ?_) ?_
  · filter_upwards [hsupp, hpos] with p hp hpt
    by_cases hpS : p ∈ S
    · rw [indicator_of_mem hpS]
      have hB0 : μ (ball p.1 p.2) ≠ 0 :=
        ((Measure.mem_support_iff_forall p.1).1 hp _ (ball_mem_nhds p.1 hpt)).ne'
      calc g p ^ 2 = g p ^ 2 / μ (ball p.1 p.2) * μ (ball p.1 p.2) :=
            (ENNReal.div_mul_cancel hB0 (hfin _ _)).symm
        _ ≤ g p ^ 2 / μ (ball p.1 p.2) * (c * μ (ball p.1 p.2 ∩ E')) := by
            gcongr
            exact hdens p hpS hpt
        _ = c * (g p ^ 2 / μ (ball p.1 p.2) * μ (ball p.1 p.2 ∩ E')) := by ring
    · rw [indicator_of_notMem hpS]
      exact zero_le
  · have hEq (p : X × ℝ) :
        μ (ball p.1 p.2 ∩ E') = μ (ball p.1 p.2 ∩ toMeasurable μ E') := by
      rw [inter_comm, inter_comm _ (toMeasurable μ E'),
        measure_toMeasurable_inter_of_sfinite measurableSet_ball]
    have hmeas : Measurable fun p : X × ℝ =>
        g p ^ 2 / μ (ball p.1 p.2) * μ (ball p.1 p.2 ∩ E') := by
      have hS'' : MeasurableSet
          ({q : (X × ℝ) × X | dist q.2 q.1.1 < q.1.2} ∩ Prod.snd ⁻¹' toMeasurable μ E') :=
        hS'.inter ((measurableSet_toMeasurable μ E').preimage measurable_snd)
      have hm : Measurable fun p : X × ℝ => μ (ball p.1 p.2 ∩ toMeasurable μ E') := by
        have hfun : (fun p : X × ℝ => μ (Prod.mk p ⁻¹'
            ({q : (X × ℝ) × X | dist q.2 q.1.1 < q.1.2} ∩
              Prod.snd ⁻¹' toMeasurable μ E'))) =
            fun p : X × ℝ => μ (ball p.1 p.2 ∩ toMeasurable μ E') := by
          ext p
          congr 1
          ext y
          simp only [mem_preimage, mem_inter_iff, mem_setOf_eq, mem_ball]
        rw [← hfun]
        exact measurable_measure_prodMk_left (ν := μ) hS''
      simp_rw [hEq]
      exact hgm.mul hm
    exact (lintegral_const_mul'' c hmeas.aemeasurable).le

end MeasureTheory.Measure
