/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Carleson.Cone
public import TauCeti.MeasureTheory.Measure.Doubling

/-! # Use test -/

public section

open MeasureTheory Metric Set TauCeti TauCeti.Carleson
open scoped ENNReal NNReal

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X}

/-- the area functional has the norm of the square function measure -/
theorem use_area {E : Type*} [ENorm E] [SecondCountableTopology X]
    (hfin : ∀ (x : X) (r : ℝ), μ (ball x r) ≠ ∞) (F : X × ℝ → E) :
    ∫⁻ x, ∫⁻ p in coneAt 1 x, ‖F p‖ₑ ^ 2 / μ (ball p.1 (1 * p.2)) ∂μ.upperHalfSpaceMeasure ∂μ =
      μ.squareFunctionMeasure F univ := by
  rw [lintegral_lintegral_coneAt_div_measure_ball hfin one_pos,
    μ.squareFunctionMeasure_apply F MeasurableSet.univ.nullMeasurableSet, Measure.restrict_univ]

/-- two apertures give the same integral -/
theorem use_aperture [SecondCountableTopology X]
    (hfin : ∀ (x : X) (r : ℝ), μ (ball x r) ≠ ∞) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (f : X × ℝ → ℝ≥0∞) :
    ∫⁻ x, ∫⁻ p in coneAt α x, f p / μ (ball p.1 (α * p.2)) ∂μ.upperHalfSpaceMeasure ∂μ =
      ∫⁻ x, ∫⁻ p in coneAt β x, f p / μ (ball p.1 (β * p.2)) ∂μ.upperHalfSpaceMeasure ∂μ := by
  rw [lintegral_lintegral_coneAt_div_measure_ball hfin hα,
    lintegral_lintegral_coneAt_div_measure_ball hfin hβ]

/-- spaces of homogeneous type -/
theorem use_doubling {D : ℝ≥0} [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hD : IsDoubling μ D) {α : ℝ} (hα : 0 < α) (f : X × ℝ → ℝ≥0∞) :
    ∫⁻ x, ∫⁻ p in coneAt α x, f p / μ (ball p.1 (α * p.2)) ∂μ.upperHalfSpaceMeasure ∂μ =
      ∫⁻ p, f p ∂μ.upperHalfSpaceMeasure := by
  have := secondCountableTopology_of_isDoubling hD
  exact lintegral_lintegral_coneAt_div_measure_ball hD.measure_ball_ne_top hα f

/-- the localized step of the duality proof: heights over points where `E` is half of the ball -/
theorem use_localized [SecondCountableTopology X] [SFinite μ] {ν : Measure (X × ℝ)} [SFinite ν]
    {f : X × ℝ → ℝ≥0∞} (hf : AEMeasurable f ν) (α : ℝ) (E : Set X) {S : Set (X × ℝ)}
    (hS : MeasurableSet S) (h : ∀ p ∈ S, 1 ≤ 2 * μ (ball p.1 (α * p.2) ∩ E)) :
    ∫⁻ p in S, f p ∂ν ≤ 2 * ∫⁻ x in E, ∫⁻ p in coneAt α x, f p ∂ν.restrict S ∂μ := by
  rw [setLIntegral_lintegral_coneAt measurable_dist hf.restrict α E,
    ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  refine setLIntegral_mono' hS fun p hp => ?_
  calc f p = f p * 1 := (mul_one _).symm
    _ ≤ f p * (2 * μ (ball p.1 (α * p.2) ∩ E)) := by gcongr; exact h p hp
    _ = 2 * (f p * μ (ball p.1 (α * p.2) ∩ E)) := mul_left_comm _ _ _

/-- the measure form -/
theorem use_measure [SecondCountableTopology X] [SFinite μ] (ν : Measure (X × ℝ)) [SFinite ν]
    (α : ℝ) : ∫⁻ x, ν (coneAt α x) ∂μ = ∫⁻ p, μ (ball p.1 (α * p.2)) ∂ν := by
  simpa using setLIntegral_lintegral_coneAt (μ := μ) (ν := ν) measurable_dist
    aemeasurable_one α univ
