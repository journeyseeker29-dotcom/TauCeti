/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Carleson.Tent
public import TauCeti.MeasureTheory.Measure.Carleson.Cone
import TauCeti.MeasureTheory.Integral.LayerCake

/-! # Use test -/

public section

open MeasureTheory Metric Set TauCeti TauCeti.Carleson
open scoped ENNReal NNReal

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} {D : ℝ≥0}

#check @IsDoubling.measure_tent_le_of_forall_measure_carlesonBox_le
#check @IsDoubling.measure_tent_le_carlesonNorm_mul

/-- ball case -/
theorem use_ball [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] (hD : IsDoubling μ D)
    (ν : Measure (X × ℝ)) (x : X) (r : ℝ) :
    ν (ball x (2 * r)).tent ≤ D ^ 3 * ν.carlesonNorm μ * μ (ball x r) :=
  calc ν (ball x (2 * r)).tent
      ≤ D ^ 2 * ν.carlesonNorm μ * μ (ball x (2 * r)) := hD.measure_tent_le_carlesonNorm_mul ν _
    _ ≤ D ^ 2 * ν.carlesonNorm μ * (D * μ (ball x r)) := by
        gcongr
        exact hD.measure_ball_two_mul_le x r
    _ = D ^ 3 * ν.carlesonNorm μ * μ (ball x r) := by ring

/-- box over a ball, through the tent -/
theorem use_box [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] (hD : IsDoubling μ D)
    (ν : Measure (X × ℝ)) (x : X) (r : ℝ) :
    ν (carlesonBox x r) ≤ D ^ 3 * ν.carlesonNorm μ * μ (ball x r) :=
  (measure_mono (carlesonBox_subset_tent_ball x r)).trans (use_ball hD ν x r)

/-- a product with a height measure of mass at most one -/
theorem use_prod [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] (hD : IsDoubling μ D)
    (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (O : Set X) :
    (μ.prod ρ) O.tent ≤ D ^ 2 * μ O :=
  (hD.measure_tent_le_carlesonNorm_mul _ O).trans <| by
    gcongr
    exact (mul_le_mul_right (μ.carlesonNorm_prod_le_one ρ) _).trans_eq (mul_one _)

/-- finite tent mass -/
theorem use_finite [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] (hD : IsDoubling μ D)
    {ν : Measure (X × ℝ)} (hν : ν.IsCarlesonMeasure μ) {O : Set X} (hO : μ O ≠ ∞) :
    ν O.tent < ∞ :=
  (hD.measure_tent_le_carlesonNorm_mul ν O).trans_lt <|
    ENNReal.mul_lt_top (ENNReal.mul_lt_top (by finiteness) (Measure.isCarlesonMeasure_iff.1 hν)) hO.lt_top

/-- lower semicontinuity of the supremum over cones -/
theorem use_meas (G : X × ℝ → ℝ≥0∞) : Measurable fun x => ⨆ p ∈ coneAt 1 x, G p := by
  refine LowerSemicontinuous.measurable (lowerSemicontinuous_iff_isOpen_preimage.2 fun s => ?_)
  have : (fun x => ⨆ p ∈ coneAt 1 x, G p) ⁻¹' Ioi s =
      ⋃ (p : X × ℝ) (_ : s < G p), ball p.1 (1 * p.2) := by
    ext x
    simp only [mem_preimage, mem_Ioi, lt_iSup_iff, mem_iUnion, exists_prop,
      mem_coneAt_iff_mem_ball, and_comm]
  rw [this]
  exact isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball

/-- Carleson's embedding: the next roadmap step -/
theorem use_embedding [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] (hD : IsDoubling μ D)
    {ν : Measure (X × ℝ)} (hν : ν {p : X × ℝ | p.2 ≤ 0} = 0) {G : X × ℝ → ℝ≥0∞}
    (hG : AEMeasurable G ν) :
    ∫⁻ p, G p ∂ν ≤ D ^ 2 * ν.carlesonNorm μ * ∫⁻ x, ⨆ p ∈ coneAt 1 x, G p ∂μ := by
  rw [lintegral_eq_lintegral_measure_ofReal_le ν hG,
    lintegral_eq_lintegral_measure_ofReal_le μ (use_meas G).aemeasurable]
  have hant : Antitone fun s : ℝ => μ {x | ENNReal.ofReal s ≤ ⨆ p ∈ coneAt 1 x, G p} :=
    fun _ _ h => measure_mono fun _ hx => (ENNReal.ofReal_le_ofReal h).trans hx
  rw [← lintegral_const_mul _ hant.measurable]
  refine lintegral_mono fun s => ?_
  refine le_trans ?_ (hD.measure_tent_le_carlesonNorm_mul ν _)
  refine (measure_mono (t := {x | ENNReal.ofReal s ≤ ⨆ p ∈ coneAt 1 x, G p}.tent ∪
    {p : X × ℝ | p.2 ≤ 0}) fun p hp => ?_).trans ((measure_union_le _ _).trans_eq
      (by rw [hν, add_zero]))
  rcases lt_or_ge 0 p.2 with h | h
  · refine Or.inl (mem_tent.2 ⟨h, fun x hx => ?_⟩)
    exact le_trans (b := G p) hp (le_iSup₂_of_le p (mem_coneAt_iff_mem_ball.2 (by rwa [one_mul])) le_rfl)
  · exact Or.inr h
