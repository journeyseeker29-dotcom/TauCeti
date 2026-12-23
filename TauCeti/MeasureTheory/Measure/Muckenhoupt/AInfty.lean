/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Doubling
public import TauCeti.MeasureTheory.Measure.Muckenhoupt.Basic

/-!
# Doubling and `A_∞` properties of Muckenhoupt `A_p` weights

Establishes the weighted doubling property and the small-measure `A_∞` estimate for Muckenhoupt
`A_p` weights (`1 < p < ∞`) on a pseudometric space `(X, μ)`.

Main results: `IsMuckenhouptAp.measure_mul_div_rpow_le`, `IsMuckenhouptAp.isDoubling`,
`IsMuckenhouptAp.withDensity_le_of_measure_le_half`, and
`IsMuckenhouptAp.exists_aInfty_measure_le`.
References: Muckenhoupt (1972); Coifman–Fefferman (1974).
-/

public section

namespace MeasureTheory.Measure

open MeasureTheory Metric TauCeti
open scoped ENNReal NNReal

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X} {p : ℝ}
variable {w : X → ℝ≥0∞}

/-- Subset density bound for `A_p` weights: for `w ∈ A_p` and measurable `E ⊆ B(x, r)`,
`w(B) (μ E / μ B) ^ p ≤ [w]_{A_p} w(E)`. -/
theorem IsMuckenhouptAp.measure_mul_div_rpow_le (hw : μ.IsMuckenhouptAp p w)
    (x : X) (r : ℝ) {E : Set X} (hEm : MeasurableSet E) (hEB : E ⊆ ball x r) :
    (μ.withDensity w) (ball x r) * (μ E / μ (ball x r)) ^ p ≤
      μ.muckenhouptApConst p w * (μ.withDensity w) E := by
  have hp0 : 0 < p := one_pos.trans hw.one_lt
  have h := hw.measure_mul_rpow_setLAverage_le (E.indicator (1 : X → ℝ≥0∞)) x r
  have havg : ⨍⁻ z in ball x r, E.indicator (1 : X → ℝ≥0∞) z ∂μ = μ E / μ (ball x r) := by
    rw [setLAverage_eq, lintegral_indicator hEm, Measure.restrict_restrict hEm,
      Set.inter_eq_left.2 hEB]; simp
  have hrhs : ∫⁻ z in ball x r, (E.indicator (1 : X → ℝ≥0∞) z) ^ p * w z ∂μ =
      (μ.withDensity w) E := by
    have hfun : (fun z ↦ (E.indicator (1 : X → ℝ≥0∞) z) ^ p * w z) = E.indicator w := by
      ext z; by_cases hz : z ∈ E <;> simp [hz, ENNReal.zero_rpow_of_pos hp0]
    rw [hfun, lintegral_indicator hEm, Measure.restrict_restrict hEm,
      Set.inter_eq_left.2 hEB, withDensity_apply w hEm]
  simpa only [havg, hrhs] using h

variable [OpensMeasurableSpace X]

/-- **Weighted doubling for `A_p`:** if `μ` is `D`-doubling and `w ∈ A_p`, then
`μ.withDensity w` is doubling with constant `D ^ p * [w]_{A_p}`. -/
theorem IsMuckenhouptAp.isDoubling {D : ℝ≥0} (hD : IsDoubling μ D) (hw : μ.IsMuckenhouptAp p w) :
    IsDoubling (μ.withDensity w) (D ^ p * (μ.muckenhouptApConst p w).toNNReal) := by
  have hp0 : 0 < p := one_pos.trans hw.one_lt
  rw [isDoubling_iff]; intro x r
  rcases le_or_gt r 0 with hr | hr
  · simp [ball_eq_empty.2 (by linarith : 2 * r ≤ 0)]
  by_cases hμ0 : μ (ball x (2 * r)) = 0
  · simp [withDensity_apply w measurableSet_ball, Measure.restrict_eq_zero.2 hμ0]
  have hdoub : μ (ball x (2 * r)) ≤ (D : ℝ≥0∞) * μ (ball x r) := hD.measure_ball_two_mul_le x r
  have hD_pos : (0 : ℝ≥0∞) < D := pos_iff_ne_zero.2 fun hD0 ↦ hμ0 <|
    le_antisymm (hdoub.trans_eq (by simp [hD0])) zero_le
  have hD_le : (D : ℝ≥0∞)⁻¹ ≤ μ (ball x r) / μ (ball x (2 * r)) := by
    rw [ENNReal.le_div_iff_mul_le (.inl hμ0) (.inl (hw.measure_ball_lt_top x (2 * r)).ne),
      ENNReal.inv_mul_le_iff hD_pos.ne' ENNReal.coe_ne_top]
    exact hdoub
  have hmr := hw.measure_mul_div_rpow_le x (2 * r) measurableSet_ball
    (ball_subset_ball (by linarith))
  have h1 : (μ.withDensity w) (ball x (2 * r)) * ((D : ℝ≥0∞) ^ p)⁻¹ ≤
      μ.muckenhouptApConst p w * (μ.withDensity w) (ball x r) :=
    (mul_le_mul_right (by rw [← ENNReal.inv_rpow]; exact ENNReal.rpow_le_rpow hD_le hp0.le)
      _).trans hmr
  rw [ENNReal.mul_inv_le_iff (ENNReal.rpow_pos_of_nonneg hD_pos hp0.le).ne'
    (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.coe_ne_top)] at h1
  refine h1.trans_eq ?_
  rw [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg D hp0.le,
    ENNReal.coe_toNNReal hw.const_lt_top.ne]; ring

/-- **Explicit small-measure `A_∞` estimate for `A_p` weights:** if `w ∈ A_p` (`1 < p`) and
`E ⊆ B(y, r)` is measurable with `μ E ≤ 2⁻¹ * μ (ball y r)`, then
`(μ.withDensity w) E ≤ (1 - (2 ^ p * max [w]_{A_p} 1)⁻¹) * (μ.withDensity w) (ball y r)`. -/
theorem IsMuckenhouptAp.withDensity_le_of_measure_le_half (hw : μ.IsMuckenhouptAp p w)
    {y : X} {r : ℝ} {E : Set X} (hEm : MeasurableSet E) (hEB : E ⊆ ball y r)
    (hμE : μ E ≤ (2 : ℝ≥0∞)⁻¹ * μ (ball y r)) :
    (μ.withDensity w) E ≤
      (1 - ((2 : ℝ≥0∞) ^ p * max (μ.muckenhouptApConst p w) 1)⁻¹) *
        (μ.withDensity w) (ball y r) := by
  by_cases hμ0 : μ (ball y r) = 0
  · have hE0 : μ E = 0 := le_antisymm ((measure_mono hEB).trans_eq hμ0) zero_le
    simp [withDensity_apply w hEm, Measure.restrict_eq_zero.2 hE0]
  have hp0 : 0 < p := one_pos.trans hw.one_lt
  have hfin : μ (ball y r) ≠ ∞ := (hw.measure_ball_lt_top y r).ne
  have hwBfin : (μ.withDensity w) (ball y r) ≠ ∞ := by
    rw [withDensity_apply w measurableSet_ball]; exact (hw.setLIntegral_ball_lt_top y r).ne
  set K : ℝ≥0∞ := (2 : ℝ≥0∞) ^ p * max (μ.muckenhouptApConst p w) 1
  have hKinv_le : K⁻¹ ≤ 1 := ENNReal.inv_le_one.2 <|
    one_le_mul (ENNReal.one_le_rpow one_le_two hp0) (le_max_right _ _)
  have hcompl : (2 : ℝ≥0∞)⁻¹ ≤ μ (ball y r \ E) / μ (ball y r) := by
    rw [ENNReal.le_div_iff_mul_le (.inl hμ0) (.inl hfin),
      measure_sdiff hEB hEm.nullMeasurableSet (ne_top_of_le_ne_top hfin (measure_mono hEB))]
    refine ENNReal.le_sub_of_add_le_right (ne_top_of_le_ne_top hfin (measure_mono hEB)) ?_
    calc (2 : ℝ≥0∞)⁻¹ * μ (ball y r) + μ E
        ≤ (2 : ℝ≥0∞)⁻¹ * μ (ball y r) + (2 : ℝ≥0∞)⁻¹ * μ (ball y r) := add_le_add le_rfl hμE
      _ = μ (ball y r) := by rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
  have hνcompl : K⁻¹ * (μ.withDensity w) (ball y r) ≤ (μ.withDensity w) (ball y r \ E) := by
    have hmr := hw.measure_mul_div_rpow_le y r (measurableSet_ball.diff hEm) Set.sdiff_subset
    have h1 : (μ.withDensity w) (ball y r) * ((2 : ℝ≥0∞) ^ p)⁻¹ ≤
        max (μ.muckenhouptApConst p w) 1 * (μ.withDensity w) (ball y r \ E) :=
      (mul_le_mul_right (by rw [← ENNReal.inv_rpow]; exact ENNReal.rpow_le_rpow hcompl hp0.le)
        _).trans (hmr.trans (mul_le_mul_left (le_max_left _ _) _))
    rw [ENNReal.mul_inv_le_iff (ENNReal.rpow_pos_of_nonneg two_pos hp0.le).ne'
      (ENNReal.rpow_ne_top_of_nonneg hp0.le (by simp))] at h1
    rw [ENNReal.inv_mul_le_iff (ENNReal.mul_pos (ENNReal.rpow_pos_of_nonneg two_pos hp0.le).ne'
      (zero_lt_one.trans_le (le_max_right _ _)).ne').ne' (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hp0.le (by simp))
      (max_lt hw.const_lt_top ENNReal.one_lt_top).ne)]
    exact h1.trans_eq (by ring)
  rw [measure_sdiff hEB hEm.nullMeasurableSet
    (ne_top_of_le_ne_top hwBfin (measure_mono hEB))] at hνcompl
  rw [ENNReal.sub_mul (fun _ _ ↦ hwBfin), one_mul]
  refine ENNReal.le_sub_of_add_le_right
    (ENNReal.mul_ne_top (hKinv_le.trans_lt ENNReal.one_lt_top).ne hwBfin) ?_
  rw [add_comm]
  exact (ENNReal.le_sub_iff_add_le_right
    (ne_top_of_le_ne_top hwBfin (measure_mono hEB)) (measure_mono hEB)).1 hνcompl

/-- Every `A_p` weight (`1 < p`) satisfies the small-measure `A_∞` condition. -/
theorem IsMuckenhouptAp.exists_aInfty_measure_le (hw : μ.IsMuckenhouptAp p w) :
    ∃ (α β : ℝ≥0∞), 0 < α ∧ α < 1 ∧ β < 1 ∧
      ∀ (y : X) (r : ℝ) (E : Set X), MeasurableSet E → E ⊆ ball y r →
        μ E ≤ α * μ (ball y r) →
        (μ.withDensity w) E ≤ β * (μ.withDensity w) (ball y r) := by
  have hp0 : 0 < p := one_pos.trans hw.one_lt
  have hKfin : (2 : ℝ≥0∞) ^ p * max (μ.muckenhouptApConst p w) 1 ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0.le (by simp))
      (max_lt hw.const_lt_top ENNReal.one_lt_top).ne
  exact ⟨(2 : ℝ≥0∞)⁻¹, 1 - ((2 : ℝ≥0∞) ^ p * max (μ.muckenhouptApConst p w) 1)⁻¹,
    by simp, ENNReal.inv_lt_one.2 (by norm_num),
    ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (ENNReal.inv_ne_zero.2 hKfin),
    fun _ _ _ hEm hEB hμE ↦ hw.withDensity_le_of_measure_le_half hEm hEB hμE⟩

end MeasureTheory.Measure
