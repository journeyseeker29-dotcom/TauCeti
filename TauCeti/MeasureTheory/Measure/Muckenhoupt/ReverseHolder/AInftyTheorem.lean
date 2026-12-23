/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Analysis.SpecificLimits.Absorption
public import TauCeti.MeasureTheory.Measure.Muckenhoupt.ReverseHolder.Absorption

/-!
# Uniform reverse Hölder inequality for `A_∞` weights
Proves `TauCeti.exists_reverseHolder_of_aInfty` from the half-ball absorption estimate.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal NNReal
namespace TauCeti
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable {μ : Measure X} {D Dw : ℝ≥0} {w : X → ℝ≥0∞}

private lemma exists_reverseHolder_gain (D Dw : ℝ≥0) {α β : ℝ≥0∞} (hα0 : 0 < α) (hβ1 : β < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ (Dw : ℝ≥0∞) * (D : ℝ≥0∞) * α⁻¹ * ENNReal.ofReal (ε / (1 + ε)) *
        (((1 - β) / 2)⁻¹) ^ (1 + ε) ≤ 2⁻¹ := by
  set A : ℝ≥0∞ := (Dw : ℝ≥0∞) * (D : ℝ≥0∞) * α⁻¹; set c : ℝ≥0∞ := (1 - β) / 2
  have h1β_pos : (0 : ℝ≥0∞) < 1 - β := tsub_pos_of_lt hβ1
  have hc0 : c ≠ 0 := (ENNReal.div_pos h1β_pos.ne' (by norm_num)).ne'
  have hc1 : c ≤ 1 := (ENNReal.half_lt_self h1β_pos.ne'
    (tsub_le_self.trans_lt ENNReal.one_lt_top).ne).le.trans tsub_le_self
  have hAfin : A ≠ ∞ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top) (ENNReal.inv_ne_top.2 hα0.ne')
  set M : ℝ := A.toReal * (c⁻¹.toReal) ^ (2 : ℕ) + 1
  have hMpos : 0 < M := by positivity
  set ε : ℝ := min 1 (1 / (2 * M))
  have hε0 : 0 < ε := lt_min one_pos (by positivity)
  refine ⟨ε, hε0, min_le_left _ _, ?_⟩
  have hcinv_le : c⁻¹ ^ (1 + ε) ≤ c⁻¹ ^ (2 : ℝ) := ENNReal.rpow_le_rpow_of_exponent_le
    (ENNReal.one_le_inv.2 hc1) (by linarith [min_le_left 1 (1 / (2 * M))])
  have hε_bound : A * ENNReal.ofReal (ε / (1 + ε)) * c⁻¹ ^ (1 + ε) ≤
      A * c⁻¹ ^ (2 : ℝ) * ENNReal.ofReal ε :=
    (mul_le_mul' (mul_le_mul_right (ENNReal.ofReal_le_ofReal (div_le_self hε0.le (by linarith))) A)
      hcinv_le).trans_eq (by ring)
  have hAM : A * c⁻¹ ^ (2 : ℝ) ≤ ENNReal.ofReal M := by
    rw [← ENNReal.ofReal_toReal hAfin, ← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.2 hc0),
      ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal (by rw [Real.rpow_two]; dsimp only [M]; linarith)
  calc A * ENNReal.ofReal (ε / (1 + ε)) * c⁻¹ ^ (1 + ε)
      ≤ A * c⁻¹ ^ (2 : ℝ) * ENNReal.ofReal ε := hε_bound
    _ ≤ ENNReal.ofReal M * ENNReal.ofReal (1 / (2 * M)) := by gcongr; exact min_le_right _ _
    _ = ENNReal.ofReal (2⁻¹ : ℝ) := by
        rw [← ENNReal.ofReal_mul hMpos.le]; congr 1; field_simp [hMpos.ne']
    _ = 2⁻¹ := by rw [ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]

private lemma setLAverage_rpow_le_of_double_ball_bound [IsLocallyFiniteMeasure μ]
    [μ.IsOpenPosMeasure] (hD : IsDoubling μ D) (hDw : IsDoubling (μ.withDensity w) Dw)
    {x₀ : X} {R ε : ℝ} (hR : 0 < R) (hε0 : 0 < ε) {C₁ : ℝ≥0∞}
    (hhalf : ∫⁻ z in ball x₀ R, w z ^ (1 + ε) ∂μ ≤
      C₁ * (⨍⁻ z in ball x₀ (2 * R), w z ∂μ) ^ ε * (μ.withDensity w) (ball x₀ (2 * R))) :
    (⨍⁻ z in ball x₀ R, w z ^ (1 + ε) ∂μ) ^ (1 / (1 + ε)) ≤
      (C₁ * (Dw : ℝ≥0∞) ^ (1 + ε)) ^ (1 / (1 + ε)) * ⨍⁻ z in ball x₀ R, w z ∂μ := by
  have h1ε : 0 < 1 + ε := by linarith
  set ν : Measure X := μ.withDensity w; set a : ℝ≥0∞ := ⨍⁻ z in ball x₀ R, w z ∂μ
  have hμR_pos : μ (ball x₀ R) ≠ 0 := (measure_ball_pos μ x₀ hR).ne'
  have hμR_fin : μ (ball x₀ R) ≠ ∞ := hD.measure_ball_ne_top x₀ R
  have havg2 : ⨍⁻ z in ball x₀ (2 * R), w z ∂μ ≤ (Dw : ℝ≥0∞) * a := by
    have ha_eq : a = ν (ball x₀ R) / μ (ball x₀ R) := by
      dsimp only [a]; rw [setLAverage_eq, withDensity_apply _ measurableSet_ball]
    rw [setLAverage_eq, ← withDensity_apply _ measurableSet_ball, ha_eq,
      mul_comm (Dw : ℝ≥0∞), ← ENNReal.mul_div_right_comm, mul_comm _ (Dw : ℝ≥0∞)]
    exact ENNReal.div_le_div (hDw.measure_ball_two_mul_le x₀ R)
      (measure_mono (ball_subset_ball (by linarith)))
  have havg_pow : ⨍⁻ z in ball x₀ R, w z ^ (1 + ε) ∂μ ≤
      C₁ * (Dw : ℝ≥0∞) ^ (1 + ε) * a ^ (1 + ε) := by
    rw [setLAverage_eq, ENNReal.div_le_iff_le_mul (.inl hμR_pos) (.inl hμR_fin)]
    calc ∫⁻ z in ball x₀ R, w z ^ (1 + ε) ∂μ
        ≤ C₁ * (⨍⁻ z in ball x₀ (2 * R), w z ∂μ) ^ ε * ν (ball x₀ (2 * R)) := hhalf
      _ ≤ C₁ * ((Dw : ℝ≥0∞) * a) ^ ε * ((Dw : ℝ≥0∞) * ν (ball x₀ R)) := by
          gcongr; exact hDw.measure_ball_two_mul_le x₀ R
      _ = C₁ * ((Dw : ℝ≥0∞) * (Dw : ℝ≥0∞) ^ ε) * (a * a ^ ε) * μ (ball x₀ R) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hε0.le, withDensity_apply _ measurableSet_ball,
            ← measure_mul_setLAverage _ hμR_fin]; ring
      _ = C₁ * (Dw : ℝ≥0∞) ^ (1 + ε) * a ^ (1 + ε) * μ (ball x₀ R) := by
          rw [ENNReal.rpow_add_of_nonneg _ _ zero_le_one hε0.le, ENNReal.rpow_one,
            ENNReal.rpow_add_of_nonneg _ _ zero_le_one hε0.le, ENNReal.rpow_one]
  calc (⨍⁻ z in ball x₀ R, w z ^ (1 + ε) ∂μ) ^ (1 / (1 + ε))
      ≤ (C₁ * (Dw : ℝ≥0∞) ^ (1 + ε) * a ^ (1 + ε)) ^ (1 / (1 + ε)) :=
        ENNReal.rpow_le_rpow havg_pow (by positivity)
    _ = (C₁ * (Dw : ℝ≥0∞) ^ (1 + ε)) ^ (1 / (1 + ε)) * (a ^ (1 + ε)) ^ (1 / (1 + ε)) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ = (C₁ * (Dw : ℝ≥0∞) ^ (1 + ε)) ^ (1 / (1 + ε)) * a := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel h1ε.ne', ENNReal.rpow_one]

/-- **Uniform reverse Hölder inequality from the `A_∞` condition** on locally finite
open-positive `D`-doubling pseudometric Borel spaces. -/
theorem exists_reverseHolder_of_aInfty (D Dw : ℝ≥0) {α β : ℝ≥0∞} (hα0 : 0 < α) (hβ1 : β < 1) :
    ∃ (ε : ℝ) (C : ℝ≥0∞), 0 < ε ∧ C < ∞ ∧
      ∀ {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
        {μ : Measure X} [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure],
        IsDoubling μ D → ∀ {w : X → ℝ≥0∞}, AEMeasurable w μ →
        IsDoubling (μ.withDensity w) Dw →
        (∀ (y : X) (r : ℝ) (E : Set X), MeasurableSet E → E ⊆ ball y r →
          μ E ≤ α * μ (ball y r) → (μ.withDensity w) E ≤ β * (μ.withDensity w) (ball y r)) →
        ∀ (x₀ : X) (R : ℝ), 0 < R →
        (⨍⁻ z in ball x₀ R, w z ^ (1 + ε) ∂μ) ^ (1 / (1 + ε)) ≤
          C * ⨍⁻ z in ball x₀ R, w z ∂μ := by
  obtain ⟨ε, hε0, _, hsmall⟩ := exists_reverseHolder_gain D Dw hα0 hβ1
  have h1ε : 0 < 1 + ε := by linarith
  set C₀ : ℝ := max (D : ℝ) 2
  obtain ⟨c_abs, hc_abs_pos, habs⟩ := exists_le_mul_mul_rpow_add_of_le_mul_add
    (θ := 1 / 2) (by norm_num) (by norm_num) (ε * Real.logb 2 C₀)
  set C₁ : ℝ≥0∞ := ENNReal.ofReal (c_abs * (C₀ * (16 : ℝ) ^ Real.logb 2 C₀) ^ ε)
  set C₂ : ℝ≥0∞ := C₁ * ((Dw : ℝ≥0∞) ^ (1 + ε))
  have hC₂_fin : C₂ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.rpow_lt_top_of_nonneg h1ε.le ENNReal.coe_ne_top)
  refine ⟨ε, C₂ ^ (1 / (1 + ε)), hε0, ENNReal.rpow_lt_top_of_nonneg (by positivity) hC₂_fin.ne, ?_⟩
  intro X _ _ _ μ _ _ hD w hw hDw hαβ x₀ R hR
  set w' : X → ℝ≥0∞ := hw.mk w
  have hEq : μ.withDensity w' = μ.withDensity w := withDensity_congr_ae hw.ae_eq_mk.symm
  rw [← hEq] at hDw hαβ
  rw [laverage_congr (ae_restrict_of_ae (hw.ae_eq_mk.mono fun _ h ↦ congrArg (· ^ (1 + ε)) h)),
    laverage_congr (ae_restrict_of_ae hw.ae_eq_mk)]
  set ν : Measure X := μ.withDensity w'; set a : ℝ≥0∞ := ⨍⁻ z in ball x₀ R, w' z ∂μ
  have hμR_fin : μ (ball x₀ R) ≠ ∞ := hD.measure_ball_ne_top x₀ R
  rcases eq_or_ne a ∞ with ha_top | ha_fin
  · rw [ha_top]
    have hDw0 : (Dw : ℝ≥0∞) ≠ 0 := fun h0 ↦ ENNReal.top_ne_zero <| ha_top.symm.trans <| by
      have hν2 : ν (ball x₀ (2 * R)) ≤ 0 := by simpa [h0] using hDw.measure_ball_two_mul_le x₀ R
      have hνR0 : ν (ball x₀ R) = 0 :=
        le_antisymm ((measure_mono (ball_subset_ball (by linarith))).trans hν2) zero_le
      dsimp only [a]
      rw [setLAverage_eq, ← withDensity_apply _ measurableSet_ball, hνR0, ENNReal.zero_div]
    have hC₁_pos : 0 < C₁ := ENNReal.ofReal_pos.2 (by have : 2 ≤ C₀ := le_max_right _ _; positivity)
    have hC₂_pos : 0 < C₂ := ENNReal.mul_pos hC₁_pos.ne'
      (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.2 hDw0) h1ε.le).ne'
    rw [ENNReal.mul_top (ENNReal.rpow_pos_of_nonneg hC₂_pos (by positivity)).ne']; exact le_top
  have hνR_fin : ν (ball x₀ R) ≠ ∞ := by
    rw [withDensity_apply _ measurableSet_ball, ← measure_mul_setLAverage _ hμR_fin]
    exact ENNReal.mul_ne_top hμR_fin ha_fin
  have hν2R_fin : ν (ball x₀ (2 * R)) ≠ ∞ := ((hDw.measure_ball_two_mul_le x₀ R).trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top hνR_fin.lt_top)).ne
  have hhalf := setLIntegral_rpow_half_ball_le_of_aInfty hD hw.measurable_mk hβ1 hε0
    hc_abs_pos habs hsmall hDw hαβ (x₀ := x₀) (R := 2 * R) (by linarith) hν2R_fin
  rw [mul_div_cancel_left₀ R two_ne_zero] at hhalf
  exact setLAverage_rpow_le_of_double_ball_bound hD hDw hR hε0 hhalf

end TauCeti
