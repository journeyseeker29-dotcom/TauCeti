/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Muckenhoupt.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import TauCeti.MeasureTheory.Covering.Vitali
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.MaximalFunction.Doubling.Basic

/-!
# Weak-type maximal inequalities for Muckenhoupt weights

This file proves the weighted weak-type `(p, p)` and `(1, 1)` maximal inequalities for
Muckenhoupt `A_p` and `A₁` weights with respect to the uncentred Hardy–Littlewood maximal
operator `M_u`.

## Main results

* `TauCeti.IsMuckenhouptAp.rpow_mul_meas_lt_uncenteredMaximalFunction_le`: the weighted
  weak-type `(p, p)` bound for `M_u` with `A_p` weights, with constant `D ^ (2 * p) * [w]_{A_p}`.
* `TauCeti.IsMuckenhouptA1.mul_meas_lt_uncenteredMaximalFunction_le`: the weighted
  weak-type `(1, 1)` bound for `M_u` with `A₁` weights, with constant `D ^ 2 * [w]_{A₁}`.

## References

* B. Muckenhoupt, *Weighted norm inequalities for the Hardy maximal function*, Trans. Amer.
  Math. Soc. **165** (1972), 207–226.
* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Springer GTM 249, 2014, §7.1.
* J. Duoandikoetxea, *Fourier Analysis*, AMS GSM 29, 2001, Chapter 7.
-/

public section

namespace TauCeti

open MeasureTheory Metric Set
open scoped ENNReal NNReal

section WeakType

variable {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [ENorm F] {μ : Measure X} {D : ℝ≥0} {p : ℝ} {w : X → ℝ≥0∞}

/-- Helper: a lower bound `t < ⨍⁻_B g` for a doubling measure forces `μ (4B) < ∞` and transfers
to `4B` with the factor `D ^ 2`. -/
private lemma le_mul_setLAverage_four_mul (hD : IsDoubling μ D) {g : X → ℝ≥0∞} {x : X} {r : ℝ}
    {t : ℝ≥0∞} (ht : t < ⨍⁻ z in ball x r, g z ∂μ) : 0 < r ∧ μ (ball x (4 * r)) ≠ ∞ ∧
      t ≤ (D : ℝ≥0∞) ^ 2 * ⨍⁻ z in ball x (4 * r), (ball x r).indicator g z ∂μ := by
  have hr := radius_pos_of_measure_ball_pos (measure_pos_of_lt_setLAverage ht)
  have hsub : ball x r ⊆ ball x (4 * r) := ball_subset_ball (by linarith)
  have hdoub : μ (ball x (4 * r)) ≤ (D : ℝ≥0∞) ^ 2 * μ (ball x r) := by
    rw [show (4 : ℝ) * r = 2 ^ 2 * r by ring]
    exact_mod_cast hD.measure_ball_two_pow_mul_le x r 2
  have hfin : μ (ball x r) ≠ ∞ := fun h ↦ by simp [setLAverage_eq, h] at ht
  have hfin4 := ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) hfin) hdoub
  have heq : ⨍⁻ z in ball x r, (ball x r).indicator g z ∂μ = ⨍⁻ z in ball x r, g z ∂μ := by
    rw [setLAverage_eq, setLAverage_eq, setLIntegral_indicator measurableSet_ball, inter_self]
  refine ⟨hr, hfin4, ht.le.trans ?_⟩
  rw [← heq]
  exact (setLAverage_le_div_mul_setLAverage_of_subset hsub hfin4).trans
    (mul_le_mul' (ENNReal.div_le_of_le_mul hdoub) le_rfl)

/-- **Weighted weak-type `(p, p)` inequality for `M_u` with `A_p` weights:** if `μ` is doubling
with constant `D` and `w ∈ A_p` (`1 < p`), then for every `f` and every `t : ℝ≥0∞`,
`t ^ p * w({M_u f > t}) ≤ D ^ (2 * p) * [w]_{A_p} * ∫ ‖f‖ₑ ^ p * w dμ`. -/
theorem IsMuckenhouptAp.rpow_mul_meas_lt_uncenteredMaximalFunction_le (hD : IsDoubling μ D)
    (hw : IsMuckenhouptAp μ p w) (f : X → F) (t : ℝ≥0∞) :
    t ^ p * (μ.withDensity w) {x | t < uncenteredMaximalFunction μ f x} ≤
      (D : ℝ≥0∞) ^ (2 * p) * muckenhouptApConst μ p w * ∫⁻ x, ‖f x‖ₑ ^ p * w x ∂μ := by
  have hp0 : 0 < p := one_pos.trans hw.one_lt
  rcases eq_or_ne t 0 with rfl | _
  · simp [ENNReal.zero_rpow_of_pos hp0]
  refine mul_meas_lt_uncenteredMaximalFunction_le_of_ball_bound (μ := μ) f t
    (fun y r ht ↦ ?_) (fun y r ht ↦ ?_)
  · obtain ⟨g, hgm, hgf, hgeq⟩ := exists_measurable_le_lintegral_eq (μ.restrict (ball y r)) (‖f ·‖ₑ)
    rw [setLAverage_eq, hgeq, ← setLAverage_eq] at ht
    obtain ⟨hr, hfin4, hle⟩ := le_mul_setLAverage_four_mul hD ht
    have hAp4 := hw.measure_mul_rpow_setLAverage_le (f := (ball y r).indicator g)
      (hgm.indicator measurableSet_ball).aemeasurable y (by positivity) hfin4
    have hrhs4 : ∫⁻ z in ball y (4 * r), ((ball y r).indicator g z) ^ p * w z ∂μ ≤
        ∫⁻ z in ball y r, ‖f z‖ₑ ^ p * w z ∂μ := by
      rw [show (fun z ↦ ((ball y r).indicator g z) ^ p * w z) =
            (ball y r).indicator (fun z ↦ g z ^ p * w z) by
          ext z; by_cases hz : z ∈ ball y r <;> simp [hz, ENNReal.zero_rpow_of_pos hp0],
        lintegral_indicator measurableSet_ball, Measure.restrict_restrict measurableSet_ball,
        inter_eq_left.2 (ball_subset_ball (by linarith))]
      exact lintegral_mono fun z ↦ by gcongr; exact hgf z
    have hpow := ENNReal.rpow_le_rpow hle hp0.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      Nat.cast_ofNat] at hpow
    calc t ^ p * (μ.withDensity w) (ball y (4 * r))
        ≤ ((D : ℝ≥0∞) ^ (2 * p) * (⨍⁻ z in ball y (4 * r), (ball y r).indicator g z ∂μ) ^ p)
            * (μ.withDensity w) (ball y (4 * r)) := by gcongr
      _ = (D : ℝ≥0∞) ^ (2 * p) * ((μ.withDensity w) (ball y (4 * r)) *
            (⨍⁻ z in ball y (4 * r), (ball y r).indicator g z ∂μ) ^ p) := by ring
      _ ≤ (D : ℝ≥0∞) ^ (2 * p) * muckenhouptApConst μ p w * ∫⁻ z in ball y r, ‖f z‖ₑ ^ p * w z ∂μ :=
          by rw [mul_assoc]; exact mul_le_mul' le_rfl (hAp4.trans (mul_le_mul' le_rfl hrhs4))
  · have hpos := measure_pos_of_lt_setLAverage ht
    exact (hw.withDensity_ball_pos y hpos.ne').trans_le
      (measure_mono (ball_subset_ball (by linarith [radius_pos_of_measure_ball_pos hpos])))

/-- **Weighted weak-type `(1, 1)` inequality for `M_u` with `A₁` weights:** if `μ` is doubling
with constant `D` and `w ∈ A₁`, then for every `f` and every `t`,
`t * w({M_u f > t}) ≤ D ^ 2 * [w]_{A₁} * ∫ ‖f‖ₑ * w dμ`. -/
theorem IsMuckenhouptA1.mul_meas_lt_uncenteredMaximalFunction_le
    (hD : IsDoubling μ D) (hw : IsMuckenhouptA1 μ w) (f : X → F) (t : ℝ≥0∞) :
    t * (μ.withDensity w) {x | t < uncenteredMaximalFunction μ f x} ≤
      (D : ℝ≥0∞) ^ 2 * muckenhouptA1Const μ w * ∫⁻ x, ‖f x‖ₑ * w x ∂μ := by
  rcases eq_or_ne t 0 with rfl | _
  · simp
  refine mul_meas_lt_uncenteredMaximalFunction_le_of_ball_bound (μ := μ) f t
    (fun y r ht ↦ ?_) (fun y r ht ↦ ?_)
  · obtain ⟨hr, hfin4, hle⟩ := le_mul_setLAverage_four_mul hD (g := fun z ↦ ‖f z‖ₑ) ht
    have hA1 := hw.measure_mul_setLAverage_le ((ball y r).indicator fun z ↦ ‖f z‖ₑ) y hfin4
    have hrhs4 : ∫⁻ z in ball y (4 * r), (ball y r).indicator (fun z ↦ ‖f z‖ₑ) z * w z ∂μ =
        ∫⁻ z in ball y r, ‖f z‖ₑ * w z ∂μ := by
      rw [show (fun z ↦ (ball y r).indicator (fun z ↦ ‖f z‖ₑ) z * w z) =
            (ball y r).indicator (fun z ↦ ‖f z‖ₑ * w z) by
          ext z; by_cases hz : z ∈ ball y r <;> simp [hz],
        lintegral_indicator measurableSet_ball, Measure.restrict_restrict measurableSet_ball,
        inter_eq_left.2 (ball_subset_ball (by linarith))]
    calc t * (μ.withDensity w) (ball y (4 * r))
        ≤ ((D : ℝ≥0∞) ^ 2 * ⨍⁻ z in ball y (4 * r),
            (ball y r).indicator (fun z ↦ ‖f z‖ₑ) z ∂μ) *
            (μ.withDensity w) (ball y (4 * r)) := 
          mul_le_mul' hle le_rfl
      _ = (D : ℝ≥0∞) ^ 2 * ((μ.withDensity w) (ball y (4 * r)) *
            ⨍⁻ z in ball y (4 * r), (ball y r).indicator (fun z ↦ ‖f z‖ₑ) z ∂μ) := by ring
      _ ≤ (D : ℝ≥0∞) ^ 2 * muckenhouptA1Const μ w * ∫⁻ z in ball y r, ‖f z‖ₑ * w z ∂μ := by
          rw [hrhs4] at hA1; rw [mul_assoc]; gcongr
  · have hpos := measure_pos_of_lt_setLAverage ht
    exact ((hw.isMuckenhouptAp one_lt_two).withDensity_ball_pos y hpos.ne').trans_le
      (measure_mono (ball_subset_ball (by linarith [radius_pos_of_measure_ball_pos hpos])))

end WeakType

end TauCeti
