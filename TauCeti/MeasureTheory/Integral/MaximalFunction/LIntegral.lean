/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.MaximalFunction

/-!
# Lintegral corollaries of the Hardy–Littlewood maximal function

This file records lintegral bounds derived from the centred Hardy–Littlewood maximal function
`TauCeti.maximalFunction`:

* `TauCeti.setLIntegral_rpow_ball_le_measure_mul_maximalFunction`: for `0 ≤ s`, the `s`-th root
  of the `s`-th power lintegral of `‖f‖ₑ` over a ball `B(x, r)` of finite measure is at most
  `μ(B(x, r)) ^ s⁻¹ * M(‖f‖ₑ ^ s)(x) ^ s⁻¹`.
* `TauCeti.lintegral_maximalFunction_rpow_rpow_inv_le`: for `0 < q < r`, the `Lʳ` lintegral of
  `(M(‖f‖ₑ ^ q)) ^ q⁻¹` is bounded by `maximalFunctionConst n (r / q) ^ r⁻¹ * (∫⁻ ‖f‖ₑ ^ r) ^ r⁻¹`.
* `TauCeti.lintegral_maximalFunction_rpow_rpow_inv_le_eLpNorm`: the same bound with
  `eLpNorm f (ENNReal.ofReal r) μ` on the right-hand side.
-/

public section

namespace TauCeti

open _root_.MeasureTheory Metric Module
open scoped ENNReal

/-- For `0 ≤ s`, the `s`-th root of `∫⁻ y in ball x r, ‖f y‖ₑ ^ s ∂μ` on a ball of finite
measure is at most `μ (ball x r) ^ s⁻¹` times the `s`-th root of the maximal function of
`‖f‖ₑ ^ s` at its centre `x`. -/
theorem setLIntegral_rpow_ball_le_measure_mul_maximalFunction {X F : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [ENorm F] {μ : Measure X} {f : X → F} {x : X} {r s : ℝ}
    (hs : 0 ≤ s) (hμ : μ (ball x r) ≠ ∞) :
    (∫⁻ y in ball x r, ‖f y‖ₑ ^ s ∂μ) ^ s⁻¹ ≤
      μ (ball x r) ^ s⁻¹ * maximalFunction μ (fun y => ‖f y‖ₑ ^ s) x ^ s⁻¹ := by
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hs)]
  gcongr
  simpa only [eNorm_eq_self] using
    setLIntegral_ball_le_measure_mul_maximalFunction (f := fun y => ‖f y‖ₑ ^ s)
      (μ := μ) (x := x) (r := r) hμ

/-- **The `Lʳ` lintegral maximal inequality for `M_q f = (M (‖f‖ₑ ^ q)) ^ q⁻¹`.**
For `0 < q < r`, the `Lʳ` lintegral of `(M (‖f‖ₑ ^ q)) ^ q⁻¹` is bounded by
`maximalFunctionConst n (r / q) ^ r⁻¹ * (∫⁻ x, ‖f x‖ₑ ^ r ∂μ) ^ r⁻¹`. -/
theorem lintegral_maximalFunction_rpow_rpow_inv_le {E F : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [BorelSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ENorm F] (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → F} (hf : AEMeasurable (fun x => ‖f x‖ₑ) μ) {q r : ℝ} (hq : 0 < q) (hqr : q < r) :
    (∫⁻ x, (maximalFunction μ (fun y => ‖f y‖ₑ ^ q) x ^ q⁻¹) ^ r ∂μ) ^ r⁻¹ ≤
      maximalFunctionConst (finrank ℝ E) (r / q) ^ r⁻¹ * (∫⁻ x, ‖f x‖ₑ ^ r ∂μ) ^ r⁻¹ := by
  have hr : 0 < r := hq.trans hqr
  have hM := lintegral_rpow_maximalFunction_le μ (f := fun y => ‖f y‖ₑ ^ q)
    (by simpa only [eNorm_eq_self] using hf.pow_const q) ((one_lt_div hq).2 hqr)
  simp only [eNorm_eq_self, ← ENNReal.rpow_mul, mul_div_cancel₀ _ hq.ne'] at hM
  simp only [← ENNReal.rpow_mul, inv_mul_eq_div]
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hr.le)]
  exact ENNReal.rpow_le_rpow hM (inv_nonneg.2 hr.le)

/-- **The `Lʳ` lintegral maximal inequality for `M_q f = (M (‖f‖ₑ ^ q)) ^ q⁻¹` against `eLpNorm`.**
For `0 < q < r`, the `Lʳ` lintegral of `(M (‖f‖ₑ ^ q)) ^ q⁻¹` is bounded by
`maximalFunctionConst n (r / q) ^ r⁻¹ * eLpNorm f (ENNReal.ofReal r) μ`. -/
theorem lintegral_maximalFunction_rpow_rpow_inv_le_eLpNorm {E F : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [BorelSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace F] [ENorm F] (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → F} (hf : AEMeasurable (fun x => ‖f x‖ₑ) μ) {q r : ℝ} (hq : 0 < q) (hqr : q < r) :
    (∫⁻ x, (maximalFunction μ (fun y => ‖f y‖ₑ ^ q) x ^ q⁻¹) ^ r ∂μ) ^ r⁻¹ ≤
      maximalFunctionConst (finrank ℝ E) (r / q) ^ r⁻¹ * eLpNorm f (ENNReal.ofReal r) μ := by
  have hr : 0 < r := hq.trans hqr
  have h := eLpNorm_maximalFunction_rpow_rpow_inv_le μ hf (p := ENNReal.ofReal r) hq
    (by simpa [ENNReal.toReal_ofReal hr.le] using hqr)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hr).ne' ENNReal.ofReal_ne_top
    ((measurable_maximalFunction μ _).pow_const _).aestronglyMeasurable,
    ENNReal.toReal_ofReal hr.le, one_div] at h
  simpa only [eNorm_eq_self] using h

end TauCeti
