/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.NNReal.Defs
public import Mathlib.MeasureTheory.Integral.Average
public import TauCeti.MeasureTheory.Covering.DyadicCubes.Basic
public import TauCeti.MeasureTheory.Integral.UncenteredMaximalFunction
public import TauCeti.MeasureTheory.Measure.Doubling

/-!
# The dyadic maximal function of a dyadic system and the uncentred maximal function

Let `𝒟` be a dyadic system on a pseudometric measurable space `X`. The dyadic maximal
function of `f : X → F` is the supremum
`⨆ k : ℤ, ⨍⁻ y in 𝒟.cube k (𝒟.centerOf k x), ‖f y‖ₑ ∂μ`
of the averages of `‖f‖ₑ` over the cubes containing `x`, one of each level.

## Main results

* `TauCeti.DyadicSystem.iSup_setLAverage_le_mul_uncenteredMaximalFunction`: if `μ` is doubling
  with constant `D`, then the supremum of the averages of `‖f‖ₑ` over the cubes containing `x`
  is at most `D (C₀ / c₀) ^ (log₂ D) * M_u f x`, at every `x`.

## References

* M. Christ, *A `T(b)` theorem with remarks on analytic capacity and the Cauchy integral*,
  Colloq. Math. 60/61 (1990), 601–628.
-/

public section

open MeasureTheory Metric
open scoped ENNReal NNReal

namespace TauCeti.DyadicSystem

variable {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X} [ENorm F]

/-- **Comparison with the uncentred maximal function.** Let `𝒟` be a dyadic system on a
pseudometric measurable space and `μ` a measure that is doubling with constant `D`. Then at every
`x`, the supremum of the averages of `‖f‖ₑ` over the cubes of `𝒟` containing `x` is at most
`D (C₀ / c₀) ^ (log₂ D)` times the uncentred maximal function of `f`. -/
theorem iSup_setLAverage_le_mul_uncenteredMaximalFunction (𝒟 : DyadicSystem X μ) {D : ℝ≥0}
    (hD : IsDoubling μ D) (f : X → F) (x : X) :
    ⨆ k : ℤ, ⨍⁻ y in 𝒟.cube k (𝒟.centerOf k x), ‖f y‖ₑ ∂μ ≤
      ENNReal.ofReal ((D : ℝ) * (𝒟.C₀ / 𝒟.c₀) ^ Real.logb 2 D) *
        uncenteredMaximalFunction μ f x := by
  set K : ℝ≥0∞ := ENNReal.ofReal ((D : ℝ) * (𝒟.C₀ / 𝒟.c₀) ^ Real.logb 2 D)
  refine iSup_le fun k ↦ ?_
  set z := 𝒟.centerOf k x
  have hx : x ∈ 𝒟.cube k z := 𝒟.mem_cube_centerOf k x
  have hδk : 0 < 𝒟.δ ^ k := 𝒟.δ_zpow_pos k
  have hxB : x ∈ ball z.val (𝒟.C₀ * 𝒟.δ ^ k) := 𝒟.cube_subset_ball k z hx
  have hratio : (𝒟.C₀ * 𝒟.δ ^ k) / (𝒟.c₀ * 𝒟.δ ^ k) = 𝒟.C₀ / 𝒟.c₀ := by
    rw [mul_div_mul_right _ _ hδk.ne']
  have hμ : μ (ball z.val (𝒟.C₀ * 𝒟.δ ^ k)) ≤ K * μ (𝒟.cube k z) := by
    calc μ (ball z.val (𝒟.C₀ * 𝒟.δ ^ k))
        ≤ K * μ (ball z.val (𝒟.c₀ * 𝒟.δ ^ k)) := by
          simpa only [K, hratio] using
            hD.measure_ball_le_mul_div_rpow_logb_mul z.val (mul_pos 𝒟.c₀_pos hδk)
              (mul_le_mul_of_nonneg_right 𝒟.c₀_le_C₀ hδk.le)
      _ ≤ K * μ (𝒟.cube k z) := by gcongr; exact 𝒟.ball_subset_cube k z
  refine le_trans ?_ (mul_le_mul_right (setLAverage_le_uncenteredMaximalFunction μ f hxB) K)
  rcases eq_or_ne (μ (𝒟.cube k z)) ∞ with htop | hfin
  · rw [setLAverage_eq, htop, ENNReal.div_top]; exact zero_le
  rcases eq_or_ne (μ (𝒟.cube k z)) 0 with hzero | hpos
  · rw [setLAverage_eq, setLIntegral_measure_zero (𝒟.cube k z) (fun y ↦ ‖f y‖ₑ) hzero,
      ENNReal.zero_div]
    exact zero_le
  have hBfin : μ (ball z.val (𝒟.C₀ * 𝒟.δ ^ k)) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hμ
  have hBpos : μ (ball z.val (𝒟.C₀ * 𝒟.δ ^ k)) ≠ 0 :=
    ((pos_iff_ne_zero.2 hpos).trans_le (measure_mono (𝒟.cube_subset_ball k z))).ne'
  rw [setLAverage_eq, setLAverage_eq, ENNReal.div_le_iff hpos hfin, mul_assoc]
  calc ∫⁻ y in 𝒟.cube k z, ‖f y‖ₑ ∂μ
      ≤ ∫⁻ y in ball z.val (𝒟.C₀ * 𝒟.δ ^ k), ‖f y‖ₑ ∂μ :=
        lintegral_mono_set (𝒟.cube_subset_ball k z)
    _ = (∫⁻ y in ball z.val (𝒟.C₀ * 𝒟.δ ^ k), ‖f y‖ₑ ∂μ) *
          (μ (ball z.val (𝒟.C₀ * 𝒟.δ ^ k)) /
            μ (ball z.val (𝒟.C₀ * 𝒟.δ ^ k))) := by
        rw [ENNReal.div_self hBpos hBfin, mul_one]
    _ ≤ (∫⁻ y in ball z.val (𝒟.C₀ * 𝒟.δ ^ k), ‖f y‖ₑ ∂μ) *
          ((K * μ (𝒟.cube k z)) / μ (ball z.val (𝒟.C₀ * 𝒟.δ ^ k))) := by gcongr
    _ = K * ((∫⁻ y in ball z.val (𝒟.C₀ * 𝒟.δ ^ k), ‖f y‖ₑ ∂μ) /
          μ (ball z.val (𝒟.C₀ * 𝒟.δ ^ k)) * μ (𝒟.cube k z)) := by
        simp only [div_eq_mul_inv]; ring

end TauCeti.DyadicSystem
