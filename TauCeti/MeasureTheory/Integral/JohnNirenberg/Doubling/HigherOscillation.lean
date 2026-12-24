/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.BoundedMeanOscillation.Lp
public import TauCeti.MeasureTheory.Measure.Doubling
import Mathlib.Probability.Moments.IntegrableExpMul
import TauCeti.MeasureTheory.Integral.Average.Oscillation
import TauCeti.MeasureTheory.Integral.JohnNirenberg.Doubling.ExponentialAverage

/-!
# Mean oscillation of every order on doubling spaces

Let `μ` be a doubling measure with constant `D` on a pseudometric Borel space `X`, and let `f` be an
almost everywhere strongly measurable function on `X` with values in a real normed space. By the
John–Nirenberg inequality, for every `0 < q` the average of `‖f - f_B‖ ^ q` over every ball `B` is
at most a constant times `‖f‖_{BMO} ^ q`, with a constant that depends only on `D` and `q`. So
`‖f‖_{BMO^q} ≤ C(D, q) ‖f‖_{BMO}`. For `1 ≤ q` the converse `‖f‖_{BMO} ≤ ‖f‖_{BMO^q}` is
`TauCeti.bmoSeminorm_le_bmoSeminormLp`, and the two seminorms are equivalent.

For balls of the sup distance on `ℝⁿ`, that is, for cubes, the bound of the averages, with a
constant that depends on `n`, is in
`TauCeti.MeasureTheory.Integral.JohnNirenberg.HigherOscillation`.

## Main results

* `TauCeti.IsDoubling.setLAverage_enorm_sub_setAverage_rpow_le`:
  `⨍_B ‖f - f_B‖ ^ q ≤ 2 (6 D³ (1 + D²) q / log 2) ^ q ‖f‖_{BMO} ^ q`.
* `TauCeti.IsDoubling.bmoSeminormLp_le_mul_bmoSeminorm`:
  `‖f‖_{BMO^q} ≤ 2 ^ (1 / q) (6 D³ (1 + D²) q / log 2) ‖f‖_{BMO}`.

## References

* F. John and L. Nirenberg, *On functions of bounded mean oscillation*, Comm. Pure Appl. Math.
  **14** (1961), 415–426.
* S. M. Buckley, *Inequalities of John–Nirenberg type in doubling spaces*, J. Anal. Math. **79**
  (1999), 215–240.
-/

public section

namespace TauCeti.IsDoubling

open MeasureTheory Metric
open scoped ENNReal NNReal

variable {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure X} {D : ℝ≥0} {f : X → F} {q : ℝ}

/-- **Higher mean oscillations on doubling spaces.** Let `μ` be a doubling measure with constant `D`
on a pseudometric Borel space, and let `f` be almost everywhere strongly measurable with values in a
real normed space. Then for every `0 < q` and every ball `B`,

`⨍_B ‖f - f_B‖ ^ q ≤ 2 (6 D³ (1 + D²) q / log 2) ^ q ‖f‖_{BMO} ^ q`. -/
theorem setLAverage_enorm_sub_setAverage_rpow_le (hD : IsDoubling μ D)
    (hf : AEStronglyMeasurable f μ) (hq : 0 < q) (x₀ : X) (r₀ : ℝ) :
    ⨍⁻ x in ball x₀ r₀, ‖f x - ⨍ y in ball x₀ r₀, f y ∂μ‖ₑ ^ q ∂μ ≤
      ENNReal.ofReal (2 * (6 * D ^ 3 * (1 + D ^ 2) * q / Real.log 2) ^ q) *
        bmoSeminorm f μ ^ q := by
  set B := ball x₀ r₀
  rcases eq_or_ne (μ B) 0 with h0 | h0
  · simp [Measure.restrict_eq_zero.2 h0]
  rcases eq_or_ne (μ B) ∞ with htop | htop
  · simp [setLAverage_eq, htop]
  have hD0 : 0 < D := one_pos.trans_le <| not_lt.1 fun h ↦
    (hD.measure_ball_eq_zero_or_top_of_lt_one h x₀ r₀).elim h0 htop
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  set K : ℝ := 6 * D ^ 3 * (1 + D ^ 2)
  have hK : 0 < K := by positivity
  rcases eq_or_ne (bmoSeminorm f μ) ∞ with hMtop | hMtop
  · rw [hMtop, ENNReal.top_rpow_of_pos hq,
      ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
    exact le_top
  rcases eq_or_ne (bmoSeminorm f μ) 0 with hM0 | hM0
  · -- If the seminorm vanishes, then `f = f_B` almost everywhere on `B`.
    have hB := ae_restrict_eq_setAverage_of_setLAverage_enorm_sub_setAverage_eq_zero
      hf.restrict htop (nonpos_iff_eq_zero.1
        ((setLAverage_enorm_sub_setAverage_le_bmoSeminorm f μ x₀ r₀).trans hM0.le))
    refine (laverage_congr (g := fun _ ↦ 0) (hB.mono fun x hx ↦ ?_)).trans_le (by simp)
    simp [hx, B, ENNReal.zero_rpow_of_pos hq]
  lift bmoSeminorm f μ to ℝ≥0 using hMtop with M hM
  have hMpos : 0 < (M : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 (by simpa using hM0))
  -- The exponential average at the rate `σ` with `K σ M = log 2` is at most `2`.
  set σ : ℝ := Real.log 2 / (K * M)
  have hσ : 0 < σ := by positivity
  have hexp := hD.setLAverage_exp_mul_norm_sub_setAverage_ball_le_two hf hM.ge (σ := σ)
    (by simp only [σ, K]; field_simp; rfl) x₀ r₀
  have hqσ : q / σ = K * q / Real.log 2 * M := by
    simp only [σ]
    field_simp
  calc ⨍⁻ x in B, ‖f x - ⨍ y in B, f y ∂μ‖ₑ ^ q ∂μ
      ≤ ⨍⁻ x in B, ENNReal.ofReal ((q / σ) ^ q) *
          ENNReal.ofReal (Real.exp (σ * ‖f x - ⨍ y in B, f y ∂μ‖)) ∂μ := by
        refine laverage_mono_ae (.of_forall fun x ↦ ?_)
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le,
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        simpa only [abs_norm, abs_of_pos hσ] using
          ProbabilityTheory.rpow_abs_le_mul_exp_abs ‖f x - ⨍ y in B, f y ∂μ‖ hq.le hσ.ne'
    _ ≤ ENNReal.ofReal ((q / σ) ^ q) * 2 := by
        rw [laverage_const_mul ENNReal.ofReal_ne_top]
        gcongr
    _ = ENNReal.ofReal (2 * (K * q / Real.log 2) ^ q) * (M : ℝ≥0∞) ^ q := by
        rw [hqσ, Real.mul_rpow (by positivity) M.coe_nonneg, ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_rpow_of_nonneg M.coe_nonneg hq.le, ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
        ring

/-- **The `BMO^q` seminorm on doubling spaces is at most a multiple of the BMO seminorm.** Let `μ`
be a doubling measure with constant `D` on a pseudometric Borel space, and let `f` be almost
everywhere strongly measurable with values in a real normed space. Then for every `0 < q`,

`‖f‖_{BMO^q} ≤ 2 ^ (1 / q) (6 D³ (1 + D²) q / log 2) ‖f‖_{BMO}`.

For `1 ≤ q` the reverse bound `TauCeti.bmoSeminorm_le_bmoSeminormLp` has constant `1`. -/
theorem bmoSeminormLp_le_mul_bmoSeminorm (hD : IsDoubling μ D) (hf : AEStronglyMeasurable f μ)
    (hq : 0 < q) :
    bmoSeminormLp f q μ ≤
      ENNReal.ofReal (2 ^ q⁻¹ * (6 * D ^ 3 * (1 + D ^ 2) * q / Real.log 2)) * bmoSeminorm f μ := by
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine (bmoSeminormLp_le_iff_rpow hq).2 fun x₀ r₀ ↦
    (hD.setLAverage_enorm_sub_setAverage_rpow_le hf hq x₀ r₀).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ENNReal.ofReal_rpow_of_nonneg (by positivity) hq.le,
    Real.mul_rpow (by positivity) (by positivity), Real.rpow_inv_rpow zero_le_two hq.ne']

end TauCeti.IsDoubling
