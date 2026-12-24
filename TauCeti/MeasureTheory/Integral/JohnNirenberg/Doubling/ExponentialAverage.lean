/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.JohnNirenberg.Doubling
import TauCeti.MeasureTheory.Integral.LayerCake

/-!
# Exponential averages of functions of bounded mean oscillation on doubling spaces

Let `μ` be a doubling measure with constant `D` on a pseudometric Borel space `X`, and let `f` be an
almost everywhere strongly measurable function on `X`, with values in a real normed space, such that
`‖f‖_{BMO} ≤ M`. The geometric form of the John–Nirenberg inequality
(`TauCeti.IsDoubling.measure_lt_enorm_sub_setAverage_ball_le_inv_two_pow`) gives the exponential
tail bound

`μ {x ∈ B : ‖f x - f_B‖ > s} ≤ 2 exp (-c s) μ(B)`, `c = log 2 / (2 D³ (1 + D²) M)`,

on every ball `B`. Integrating it by the layer-cake formula gives `⨍_B exp (σ ‖f - f_B‖) ≤ 2` as
soon as `σ ≤ c / 3`. The constants depend only on `D`. For cubes in `ℝⁿ` the same two results, with
constants that depend on `n`, are in
`TauCeti.MeasureTheory.Integral.JohnNirenberg.ExponentialAverage`.

## Main results

* `TauCeti.IsDoubling.measure_lt_norm_sub_setAverage_ball_le`: the exponential tail bound.
* `TauCeti.IsDoubling.setLAverage_exp_mul_norm_sub_setAverage_ball_le_two`: the exponential average
  over every ball is at most `2` when `6 D³ (1 + D²) σ M ≤ log 2`.

## References

* F. John and L. Nirenberg, *On functions of bounded mean oscillation*, Comm. Pure Appl. Math.
  **14** (1961), 415–426.
* S. M. Buckley, *Inequalities of John–Nirenberg type in doubling spaces*, J. Anal. Math. **79**
  (1999), 215–240.
-/

public section

namespace TauCeti.IsDoubling

open MeasureTheory Metric Set
open scoped ENNReal NNReal

variable {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure X} {D : ℝ≥0} {f : X → F}

/-- **The John–Nirenberg inequality on doubling spaces.** Let `μ` be a doubling measure with
constant `D` on a pseudometric Borel space, and let `f` be almost everywhere strongly measurable
with values in a real normed space and `‖f‖_{BMO} ≤ M`. Then for every ball `B` and every `s`,

`μ {x ∈ B : ‖f x - f_B‖ > s} ≤ 2 exp (-(log 2) s / (2 D³ (1 + D²) M)) μ(B)`.

If `D³ M = 0`, the exponential is `1`, by the convention `s / 0 = 0`. -/
theorem measure_lt_norm_sub_setAverage_ball_le (hD : IsDoubling μ D)
    (hf : AEStronglyMeasurable f μ) {M : ℝ≥0} (hM : bmoSeminorm f μ ≤ M) (x₀ : X) (r₀ s : ℝ) :
    μ {x ∈ ball x₀ r₀ | s < ‖f x - ⨍ y in ball x₀ r₀, f y ∂μ‖} ≤
      ENNReal.ofReal (2 * Real.exp (-(Real.log 2 * s / (2 * D ^ 3 * (1 + D ^ 2) * M)))) *
        μ (ball x₀ r₀) := by
  set a : ℝ≥0 := 2 * D ^ 3 * (1 + D ^ 2) * M with ha
  have haR : (2 * D ^ 3 * (1 + D ^ 2) * M : ℝ) = a := by simp [ha]
  rw [haR]
  set N := ⌊s / a⌋₊
  -- The set lies in the superlevel set at `N a ≤ s`, of measure at most `2⁻ᴺ μ(B)`.
  have hN : μ {x ∈ ball x₀ r₀ | s < ‖f x - ⨍ y in ball x₀ r₀, f y ∂μ‖} ≤
      2⁻¹ ^ N * μ (ball x₀ r₀) := by
    rcases le_or_gt s 0 with hs | hs
    · rw [show N = 0 from Nat.floor_of_nonpos (div_nonpos_of_nonpos_of_nonneg hs a.2), pow_zero,
        one_mul]
      exact measure_mono (sep_subset _ _)
    refine (measure_mono fun x hx ↦ ⟨hx.1, ?_⟩).trans
      (hD.measure_lt_enorm_sub_setAverage_ball_le_inv_two_pow hf x₀ r₀ N)
    calc (N : ℝ≥0∞) * (2 * (D : ℝ≥0∞) ^ 3 * (1 + (D : ℝ≥0∞) ^ 2) * bmoSeminorm f μ)
        ≤ N * a := by
          rw [ha]
          push_cast
          gcongr
      _ = ENNReal.ofReal (N * a) := by
          rw [ENNReal.ofReal_mul N.cast_nonneg, ENNReal.ofReal_natCast, ENNReal.ofReal_coe_nnreal]
      _ ≤ ENNReal.ofReal s := ENNReal.ofReal_le_ofReal
          (mul_le_of_le_div₀ hs.le a.2 (Nat.floor_le (div_nonneg hs.le a.2)))
      _ < ENNReal.ofReal ‖f x - ⨍ y in ball x₀ r₀, f y ∂μ‖ :=
          (ENNReal.ofReal_lt_ofReal_iff (hs.trans hx.2)).2 hx.2
      _ = ‖f x - ⨍ y in ball x₀ r₀, f y ∂μ‖ₑ := ofReal_norm _
  refine hN.trans (mul_le_mul_left ?_ _)
  -- Since `s / a < N + 1`, `2⁻ᴺ ≤ 2 exp (-(log 2) s / a)`.
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos two_pos,
    ← ENNReal.ofReal_pow (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (2 : ℝ)⁻¹ ^ N = Real.exp (-(N * Real.log 2)) := by
        rw [Real.exp_neg, Real.exp_natCast_mul, Real.exp_log two_pos, inv_pow]
    _ ≤ Real.exp (Real.log 2 + -(Real.log 2 * s / a)) := by
        refine Real.exp_le_exp.2 ?_
        have := mul_lt_mul_of_pos_left (Nat.lt_floor_add_one (s / a)) (Real.log_pos one_lt_two)
        rw [mul_div_assoc]
        linarith
    _ = 2 * Real.exp (-(Real.log 2 * s / a)) := by rw [Real.exp_add, Real.exp_log two_pos]

/-- **Exponential integrability of functions of bounded mean oscillation on doubling spaces.** Let
`μ` be a doubling measure with constant `D` on a pseudometric Borel space, and let `f` be almost
everywhere strongly measurable with values in a real normed space and `‖f‖_{BMO} ≤ M`. If
`6 D³ (1 + D²) σ M ≤ log 2`, then `⨍_B exp (σ ‖f - f_B‖) ≤ 2` for every ball `B`. -/
theorem setLAverage_exp_mul_norm_sub_setAverage_ball_le_two (hD : IsDoubling μ D)
    (hf : AEStronglyMeasurable f μ) {M : ℝ≥0} (hM : bmoSeminorm f μ ≤ M) {σ : ℝ}
    (hσ : 6 * D ^ 3 * (1 + D ^ 2) * σ * M ≤ Real.log 2) (x₀ : X) (r₀ : ℝ) :
    ⨍⁻ x in ball x₀ r₀, ENNReal.ofReal (Real.exp (σ * ‖f x - ⨍ y in ball x₀ r₀, f y ∂μ‖)) ∂μ ≤
      2 := by
  set B := ball x₀ r₀
  rcases eq_or_ne (μ B) 0 with h0 | h0
  · simp [Measure.restrict_eq_zero.2 h0]
  rcases eq_or_ne (μ B) ∞ with htop | htop
  · simp [setLAverage_eq, htop]
  rw [setLAverage_eq, ENNReal.div_le_iff h0 htop]
  rcases le_or_gt σ 0 with hσ0 | hσ0
  · -- For `σ ≤ 0` the integrand is at most `1`.
    calc _ ≤ ∫⁻ _ in B, 1 ∂μ := lintegral_mono fun x ↦ ENNReal.ofReal_le_one.2
            (Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg hσ0 (norm_nonneg _)))
      _ = μ B := setLIntegral_one B
      _ ≤ 2 * μ B := le_mul_of_one_le_left' one_le_two
  have hD0 : 0 < D := one_pos.trans_le <| not_lt.1 fun h ↦
    (hD.measure_ball_eq_zero_or_top_of_lt_one h x₀ r₀).elim h0 htop
  -- Replace `M` by the largest admissible bound `M'`, for which the tails decay at the rate `3 σ`.
  set K : ℝ := 6 * D ^ 3 * (1 + D ^ 2)
  have hK : 0 < K := by positivity
  set M' : ℝ := Real.log 2 / (K * σ)
  have hM' : 0 < M' := div_pos (Real.log_pos one_lt_two) (by positivity)
  have hMM' : bmoSeminorm f μ ≤ M'.toNNReal := by
    refine hM.trans (ENNReal.coe_le_coe.2 ((Real.le_toNNReal_iff_coe_le hM'.le).2 ?_))
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hrate (s : ℝ) : Real.log 2 * s / (2 * D ^ 3 * (1 + D ^ 2) * M') = 3 * σ * s := by
    have := (Real.log_pos one_lt_two).ne'
    simp only [M', K]
    field_simp
    ring
  have hexp := Filter.EventuallyLE.lintegral_exp_mul_le_of_measure_lt_le (ν := μ.restrict B)
    (g := fun x ↦ ‖f x - ⨍ y in B, f y ∂μ‖) (ae_of_all _ fun _ ↦ norm_nonneg _)
    (hf.restrict.sub aestronglyMeasurable_const).norm.aemeasurable
    (a := 2 * μ B) (c := 3 * σ) (σ := σ) (by linarith) fun s _ ↦ by
      rw [Measure.restrict_apply' measurableSet_ball, inter_comm]
      refine (hD.measure_lt_norm_sub_setAverage_ball_le hf hMM' x₀ r₀ s).trans_eq ?_
      rw [Real.coe_toNNReal _ hM'.le, hrate, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
      ring
  refine hexp.trans_eq ?_
  rw [Measure.restrict_apply_univ, show σ / (3 * σ - σ) = 2⁻¹ by field_simp; ring,
    ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat, mul_right_comm,
    ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul, two_mul]

end TauCeti.IsDoubling
