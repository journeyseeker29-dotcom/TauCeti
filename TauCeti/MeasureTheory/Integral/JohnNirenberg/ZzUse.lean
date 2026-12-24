module

public import TauCeti.MeasureTheory.Integral.JohnNirenberg.Doubling

/-!
# Use test, throwaway
-/

public section

namespace TauCeti

open MeasureTheory Metric Set
open scoped ENNReal NNReal

#check @IsDoubling.measure_lt_enorm_sub_setAverage_ball_le_inv_two_pow
#check @IsDoubling.exists_measure_ball_le_pow_mul

/-- Next step of the roadmap: the exponential form with explicit constants. -/
theorem zz_exp {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure X} {D : ℝ≥0} (hD : IsDoubling μ D)
    {f : X → F} (hf : AEStronglyMeasurable f μ) (hfin : bmoSeminorm f μ ≠ ∞) (x₀ : X) (r₀ : ℝ)
    {s : ℝ} (hs : 0 ≤ s) {a : ℝ} (ha : 0 < a)
    (hab : 2 * D ^ 3 * (1 + D ^ 2) * (bmoSeminorm f μ).toReal ≤ a) :
    μ {x ∈ ball x₀ r₀ | s < ‖f x - ⨍ w in ball x₀ r₀, f w ∂μ‖} ≤
      ENNReal.ofReal (2 * Real.exp (-(Real.log 2 * s / a))) * μ (ball x₀ r₀) := by
  set N := ⌊s / a⌋₊
  have hNa : N * a ≤ s := (le_div_iff₀ ha).1 (Nat.floor_le (div_nonneg hs ha.le))
  have hβ : 2 * (D : ℝ≥0∞) ^ 3 * (1 + (D : ℝ≥0∞) ^ 2) * bmoSeminorm f μ ≤ ENNReal.ofReal a := by
    rw [← ENNReal.ofReal_toReal (show 2 * (D : ℝ≥0∞) ^ 3 * (1 + (D : ℝ≥0∞) ^ 2) *
      bmoSeminorm f μ ≠ ∞ by finiteness)]
    refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) hab)
    simp [ENNReal.toReal_mul, ENNReal.toReal_add]
  have hsub : {x ∈ ball x₀ r₀ | s < ‖f x - ⨍ w in ball x₀ r₀, f w ∂μ‖} ⊆
      {x ∈ ball x₀ r₀ | N * (2 * (D : ℝ≥0∞) ^ 3 * (1 + (D : ℝ≥0∞) ^ 2) * bmoSeminorm f μ) <
        ‖f x - ⨍ w in ball x₀ r₀, f w ∂μ‖ₑ} := by
    intro x hx
    refine ⟨hx.1, ?_⟩
    calc (N : ℝ≥0∞) * (2 * (D : ℝ≥0∞) ^ 3 * (1 + (D : ℝ≥0∞) ^ 2) * bmoSeminorm f μ)
        ≤ N * ENNReal.ofReal a := mul_le_mul_right hβ _
      _ = ENNReal.ofReal (N * a) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]
      _ < ENNReal.ofReal ‖f x - ⨍ w in ball x₀ r₀, f w ∂μ‖ :=
          (ENNReal.ofReal_lt_ofReal_iff (hs.trans_lt hx.2)).2 (hNa.trans_lt hx.2)
      _ = ‖f x - ⨍ w in ball x₀ r₀, f w ∂μ‖ₑ := ofReal_norm _
  have hlt : s / a < N + 1 := Nat.lt_floor_add_one _
  have hexp : (2 : ℝ)⁻¹ ^ N ≤ 2 * Real.exp (-(Real.log 2 * s / a)) := by
    calc (2 : ℝ)⁻¹ ^ N = Real.exp (-(N * Real.log 2)) := by
          rw [Real.exp_neg, Real.exp_natCast_mul, Real.exp_log two_pos, inv_pow]
      _ ≤ Real.exp (Real.log 2 + -(Real.log 2 * s / a)) := by
          refine Real.exp_le_exp.2 ?_
          have := mul_lt_mul_of_pos_left hlt (Real.log_pos one_lt_two)
          rw [mul_div_assoc]
          nlinarith
      _ = 2 * Real.exp (-(Real.log 2 * s / a)) := by rw [Real.exp_add, Real.exp_log two_pos]
  have hpow : (2⁻¹ : ℝ≥0∞) ^ N ≤ ENNReal.ofReal (2 * Real.exp (-(Real.log 2 * s / a))) := by
    have h2 : (2⁻¹ : ℝ≥0∞) ^ N = ENNReal.ofReal ((2 : ℝ)⁻¹ ^ N) := by
      rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos,
        ENNReal.ofReal_ofNat]
    exact h2.trans_le (ENNReal.ofReal_le_ofReal hexp)
  exact (measure_mono hsub).trans
    ((hD.measure_lt_enorm_sub_setAverage_ball_le_inv_two_pow hf x₀ r₀ N).trans
      (mul_le_mul_left hpow _))

/-- Special case: a function of zero seminorm agrees a.e. with its average on each ball. -/
example {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure X} {D : ℝ≥0} (hD : IsDoubling μ D)
    {f : X → F} (hf : AEStronglyMeasurable f μ) (h : bmoSeminorm f μ = 0) (x₀ : X) (r₀ : ℝ) :
    μ {x ∈ ball x₀ r₀ | 0 < ‖f x - ⨍ w in ball x₀ r₀, f w ∂μ‖ₑ} ≤ 2⁻¹ * μ (ball x₀ r₀) := by
  simpa [h] using hD.measure_lt_enorm_sub_setAverage_ball_le_inv_two_pow hf x₀ r₀ 1

end TauCeti
