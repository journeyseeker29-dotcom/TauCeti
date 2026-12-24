module

public import TauCeti.Analysis.Distribution.SchwartzSpace.MaximalFunction
public import Mathlib.Analysis.Fourier.Convolution

/-!
# The discrete Carleson embedding for squares
-/

public section

open MeasureTheory Metric Module SchwartzMap ContinuousLinearMap
open scoped ENNReal NNReal

/-- P2 as written in the list of pieces. -/
theorem use_P2 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (Φ : 𝓢(V, ℂ)) :
    ∃ C : ℝ≥0, ∀ {b : ℤ → V → ℂ} {A : ℝ≥0}, (∀ j, AEStronglyMeasurable (b j)) →
      (∀ (x₀ : V) (r : ℝ), 0 < r → ∀ s : Finset ℤ, (∀ j ∈ s, (2 : ℝ) ^ (-j) ≤ r) →
        ∑ j ∈ s, ∫⁻ x in ball x₀ r, ‖b j x‖ₑ ^ 2 ≤
          (A : ℝ≥0∞) ^ 2 * ENNReal.ofReal (r ^ finrank ℝ V)) →
      ∀ f : 𝓢(V, ℂ), ∑' j : ℤ, ∫⁻ x, ‖b j x‖ₑ ^ 2 * ‖convolution (lsmul ℂ ℂ)
        (|((2 : ℝ) ^ j) ^ finrank ℝ V| • Φ.dilate (zpow_ne_zero j two_ne_zero)) f x‖ₑ ^ 2 ≤
          C * A ^ 2 * eLpNorm f 2 ^ 2 := by
  obtain ⟨C, hC⟩ :=
    Φ.exists_tsum_lintegral_mul_eNorm_convolution_dilate_rpow_le (F := ℂ) volume one_lt_two
  have hv0 : volume (ball (0 : V) 1) ≠ 0 := (measure_ball_pos _ _ one_pos).ne'
  have hvt : volume (ball (0 : V) 1) ≠ ∞ := measure_ball_lt_top.ne
  refine ⟨C * (volume (ball (0 : V) 1))⁻¹.toNNReal, fun {b A} hb hA f ↦ ?_⟩
  have h := hC (a := fun j x ↦ ‖b j x‖ₑ ^ 2) (A := (A : ℝ≥0∞) ^ 2 * (volume (ball (0 : V) 1))⁻¹)
    (fun j ↦ (hb j).eNorm.pow_const 2) (fun x r s hs ↦ ?_)
    f.continuous.aestronglyMeasurable.eNorm
  · simp only [ENNReal.rpow_two, ← convolution_apply] at h
    have h2 : ∫⁻ x, ‖f x‖ₑ ^ 2 = eLpNorm f 2 ^ 2 := by
      have h3 := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (μ := (volume : Measure V)) two_ne_zero
        f.continuous.aestronglyMeasurable
      simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_two] at h3
      exact h3.symm
    rw [h2] at h
    refine h.trans_eq ?_
    rw [ENNReal.coe_mul, ENNReal.coe_toNNReal (ENNReal.inv_ne_top.2 hv0)]
    ring
  · rcases s.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
    · simp
    · have hr : 0 < r := (zpow_pos two_pos _).trans (hs j hj)
      refine (hA x r hr s fun j hj ↦ (hs j hj).le).trans_eq ?_
      rw [Measure.addHaar_ball_of_pos volume x hr, mul_assoc,
        mul_left_comm _ (ENNReal.ofReal _), ENNReal.inv_mul_cancel hv0 hvt, mul_one]
