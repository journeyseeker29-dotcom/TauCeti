/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.NormRpow.ScaleKernel
import TauCeti.MeasureTheory.Function.LpSeminorm.Count

/-! Throwaway use test. -/

public section

open MeasureTheory Metric
open scoped ENNReal

namespace TauCeti

#check @tsum_tsum_lintegral_lintegral_mul_mul_le_of_le_rpow_div
#check @tsum_tsum_lintegral_lintegral_mul_mul_le_of_le_pow_natAbs

/-- The `L²` form for complex entries with dyadic scales `r = 2 ^ (-min j k)`. -/
theorem use_dyadic_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {mu : Measure E}
    [mu.IsAddHaarMeasure] {δ ε A : ℝ} (hδ : 0 < δ) (hε : 0 < ε) {B : ℤ → ℤ → E → E → ℂ}
    (hB : ∀ j k x y, ‖B j k x y‖ ≤ A * (2 : ℝ) ^ (-(|((j - k : ℤ) : ℝ)| * ε)) *
      (((2 : ℝ) ^ (-min j k)) ^ δ /
        ((2 : ℝ) ^ (-min j k) + ‖x - y‖) ^ ((Module.finrank ℝ E : ℝ) + δ)))
    (f g : ℤ → E → ℝ≥0∞) :
    ∑' j, ∑' k, ∫⁻ x, ∫⁻ y, f j x * (‖B j k x y‖ₑ * g k y) ∂mu ∂mu ≤
      ENNReal.ofReal (A * ((1 + (2 : ℝ) ^ (-ε)) * (1 - (2 : ℝ) ^ (-ε))⁻¹) *
        (mu.real (ball (0 : E) 1) * (1 + (Module.finrank ℝ E : ℝ) / δ))) *
        (∑' j, eLpNorm (f j) 2 mu ^ 2) ^ (2⁻¹ : ℝ) *
        (∑' k, eLpNorm (g k) 2 mu ^ 2) ^ (2⁻¹ : ℝ) := by
  have hpow (m : ℤ) : (2 : ℝ) ^ (-(|(m : ℝ)| * ε)) = ((2 : ℝ) ^ (-ε)) ^ m.natAbs := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, Nat.cast_natAbs, Int.cast_abs]
    ring_nf
  have h := tsum_tsum_lintegral_lintegral_mul_mul_le_of_le_pow_natAbs (mu := mu) hδ
    (r := fun j k : ℤ ↦ (2 : ℝ) ^ (-min j k)) (fun _ _ ↦ by positivity) (A := A)
    (b := (2 : ℝ) ^ (-ε)) (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 hε))
    (a := fun j k x y ↦ ‖B j k x y‖ₑ)
    (fun j k ↦ ae_of_all _ fun x ↦ ae_of_all _ fun y ↦ by
      rw [← ofReal_norm, ← hpow]
      exact ENNReal.ofReal_le_ofReal (hB j k x y)) (p := 2) (q := 2) f g
  simpa [eLpNorm_count_eq_tsum] using h

end TauCeti
