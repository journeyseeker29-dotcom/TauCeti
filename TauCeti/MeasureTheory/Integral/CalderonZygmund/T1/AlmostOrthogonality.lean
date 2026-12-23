/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.CalderonZygmund.T1.Frame

/-!
# Center subtraction by wavelet cancellation for the `T(1)` Theorem

This file records the zero-mean center-subtraction cancellation identity used in the
David–Journé almost-orthogonality estimates and its specialization to `dyadicWaveletAt`.

## Main results

* `TauCeti.integral_sub_right_const_mul_eq`: subtracting a constant `c` from `f v` inside
  `∫ v, f v * ψ v ∂μ` leaves the integral unchanged whenever `ψ` is integrable with mean zero.
* `TauCeti.integral_kernel_dyadicWaveletAt_sub_center`: specialization to `dyadicWaveletAt k y`.
-/

public section

open MeasureTheory

namespace TauCeti

/-- Subtracting a constant `c` from `f v` inside `∫ v, f v * ψ v ∂μ` leaves the integral
unchanged whenever `ψ` is integrable with `∫ v, ψ v ∂μ = 0`. -/
theorem integral_sub_right_const_mul_eq
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f ψ : α → ℂ) (c : ℂ) (hψ : Integrable ψ μ) (hzero : ∫ v, ψ v ∂μ = 0) :
    ∫ v, f v * ψ v ∂μ = ∫ v, (f v - c) * ψ v ∂μ := by
  have hsub : (fun v ↦ (f v - c) * ψ v) = fun v ↦ f v * ψ v - c * ψ v := by
    ext v; ring
  have hint2 : Integrable (fun v ↦ c * ψ v) μ := hψ.const_mul c
  rw [hsub]
  by_cases hint1 : Integrable (fun v ↦ f v * ψ v) μ
  · have hcz : ∫ v, c * ψ v ∂μ = 0 := by rw [integral_const_mul, hzero, mul_zero]
    rw [integral_sub hint1 hint2, hcz, sub_zero]
  · have hnot : ¬ Integrable (fun v ↦ f v * ψ v - c * ψ v) μ :=
      fun h => hint1 (by simpa [Pi.add_def, sub_add_cancel] using h.add hint2)
    rw [integral_undef hint1, integral_undef hnot]

/-- Subtracting `K u y` inside the `v`-integral leaves `∫ v, K u v * dyadicWaveletAt k y v`
unchanged because `∫ v, dyadicWaveletAt k y v = 0`. -/
theorem integral_kernel_dyadicWaveletAt_sub_center
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (K : V → V → ℂ) (k : ℤ) (y u : V) :
    (∫ v, K u v * dyadicWaveletAt k y v) =
      ∫ v, (K u v - K u y) * dyadicWaveletAt k y v :=
  integral_sub_right_const_mul_eq (K u) (dyadicWaveletAt k y) (K u y)
    ((dyadicWaveletAt k y).integrable (μ := volume)) (integral_dyadicWaveletAt k y)

end TauCeti
