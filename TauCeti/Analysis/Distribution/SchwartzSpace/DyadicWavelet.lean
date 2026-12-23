/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.SchwartzSpace.Dilation
public import TauCeti.Analysis.Distribution.SchwartzSpace.RadialWavelet
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Compactly supported radial dyadic wavelets

From `TauCeti.normalizedRadialBump` (`φ₁`) on a finite-dimensional real inner product space `V`
with `n = Module.finrank ℝ V`, we build the smooth compactly supported even mean-zero wavelet
`TauCeti.dyadicWavelet` `ψ = φ₁ - 2⁻ⁿ φ₁(2⁻¹ • ·)`, supported in `closedBall 0 1`, using
`SchwartzMap.dilate`. Unlike `TauCeti.calderonWavelet`, which is compactly supported in
frequency, `dyadicWavelet` is compactly supported in space.

## References

* G. David and J.-L. Journé, *A boundedness criterion for generalized Calderón-Zygmund
  operators*, Ann. of Math. (2) 120 (1984), 371–397.
* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton Univ. Press (1993), Ch. VII §3.
-/

public section

open MeasureTheory Metric Set SchwartzMap

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

variable (V) in
/-- The smooth compactly supported radial dyadic wavelet
`ψ(x) = φ₁(x) - 2⁻ⁿ φ₁(2⁻¹ • x)` in `𝓢(V, ℂ)`. -/
noncomputable def dyadicWavelet : 𝓢(V, ℂ) :=
  normalizedRadialBump V - (((2 : ℝ) ^ (-(Module.finrank ℝ V : ℤ)) : ℝ) : ℂ) •
    (normalizedRadialBump V).dilate (c := (2 : ℝ)⁻¹) (by norm_num)

/-- Evaluating `dyadicWavelet V`. -/
theorem dyadicWavelet_apply (x : V) :
    dyadicWavelet V x = normalizedRadialBump V x -
      (((2 : ℝ) ^ (-(Module.finrank ℝ V : ℤ)) : ℝ) : ℂ) *
        normalizedRadialBump V ((2 : ℝ)⁻¹ • x) := by
  simp only [dyadicWavelet, sub_apply, smul_apply, dilate_apply, smul_eq_mul]

/-- `dyadicWavelet V` is radial. -/
theorem isRadial_dyadicWavelet : (dyadicWavelet V : V → ℂ).IsRadial := by
  intro x y hxy
  have h2 : ‖(2 : ℝ)⁻¹ • x‖ = ‖(2 : ℝ)⁻¹ • y‖ := by simp only [norm_smul, hxy]
  rw [dyadicWavelet_apply, dyadicWavelet_apply, isRadial_normalizedRadialBump hxy,
    isRadial_normalizedRadialBump h2]

/-- `dyadicWavelet V` is even. -/
@[simp]
theorem dyadicWavelet_neg (x : V) : dyadicWavelet V (-x) = dyadicWavelet V x :=
  isRadial_dyadicWavelet.even x

/-- `dyadicWavelet V` is real-valued. -/
@[simp]
theorem im_dyadicWavelet (x : V) : (dyadicWavelet V x).im = 0 := by
  simp only [dyadicWavelet_apply, Complex.sub_im, Complex.im_ofReal_mul, im_normalizedRadialBump,
    mul_zero, sub_self]

/-- `dyadicWavelet V` has topological support contained in `closedBall 0 1`. -/
theorem tsupport_dyadicWavelet_subset_closedBall :
    tsupport (dyadicWavelet V) ⊆ closedBall (0 : V) 1 := by
  refine closure_minimal (fun x hx ↦ ?_) isClosed_closedBall
  by_contra hnot
  rw [mem_closedBall, dist_zero_right, not_le] at hnot
  have h : ∀ z : V, 1 / 2 < ‖z‖ → normalizedRadialBump V z = 0 := fun z hz ↦ by
    by_contra hne
    have := tsupport_normalizedRadialBump_subset_closedBall (subset_tsupport _ hne)
    rw [mem_closedBall, dist_zero_right] at this
    linarith
  refine hx ?_
  rw [dyadicWavelet_apply, h x (by linarith),
    h _ (by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith)]
  simp only [mul_zero, sub_zero]

/-- `dyadicWavelet V` has compact support. -/
theorem hasCompactSupport_dyadicWavelet : HasCompactSupport (dyadicWavelet V) :=
  (isCompact_closedBall (0 : V) 1).of_isClosed_subset (isClosed_tsupport _)
    tsupport_dyadicWavelet_subset_closedBall

/-- `dyadicWavelet V` has integral `0`. -/
theorem integral_dyadicWavelet : ∫ x : V, dyadicWavelet V x = 0 := by
  simp_rw [dyadicWavelet_apply]
  rw [integral_sub (normalizedRadialBump V).integrable
      (((normalizedRadialBump V).integrable.comp_smul (by norm_num : (2 : ℝ)⁻¹ ≠ 0)).const_mul _),
    integral_const_mul,
    Measure.integral_comp_smul_of_nonneg volume (normalizedRadialBump V) (2 : ℝ)⁻¹
      (hR := by norm_num),
    integral_normalizedRadialBump]
  simp only [Complex.real_smul, mul_one, zpow_neg, zpow_natCast, inv_pow, inv_inv]
  norm_cast
  field_simp
  ring

/-- The `L¹`-normalized dilate and translate of `dyadicWavelet V` at scale `2^{-k}` centered
at `y`: `x ↦ 2^{k n} ψ (2^k (x - y))`. -/
noncomputable def dyadicWaveletAt (k : ℤ) (y : V) : 𝓢(V, ℂ) :=
  let s : ℝ := (2 : ℝ) ^ k
  let f : V → ℂ := fun x ↦
    (((2 : ℝ) ^ (k * (Module.finrank ℝ V : ℤ)) : ℝ) : ℂ) * dyadicWavelet V (s • (x - y))
  have hs : s ≠ 0 := (zpow_pos (by norm_num : (0 : ℝ) < 2) k).ne'
  have hcomp : HasCompactSupport f := by
    have h1 : HasCompactSupport (fun x : V ↦ dyadicWavelet V (s • (x - y))) :=
      (hasCompactSupport_dyadicWavelet.comp_homeomorph
        (Homeomorph.smulOfNeZero s hs)).comp_homeomorph (Homeomorph.subRight y)
    exact h1.mul_left
  have hcd : ContDiff ℝ (⊤ : ℕ∞) f :=
    contDiff_const.mul (((dyadicWavelet V).smooth ⊤).comp
      (contDiff_const.smul (contDiff_id.sub contDiff_const)))
  hcomp.toSchwartzMap hcd

/-- Evaluating `dyadicWaveletAt k y`. -/
theorem dyadicWaveletAt_apply (k : ℤ) (y x : V) :
    dyadicWaveletAt k y x =
      (((2 : ℝ) ^ (k * (Module.finrank ℝ V : ℤ)) : ℝ) : ℂ) *
        dyadicWavelet V ((2 : ℝ) ^ k • (x - y)) :=
  (rfl)

/-- `dyadicWaveletAt k y` is supported in `closedBall y (2 ^ (-k))`. -/
theorem tsupport_dyadicWaveletAt_subset_closedBall (k : ℤ) (y : V) :
    tsupport (dyadicWaveletAt k y) ⊆ closedBall y ((2 : ℝ) ^ (-k)) := by
  have hs : 0 < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
  refine closure_minimal (fun x hx ↦ ?_) isClosed_closedBall
  simp only [Function.mem_support, dyadicWaveletAt_apply, ne_eq, mul_eq_zero] at hx
  push Not at hx
  have hm := tsupport_dyadicWavelet_subset_closedBall (subset_tsupport _ hx.2)
  rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hs.le] at hm
  rw [mem_closedBall, dist_eq_norm, zpow_neg]
  rw [← one_div, le_div_iff₀' hs]; simpa [mul_comm] using hm

/-- `dyadicWaveletAt k y` has compact support. -/
theorem hasCompactSupport_dyadicWaveletAt (k : ℤ) (y : V) :
    HasCompactSupport (dyadicWaveletAt k y) :=
  (isCompact_closedBall y ((2 : ℝ) ^ (-k))).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_dyadicWaveletAt_subset_closedBall k y)

/-- `dyadicWaveletAt k y` has mean zero. -/
theorem integral_dyadicWaveletAt (k : ℤ) (y : V) : ∫ x : V, dyadicWaveletAt k y x = 0 := by
  simp_rw [dyadicWaveletAt_apply]
  rw [integral_const_mul,
    integral_sub_right_eq_self (f := fun z ↦ dyadicWavelet V ((2 : ℝ) ^ k • z)),
    Measure.integral_comp_smul_of_nonneg volume (dyadicWavelet V) ((2 : ℝ) ^ k)
      (hR := by positivity),
    integral_dyadicWavelet, smul_zero, mul_zero]

/-- The `L¹` norm of `dyadicWaveletAt k y` equals `∫ ‖dyadicWavelet V‖`, independent of `k`
and `y`. -/
theorem integral_norm_dyadicWaveletAt (k : ℤ) (y : V) :
    ∫ x : V, ‖dyadicWaveletAt k y x‖ = ∫ x : V, ‖dyadicWavelet V x‖ := by
  have hs : 0 < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
  have hpow_pos : 0 < (2 : ℝ) ^ (k * (Module.finrank ℝ V : ℤ)) := zpow_pos (by norm_num) _
  have hfn : ∀ x, ‖dyadicWaveletAt k y x‖ =
      (2 : ℝ) ^ (k * (Module.finrank ℝ V : ℤ)) * ‖dyadicWavelet V ((2 : ℝ) ^ k • (x - y))‖ :=
    fun x ↦ by
      rw [dyadicWaveletAt_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpow_pos.le]
  simp_rw [hfn]
  rw [integral_const_mul,
    integral_sub_right_eq_self (f := fun z ↦ ‖dyadicWavelet V ((2 : ℝ) ^ k • z)‖),
    Measure.integral_comp_smul_of_nonneg volume (fun z ↦ ‖dyadicWavelet V z‖) ((2 : ℝ) ^ k)
      (hR := hs.le),
    smul_eq_mul, ← mul_assoc]
  have hcancel : (2 : ℝ) ^ (k * (Module.finrank ℝ V : ℤ)) *
      (((2 : ℝ) ^ k) ^ Module.finrank ℝ V)⁻¹ = 1 := by
    rw [← zpow_natCast ((2 : ℝ) ^ k), ← zpow_mul, mul_inv_cancel₀ hpow_pos.ne']
  rw [hcancel, one_mul]

end TauCeti
