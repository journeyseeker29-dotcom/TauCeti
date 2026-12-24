/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import TauCeti.MeasureTheory.Integral.CalderonZygmund.Operator
import TauCeti.Analysis.SpecialFunctions.Complex.Log.Deriv
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Log

/-!
# The Cauchy integral kernel along complex curves

This file proves the Calderón–Zygmund estimates for the Cauchy kernel of a bilipschitz curve `z` and
evaluates its principal value against `deriv z`. If `z` is absolutely continuous on `[a, b]`,
`a < x < b`, and `z x - z y` for `a ≤ y < x`, `z y - z x` for `x < y ≤ b` and the derivative of `z`
at `x` lie in the slit plane, then this value is `log (z x - z a) - log (z b - z x)`. A corner at
`x`, with left and right derivatives `d₁` and `d₂` in the slit plane, adds `log d₂ - log d₁`.

For a complex curve `z : ℝ → ℂ`, `cauchyCurveKernel z x y = (z x - z y)⁻¹`. When `z` is
bilipschitz (`δ * dist x y ≤ ‖z x - z y‖ ≤ M * dist x y` with `δ > 0`, e.g. an accretive
Lipschitz curve or Lipschitz graph `z t = t + I * h t`), this kernel satisfies the standard
Calderón–Zygmund estimates with exponent `1` and constant `4 * M / δ²` (Coifman–McIntosh–Meyer).
-/

public section

open Filter MeasureTheory Set Topology

namespace TauCeti

/-- The **Cauchy kernel** along a curve `z : ℝ → ℂ`: `cauchyCurveKernel z x y = (z x - z y)⁻¹`. -/
noncomputable def cauchyCurveKernel (z : ℝ → ℂ) (x y : ℝ) : ℂ :=
  (z x - z y)⁻¹

theorem cauchyCurveKernel_apply (z : ℝ → ℂ) (x y : ℝ) :
    cauchyCurveKernel z x y = (z x - z y)⁻¹ := (rfl)

@[simp]
theorem cauchyCurveKernel_self (z : ℝ → ℂ) (x : ℝ) :
    cauchyCurveKernel z x x = 0 := by simp [cauchyCurveKernel]

/-- The Cauchy kernel is antisymmetric: `K(y, x) = -K(x, y)`. -/
theorem cauchyCurveKernel_swap (z : ℝ → ℂ) (x y : ℝ) :
    cauchyCurveKernel z y x = -cauchyCurveKernel z x y := by
  rw [cauchyCurveKernel, cauchyCurveKernel, ← inv_neg, neg_sub]

/-- Scaling the curve by `c : ℂ` divides the Cauchy kernel by `c`. -/
theorem cauchyCurveKernel_const_mul (c : ℂ) (z : ℝ → ℂ) (x y : ℝ) :
    cauchyCurveKernel (fun t ↦ c * z t) x y = c⁻¹ * cauchyCurveKernel z x y := by
  rw [cauchyCurveKernel, cauchyCurveKernel, ← mul_sub, mul_inv]

/-- **Size estimate for the Cauchy kernel:** `‖cauchyCurveKernel z x y‖ ≤ δ⁻¹ / dist x y`. -/
theorem norm_cauchyCurveKernel_le {z : ℝ → ℂ} {δ : ℝ} (hδ : 0 < δ) {x y : ℝ}
    (hlow : δ * dist x y ≤ ‖z x - z y‖) :
    ‖cauchyCurveKernel z x y‖ ≤ δ⁻¹ / dist x y := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  rw [cauchyCurveKernel, norm_inv, div_eq_mul_inv, ← mul_inv]
  exact inv_anti₀ (mul_pos hδ (dist_pos.2 hxy)) hlow

/-- **One-variable smoothness estimate for the Cauchy kernel** under pointwise bilipschitz
bounds at `(x, y)`, `(x, y')`, and `(y, y')`. -/
theorem norm_cauchyCurveKernel_sub_le {z : ℝ → ℂ} {δ M : ℝ} (hδ : 0 < δ) {x y y' : ℝ}
    (hxy : δ * dist x y ≤ ‖z x - z y‖) (hxy' : δ * dist x y' ≤ ‖z x - z y'‖)
    (hyy' : ‖z y - z y'‖ ≤ M * dist y y') (hy : 2 * dist y y' < dist x y) :
    ‖cauchyCurveKernel z x y - cauchyCurveKernel z x y'‖ ≤
      2 * M / δ ^ 2 * dist y y' / dist x y ^ 2 := by
  have hd : 0 < dist x y := lt_of_le_of_lt (by positivity) hy
  have hd' : dist x y / 2 < dist x y' := by linarith [dist_triangle x y' y, dist_comm y' y]
  have h1 : 0 < ‖z x - z y‖ := (mul_pos hδ hd).trans_le hxy
  have h2 : 0 < ‖z x - z y'‖ := (mul_pos hδ (by linarith)).trans_le hxy'
  rw [cauchyCurveKernel, cauchyCurveKernel, ← dist_eq_norm,
    dist_inv_inv₀ (norm_pos_iff.1 h1) (norm_pos_iff.1 h2), dist_sub_left, dist_eq_norm]
  have hden : δ ^ 2 * dist x y ^ 2 / 2 ≤ ‖z x - z y‖ * ‖z x - z y'‖ := by
    calc δ ^ 2 * dist x y ^ 2 / 2 = (δ * dist x y) * (δ * (dist x y / 2)) := by ring
      _ ≤ ‖z x - z y‖ * ‖z x - z y'‖ := mul_le_mul hxy
          ((mul_le_mul_of_nonneg_left hd'.le hδ.le).trans hxy') (by positivity)
          (norm_nonneg _)
  calc ‖z y - z y'‖ / (‖z x - z y‖ * ‖z x - z y'‖)
      ≤ (M * dist y y') / (δ ^ 2 * dist x y ^ 2 / 2) :=
        div_le_div₀ ((norm_nonneg _).trans hyy') hyy' (by positivity) hden
    _ = 2 * M / δ ^ 2 * dist y y' / dist x y ^ 2 := by ring

/-- **Two-variable smoothness estimate for the Cauchy kernel** under pointwise bilipschitz
bounds at `(x, y)`, `(x, y')`, and `(y, y')`, matching
`TauCeti.IsStandardKernel.norm_sub_add_norm_sub_le`. -/
theorem norm_cauchyCurveKernel_sub_add_le {z : ℝ → ℂ} {δ M : ℝ} (hδ : 0 < δ) {x y y' : ℝ}
    (hxy : δ * dist x y ≤ ‖z x - z y‖) (hxy' : δ * dist x y' ≤ ‖z x - z y'‖)
    (hyy' : ‖z y - z y'‖ ≤ M * dist y y') (hy : 2 * dist y y' < dist x y) :
    ‖cauchyCurveKernel z x y - cauchyCurveKernel z x y'‖ +
        ‖cauchyCurveKernel z y x - cauchyCurveKernel z y' x‖ ≤
      4 * M / δ ^ 2 * dist y y' / dist x y ^ 2 := by
  have h := norm_cauchyCurveKernel_sub_le hδ hxy hxy' hyy' hy
  rw [cauchyCurveKernel_swap z x y, cauchyCurveKernel_swap z x y', neg_sub_neg,
    norm_sub_rev (cauchyCurveKernel z x y')]
  exact (add_le_add h h).trans_eq (by ring)

/-- **Standard kernel membership.** A bounded linear operator `T` on `L²(ℝ, F)` represented off
compact supports by the Cauchy kernel of a bilipschitz curve `z` satisfies `HasStandardKernel`
with exponent `1` and constant `4 * M / δ²`. -/
theorem hasStandardKernel_cauchyCurveKernel {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F]
    {T : Lp F 2 (volume : Measure ℝ) →L[ℂ] Lp F 2 (volume : Measure ℝ)}
    {z : ℝ → ℂ} {δ M : ℝ} (hδ : 0 < δ)
    (hlow : ∀ x y, δ * dist x y ≤ ‖z x - z y‖) (hup : ∀ x y, ‖z x - z y‖ ≤ M * dist x y)
    (hrep : ∀ (f : Lp F 2 (volume : Measure ℝ)) (s : Set ℝ), IsCompact s →
      (∀ᵐ x, x ∉ s → f x = 0) → ∀ᵐ x, x ∉ s → T f x = ∫ y, cauchyCurveKernel z x y • f y) :
    HasStandardKernel T (cauchyCurveKernel z)
      ⟨4 * M / δ ^ 2, div_nonneg
        (by linarith [show δ ≤ M by simpa using (hlow 1 0).trans (hup 1 0)]) (sq_nonneg δ)⟩ 1 where
  exponent_pos := zero_lt_one
  norm_le x y _ := by
    simp only [Module.finrank_self, Nat.cast_one, Real.rpow_one]
    refine (norm_cauchyCurveKernel_le hδ (hlow x y)).trans
      (div_le_div_of_nonneg_right (?_ : δ⁻¹ ≤ 4 * M / δ ^ 2) dist_nonneg)
    rw [inv_eq_one_div, div_le_div_iff₀ hδ (by positivity)]
    nlinarith [show δ ≤ M by simpa using (hlow 1 0).trans (hup 1 0)]
  norm_sub_add_norm_sub_le x y y' hy := by
    simp only [Module.finrank_self, Nat.cast_one, Real.rpow_one]
    rw [show dist x y ^ ((1 : ℝ) + 1) = dist x y ^ 2 by norm_cast]
    exact norm_cauchyCurveKernel_sub_add_le hδ (hlow x y) (hlow x y') (hup y y') hy
  ae_apply_eq_integral := hrep

/-! ### Principal values against `deriv z`

Where `z x - z y` lies in the slit plane, `-log (z x - z y)` is a primitive in `y` of
`cauchyCurveKernel z x y * deriv z y`; where `z y - z x` does, `-log (z y - z x)` is one. Let `z` be
absolutely continuous on `[a, b]` and `a < x < b`, with the first condition on `[a, x)` and the
second on `(x, b]`. If `z` has a derivative in the slit plane at `x`, then the integral of this
function over `[a, b]` without `(x - ε, x + ε)` tends to `log (z x - z a) - log (z b - z x)` as
`ε → 0⁺` (`TauCeti.tendsto_integral_cauchyCurveKernel_mul_deriv_of_hasDerivAt`). If `z` has only
one-sided derivatives at `x`, both in the slit plane, the logarithm of the right one minus that of
the left one is added
(`TauCeti.tendsto_integral_cauchyCurveKernel_mul_deriv_of_hasDerivWithinAt`). Here the parameter
`y` is kept away from `x`; for the truncation `‖z y - z x‖ > ε` on the curve, under convergence of
`deriv z` from both sides, see `TauCeti.Contour.perWindow_truncated_integral_tendsto`.
-/

/-- **Principal value of the Cauchy kernel against `z'`, at a corner.** Let `z` be absolutely
continuous on `[a, b]` and `a < x < b`, let `z x - z y` for `a ≤ y < x` and `z y - z x` for
`x < y ≤ b` lie in the slit plane, and let `z` have one-sided derivatives `d₁` (left) and `d₂`
(right) at `x` in the slit plane. Then the integral of `cauchyCurveKernel z x y * deriv z y` over
`[a, x - ε]` and `[x + ε, b]` tends to
`log (z x - z a) - log (z b - z x) + (log d₂ - log d₁)` as `ε → 0⁺`. -/
theorem tendsto_integral_cauchyCurveKernel_mul_deriv_of_hasDerivWithinAt {z : ℝ → ℂ} {a b x : ℝ}
    {d₁ d₂ : ℂ} (hax : a < x) (hxb : x < b) (hz : AbsolutelyContinuousOnInterval z a b)
    (hl : ∀ y ∈ Ico a x, z x - z y ∈ Complex.slitPlane)
    (hr : ∀ y ∈ Ioc x b, z y - z x ∈ Complex.slitPlane)
    (h₁ : HasDerivWithinAt z d₁ (Iio x) x) (h₂ : HasDerivWithinAt z d₂ (Ioi x) x)
    (hd₁ : d₁ ∈ Complex.slitPlane) (hd₂ : d₂ ∈ Complex.slitPlane) :
    Tendsto (fun ε : ℝ ↦ (∫ y in a..(x - ε), cauchyCurveKernel z x y * deriv z y) +
        ∫ y in (x + ε)..b, cauchyCurveKernel z x y * deriv z y) (𝓝[>] 0)
      (𝓝 (Complex.log (z x - z a) - Complex.log (z b - z x) +
        (Complex.log d₂ - Complex.log d₁))) := by
  have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ z x) a b :=
    (LipschitzWith.const (z x)).lipschitzOnWith.absolutelyContinuousOnInterval
  refine (tendsto_const_nhds.add (h₁.tendsto_clog_sub_clog h₂ hd₁ hd₂)).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min (sub_pos.2 hax) (sub_pos.2 hxb))] with ε ⟨hε, hε'⟩
  obtain ⟨hεa, hεb⟩ := lt_min_iff.1 hε'
  have hab : uIcc a b = Icc a b := uIcc_of_le (hax.trans hxb).le
  have hleft : ∫ y in a..(x - ε), cauchyCurveKernel z x y * deriv z y =
      Complex.log (z x - z a) - Complex.log (z x - z (x - ε)) := by
    have hI : uIcc a (x - ε) = Icc a (x - ε) := uIcc_of_le (by linarith)
    have h := ((hconst.fun_sub hz).mono
      (by rw [hI, hab]; exact Icc_subset_Icc_right (by linarith))).integral_deriv_div_eq_log_sub_log
      fun y hy ↦ hl y ⟨(hI ▸ hy).1, by linarith [(hI ▸ hy).2]⟩
    rw [← neg_sub (Complex.log (z x - z (x - ε))), ← h, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    simp only [cauchyCurveKernel_apply, deriv_const_sub, div_eq_inv_mul, mul_neg, neg_neg]
  have hright : ∫ y in (x + ε)..b, cauchyCurveKernel z x y * deriv z y =
      Complex.log (z (x + ε) - z x) - Complex.log (z b - z x) := by
    have hI : uIcc (x + ε) b = Icc (x + ε) b := uIcc_of_le (by linarith)
    have h := ((hz.fun_sub hconst).mono
      (by rw [hI, hab]; exact Icc_subset_Icc_left (by linarith))).integral_deriv_div_eq_log_sub_log
      fun y hy ↦ hr y ⟨by linarith [(hI ▸ hy).1], (hI ▸ hy).2⟩
    rw [← neg_sub (Complex.log (z b - z x)), ← h, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    simp only [cauchyCurveKernel_apply, deriv_sub_const, div_eq_inv_mul]
    rw [← neg_mul, ← inv_neg, neg_sub]
  rw [hleft, hright]
  ring

/-- **Principal value of the Cauchy kernel against `z'`.** Let `z` be absolutely continuous on
`[a, b]` and `a < x < b`, let `z x - z y` for `a ≤ y < x` and `z y - z x` for `x < y ≤ b` lie in
the slit plane, and let `z` have a derivative at `x` in the slit plane. Then the integral of
`cauchyCurveKernel z x y * deriv z y` over `[a, x - ε]` and `[x + ε, b]` tends to
`log (z x - z a) - log (z b - z x)` as `ε → 0⁺`. -/
theorem tendsto_integral_cauchyCurveKernel_mul_deriv_of_hasDerivAt {z : ℝ → ℂ} {a b x : ℝ}
    {d : ℂ} (hax : a < x) (hxb : x < b) (hz : AbsolutelyContinuousOnInterval z a b)
    (hl : ∀ y ∈ Ico a x, z x - z y ∈ Complex.slitPlane)
    (hr : ∀ y ∈ Ioc x b, z y - z x ∈ Complex.slitPlane)
    (h : HasDerivAt z d x) (hd : d ∈ Complex.slitPlane) :
    Tendsto (fun ε : ℝ ↦ (∫ y in a..(x - ε), cauchyCurveKernel z x y * deriv z y) +
        ∫ y in (x + ε)..b, cauchyCurveKernel z x y * deriv z y) (𝓝[>] 0)
      (𝓝 (Complex.log (z x - z a) - Complex.log (z b - z x))) := by
  simpa only [sub_self, add_zero] using
    tendsto_integral_cauchyCurveKernel_mul_deriv_of_hasDerivWithinAt hax hxb hz hl hr
      h.hasDerivWithinAt h.hasDerivWithinAt hd hd

end TauCeti
