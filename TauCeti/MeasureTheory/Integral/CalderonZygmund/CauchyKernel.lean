/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.CalderonZygmund.Operator

/-!
# The Cauchy integral kernel on accretive Lipschitz curves

For a complex curve `z : ℝ → ℂ`, `cauchyCurveKernel z x y = (z x - z y)⁻¹`. When `z` is
bilipschitz (`δ * dist x y ≤ ‖z x - z y‖ ≤ M * dist x y` with `δ > 0`, e.g. an accretive
Lipschitz curve or Lipschitz graph `z t = t + I * h t`), this kernel satisfies the standard
Calderón–Zygmund size and smoothness estimates with exponent `1` and constant
`max δ⁻¹ (4 * M / δ²)` (Coifman–McIntosh–Meyer 1982).
-/

public section

open MeasureTheory
open scoped NNReal

namespace TauCeti

/-- The **Cauchy kernel** along a curve `z : ℝ → ℂ`: `cauchyCurveKernel z x y = (z x - z y)⁻¹`. -/
noncomputable def cauchyCurveKernel (z : ℝ → ℂ) (x y : ℝ) : ℂ :=
  (z x - z y)⁻¹

@[simp]
theorem cauchyCurveKernel_self (z : ℝ → ℂ) (x : ℝ) :
    cauchyCurveKernel z x x = 0 := by
  simp [cauchyCurveKernel]

/-- The Cauchy kernel is antisymmetric: `K(y, x) = -K(x, y)`. -/
theorem cauchyCurveKernel_swap (z : ℝ → ℂ) (x y : ℝ) :
    cauchyCurveKernel z y x = -cauchyCurveKernel z x y := by
  rw [cauchyCurveKernel, cauchyCurveKernel, ← inv_neg, neg_sub]

/-- Scaling the curve by `c : ℂ` divides the Cauchy kernel by `c`. -/
theorem cauchyCurveKernel_const_mul (c : ℂ) (z : ℝ → ℂ) (x y : ℝ) :
    cauchyCurveKernel (fun t ↦ c * z t) x y = c⁻¹ * cauchyCurveKernel z x y := by
  rw [cauchyCurveKernel, cauchyCurveKernel, ← mul_sub, mul_inv]

/-- Accretivity `δ * (y - x) ≤ (z y - z x).re` for `x ≤ y` implies `δ * dist x y ≤ ‖z x - z y‖`. -/
theorem mul_dist_le_norm_sub_of_accretive {z : ℝ → ℂ} {δ : ℝ}
    (hz : ∀ ⦃x y : ℝ⦄, x ≤ y → δ * (y - x) ≤ (z y - z x).re) (x y : ℝ) :
    δ * dist x y ≤ ‖z x - z y‖ := by
  rw [Real.dist_eq]
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hxy), norm_sub_rev]
    exact (hz hxy).trans (Complex.re_le_norm _)
  · rw [abs_of_nonneg (sub_nonneg.2 hyx)]
    exact (hz hyx).trans (Complex.re_le_norm _)

/-- A Lipschitz graph `z t = t + I * h t` with `h : ℝ → ℝ` `L`-Lipschitz is accretive with
`δ = 1` and Lipschitz with constant `√(1 + L²)`. -/
theorem lipschitzGraph_accretive_and_lipschitz {h : ℝ → ℝ} {L : ℝ≥0} (hh : LipschitzWith L h) :
    (∀ ⦃x y : ℝ⦄, x ≤ y → (1 : ℝ) * (y - x) ≤
        (((y : ℂ) + Complex.I * (h y : ℂ)) - ((x : ℂ) + Complex.I * (h x : ℂ))).re) ∧
    (∀ x y : ℝ, ‖((x : ℂ) + Complex.I * (h x : ℂ)) - ((y : ℂ) + Complex.I * (h y : ℂ))‖ ≤
        Real.sqrt (1 + (L : ℝ) ^ 2) * dist x y) := by
  refine ⟨fun x y _ ↦ by simp, fun x y ↦ ?_⟩
  rw [show ((x : ℂ) + Complex.I * (h x : ℂ)) - ((y : ℂ) + Complex.I * (h y : ℂ)) =
        ((x - y : ℝ) : ℂ) + Complex.I * ((h x - h y : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_def, Complex.normSq_apply, ← Real.sqrt_sq dist_nonneg,
    ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  have hsq : (h x - h y) ^ 2 ≤ (L : ℝ) ^ 2 * (x - y) ^ 2 := by
    have hlip : |h x - h y| ≤ (L : ℝ) * |x - y| := by
      simpa only [Real.dist_eq] using hh.dist_le_mul x y
    simpa only [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) hlip 2
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, Real.dist_eq, sq_abs]
  nlinarith

/-- **Size estimate for the Cauchy kernel:** `‖cauchyCurveKernel z x y‖ ≤ δ⁻¹ / dist x y`. -/
theorem norm_cauchyCurveKernel_le {z : ℝ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hlow : ∀ x y, δ * dist x y ≤ ‖z x - z y‖) (x y : ℝ) :
    ‖cauchyCurveKernel z x y‖ ≤ δ⁻¹ / dist x y := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  rw [cauchyCurveKernel, norm_inv, div_eq_mul_inv, ← mul_inv]
  exact inv_anti₀ (mul_pos hδ (dist_pos.2 hxy)) (hlow x y)

/-- **One-variable smoothness estimate for the Cauchy kernel** of a bilipschitz curve. -/
theorem norm_cauchyCurveKernel_sub_le {z : ℝ → ℂ} {δ M : ℝ} (hδ : 0 < δ)
    (hlow : ∀ x y, δ * dist x y ≤ ‖z x - z y‖) (hup : ∀ x y, ‖z x - z y‖ ≤ M * dist x y)
    {x y y' : ℝ} (hy : 2 * dist y y' < dist x y) :
    ‖cauchyCurveKernel z x y - cauchyCurveKernel z x y'‖ ≤
      2 * M / δ ^ 2 * dist y y' / dist x y ^ 2 := by
  have hd : 0 < dist x y := lt_of_le_of_lt (by positivity) hy
  have hd' : dist x y / 2 < dist x y' := by linarith [dist_triangle x y' y, dist_comm y' y]
  have h1 : 0 < ‖z x - z y‖ := (mul_pos hδ hd).trans_le (hlow x y)
  have h2 : 0 < ‖z x - z y'‖ := (mul_pos hδ (by linarith)).trans_le (hlow x y')
  have hsub : cauchyCurveKernel z x y - cauchyCurveKernel z x y' =
      (z y - z y') / ((z x - z y) * (z x - z y')) := by
    simp only [cauchyCurveKernel]; field_simp [norm_pos_iff.1 h1, norm_pos_iff.1 h2]; ring
  rw [hsub, norm_div, norm_mul]
  have hden : δ ^ 2 * dist x y ^ 2 / 2 ≤ ‖z x - z y‖ * ‖z x - z y'‖ := by
    calc δ ^ 2 * dist x y ^ 2 / 2 = (δ * dist x y) * (δ * (dist x y / 2)) := by ring
      _ ≤ ‖z x - z y‖ * ‖z x - z y'‖ := mul_le_mul (hlow x y)
          ((mul_le_mul_of_nonneg_left hd'.le hδ.le).trans (hlow x y')) (by positivity) (norm_nonneg _)
  calc ‖z y - z y'‖ / (‖z x - z y‖ * ‖z x - z y'‖)
      ≤ (M * dist y y') / (δ ^ 2 * dist x y ^ 2 / 2) :=
        div_le_div₀ ((norm_nonneg _).trans (hup y y')) (hup y y') (by positivity) hden
    _ = 2 * M / δ ^ 2 * dist y y' / dist x y ^ 2 := by ring

/-- **Two-variable smoothness estimate for the Cauchy kernel**, matching
`HasStandardKernel.norm_sub_add_norm_sub_le`. -/
theorem norm_cauchyCurveKernel_sub_add_le {z : ℝ → ℂ} {δ M : ℝ} (hδ : 0 < δ)
    (hlow : ∀ x y, δ * dist x y ≤ ‖z x - z y‖) (hup : ∀ x y, ‖z x - z y‖ ≤ M * dist x y)
    {x y y' : ℝ} (hy : 2 * dist y y' < dist x y) :
    ‖cauchyCurveKernel z x y - cauchyCurveKernel z x y'‖ +
        ‖cauchyCurveKernel z y x - cauchyCurveKernel z y' x‖ ≤
      4 * M / δ ^ 2 * dist y y' / dist x y ^ 2 := by
  have h1 := norm_cauchyCurveKernel_sub_le hδ hlow hup hy
  have h2 : ‖cauchyCurveKernel z y x - cauchyCurveKernel z y' x‖ =
      ‖cauchyCurveKernel z x y - cauchyCurveKernel z x y'‖ := by
    rw [cauchyCurveKernel_swap z y x, cauchyCurveKernel_swap z y' x, neg_sub_neg, norm_sub_rev]
  rw [h2]
  exact (add_le_add h1 h1).trans_eq (by ring)

/-- **Standard kernel membership.** A bounded linear operator `T` on `L²(ℝ, F)` represented off
compact supports by the Cauchy kernel of a bilipschitz curve `z` satisfies `HasStandardKernel`
with exponent `1` and constant `max δ⁻¹ (4 * M / δ²)`. -/
theorem hasStandardKernel_cauchyCurveKernel {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F]
    {T : Lp F 2 (volume : Measure ℝ) →L[ℂ] Lp F 2 (volume : Measure ℝ)}
    {z : ℝ → ℂ} {δ M : ℝ} (hδ : 0 < δ)
    (hlow : ∀ x y, δ * dist x y ≤ ‖z x - z y‖) (hup : ∀ x y, ‖z x - z y‖ ≤ M * dist x y)
    (hrep : ∀ (f : Lp F 2 (volume : Measure ℝ)) (s : Set ℝ), IsCompact s →
      (∀ᵐ x, x ∉ s → f x = 0) → ∀ᵐ x, x ∉ s → T f x = ∫ y, cauchyCurveKernel z x y • f y) :
    HasStandardKernel T (cauchyCurveKernel z)
      ⟨max δ⁻¹ (4 * M / δ ^ 2), le_max_of_le_left (inv_nonneg.2 hδ.le)⟩ 1 where
  exponent_pos := zero_lt_one
  norm_le x y _ := by
    simp only [Module.finrank_self, pow_one]
    exact (norm_cauchyCurveKernel_le hδ hlow x y).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) dist_nonneg)
  norm_sub_add_norm_sub_le x y y' hy := by
    simp only [Module.finrank_self, Nat.cast_one, Real.rpow_one]
    rw [show dist x y ^ ((1 : ℝ) + 1) = dist x y ^ 2 by norm_cast]
    exact (norm_cauchyCurveKernel_sub_add_le hδ hlow hup hy).trans (by gcongr; exact le_max_right _ _)
  ae_apply_eq_integral := hrep

end TauCeti
