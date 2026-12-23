/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.MeanInequalities
-- `Mathlib.MeasureTheory.Function.SpecialFunctions.Basic` is imported privately: it supplies
-- the `MeasurablePow ℝ≥0∞ ℝ` instance used by `AEMeasurable.pow_const` in the proof.
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Weighted Hölder inequalities

For `1 < p` with conjugate exponent `q`, a.e. measurable `f`, `g` and an a.e. measurable weight
`w` such that `0 < w < ∞` a.e. where `f * g ≠ 0`,
`(∫⁻ f g) ^ p ≤ (∫⁻ f ^ p w) (∫⁻ g ^ q w ^ (-(p - 1)⁻¹)) ^ (p - 1)`
(`AEMeasurable.rpow_lintegral_mul_le_weighted`). The case `g = 1`,
`(∫⁻ f) ^ p ≤ (∫⁻ f ^ p w) (∫⁻ w ^ (-(p - 1)⁻¹)) ^ (p - 1)`
(`AEMeasurable.rpow_lintegral_le_weighted`), needs no measurability of `f`: its proof replaces
`f` by a measurable minorant with the same lower integral.
-/

public section

open MeasureTheory
open scoped ENNReal

/-- **Weighted Hölder inequality.** For `1 < p` with conjugate exponent `q`, a.e. measurable `f`,
`g` and `w` such that `0 < w < ∞` a.e. where `f * g ≠ 0`,
`(∫⁻ f g) ^ p ≤ (∫⁻ f ^ p w) (∫⁻ g ^ q w ^ (-(p - 1)⁻¹)) ^ (p - 1)`.
This is Hölder's inequality for the splitting `f g = (f w ^ (1 / p)) (g w ^ (-1 / p))`. -/
theorem AEMeasurable.rpow_lintegral_mul_le_weighted {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f g w : α → ℝ≥0∞} (hw : AEMeasurable w μ) (hf : AEMeasurable f μ)
    (hg : AEMeasurable g μ) (hw' : ∀ᵐ x ∂μ, f x * g x ≠ 0 → w x ≠ 0 ∧ w x ≠ ∞)
    {p : ℝ} (hp : 1 < p) :
    (∫⁻ x, f x * g x ∂μ) ^ p ≤ (∫⁻ x, f x ^ p * w x ∂μ) *
      (∫⁻ x, g x ^ p.conjExponent * w x ^ (-(p - 1)⁻¹) ∂μ) ^ (p - 1) := by
  have hp0 : 0 < p := one_pos.trans hp
  have hconj := Real.HolderConjugate.conjExponent hp
  have hsplit : ∀ᵐ x ∂μ, f x * g x = f x * w x ^ p⁻¹ * (g x * w x ^ (-p⁻¹)) :=
    hw'.mono fun x hx ↦ by
      rw [mul_mul_mul_comm]
      rcases eq_or_ne (f x * g x) 0 with h0 | h0
      · rw [h0, zero_mul]
      · obtain ⟨hx0, hxtop⟩ := hx h0
        rw [← ENNReal.rpow_add _ _ hx0 hxtop, add_neg_cancel, ENNReal.rpow_zero, mul_one]
  have h1 (x : α) : (f x * w x ^ p⁻¹) ^ p = f x ^ p * w x := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.rpow_inv_rpow hp0.ne']
  have h2 (x : α) : (g x * w x ^ (-p⁻¹)) ^ p.conjExponent =
      g x ^ p.conjExponent * w x ^ (-(p - 1)⁻¹) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hconj.symm.pos.le, ← ENNReal.rpow_mul, neg_mul,
      ← div_eq_inv_mul, ← inv_div, hconj.div_conj_eq_sub_one]
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj
    (f := fun x ↦ f x * w x ^ p⁻¹) (g := fun x ↦ g x * w x ^ (-p⁻¹))
    (hf.mul (hw.pow_const p⁻¹)) (hg.mul (hw.pow_const (-p⁻¹)))
  simp only [Pi.mul_apply, h1, h2, ← lintegral_congr_ae hsplit] at hH
  calc (∫⁻ x, f x * g x ∂μ) ^ p
      ≤ ((∫⁻ x, f x ^ p * w x ∂μ) ^ (1 / p) *
          (∫⁻ x, g x ^ p.conjExponent * w x ^ (-(p - 1)⁻¹) ∂μ) ^ (1 / p.conjExponent)) ^ p :=
        ENNReal.rpow_le_rpow hH hp0.le
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, one_div, ENNReal.rpow_inv_rpow hp0.ne',
          ← ENNReal.rpow_mul, one_div_mul_eq_div, hconj.div_conj_eq_sub_one]

/-- **Weighted Hölder inequality for a single function.** For `1 < p`, an a.e. measurable weight
`w`, and `f` such that `0 < w < ∞` a.e. where `f ≠ 0`,
`(∫⁻ f) ^ p ≤ (∫⁻ f ^ p w) (∫⁻ w ^ (-(p - 1)⁻¹)) ^ (p - 1)`.
This is the case `g = 1` of `AEMeasurable.rpow_lintegral_mul_le_weighted`, but `f` need not be
measurable. -/
theorem AEMeasurable.rpow_lintegral_le_weighted {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f w : α → ℝ≥0∞} (hw : AEMeasurable w μ)
    (hw' : ∀ᵐ x ∂μ, f x ≠ 0 → w x ≠ 0 ∧ w x ≠ ∞) {p : ℝ} (hp : 1 < p) :
    (∫⁻ x, f x ∂μ) ^ p ≤
      (∫⁻ x, f x ^ p * w x ∂μ) * (∫⁻ x, w x ^ (-(p - 1)⁻¹) ∂μ) ^ (p - 1) := by
  -- A measurable minorant `g` of `f` with the same integral.
  obtain ⟨g, hgm, hgf, hgeq⟩ := exists_measurable_le_lintegral_eq μ f
  have h := hw.rpow_lintegral_mul_le_weighted hgm.aemeasurable
    (aemeasurable_const (b := (1 : ℝ≥0∞))) (hw'.mono fun x hx hgx ↦ hx fun hf ↦
      hgx (by rw [nonpos_iff_eq_zero.1 ((hgf x).trans_eq hf), zero_mul])) hp
  simp only [mul_one, ENNReal.one_rpow, one_mul] at h
  calc (∫⁻ x, f x ∂μ) ^ p
      ≤ (∫⁻ x, g x ^ p * w x ∂μ) * (∫⁻ x, w x ^ (-(p - 1)⁻¹) ∂μ) ^ (p - 1) := hgeq ▸ h
    _ ≤ (∫⁻ x, f x ^ p * w x ∂μ) * (∫⁻ x, w x ^ (-(p - 1)⁻¹) ∂μ) ^ (p - 1) := by
        gcongr with x
        exact hgf x
