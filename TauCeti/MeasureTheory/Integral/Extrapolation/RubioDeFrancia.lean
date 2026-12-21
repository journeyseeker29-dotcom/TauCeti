/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Extrapolation.Algorithm
public import Mathlib.Basic.Real.ConjExponents
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Rubio de Francia's weighted extrapolation theorem

This file proves **Rubio de Francia's weighted extrapolation theorem** from `p₀ = 1` (`A₁`
weights) to all `1 < p < ∞` for pairs of nonnegative functions `(f, g)` and an abstract
countably subadditive, positively homogeneous operator `M`:

* `TauCeti.lintegral_rpow_mul_le_of_extrapolation_one`: extrapolation from `p₀ = 1` to all
  `1 < p < ∞`.

## References

* J. L. Rubio de Francia, *Factorization theory and `A_p` weights*, Amer. J. Math. **106**
  (1984), 533–547.
* D. V. Cruz-Uribe, J. M. Martell, and C. Pérez, *Weights, Extrapolation and the Theory of Rubio
  de Francia*, Operator Theory: Advances and Applications **215**, Birkhäuser, 2011, Chapter 3.
-/

public section

namespace TauCeti

open MeasureTheory Filter
open scoped ENNReal NNReal

section Extrapolation

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Weighted Hölder bound against the dual Rubio de Francia majorant of `(f / A) ^ (p - 1) * w`. -/
private theorem lintegral_mul_rubioDeFrancia_dual_le
    {M : (X → ℝ≥0∞) → (X → ℝ≥0∞)}
    (hM_meas : ∀ u, AEMeasurable u μ → AEMeasurable (M u) μ)
    {p q : ℝ} (hpq : p.HolderConjugate q) {w f u : X → ℝ≥0∞} {A : ℝ≥0∞}
    (hw : AEMeasurable w μ) (hw_pos : ∀ᵐ x ∂μ, 0 < w x) (hw_top : ∀ᵐ x ∂μ, w x ≠ ∞)
    {K₂ : ℝ≥0∞} (hK₂0 : K₂ ≠ 0) (hK₂top : K₂ ≠ ∞)
    (hM_dual : ∀ v, AEMeasurable v (μ.withDensity fun x ↦ w x ^ (1 - q)) →
      eLpNorm (M v) (ENNReal.ofReal q) (μ.withDensity fun x ↦ w x ^ (1 - q)) ≤
        K₂ * eLpNorm v (ENNReal.ofReal q) (μ.withDensity fun x ↦ w x ^ (1 - q)))
    (hf : AEMeasurable f μ) (hu : AEMeasurable u μ)
    (hI_norm : ∫⁻ x, (f x / A) ^ p * w x ∂μ = 1) :
    ∫⁻ x, u x * rubioDeFrancia M K₂ (fun y ↦ (f y / A) ^ (p - 1) * w y) x ∂μ ≤
      (∫⁻ x, u x ^ p * w x ∂μ) ^ (1 / p) * 2 := by
  set σ : X → ℝ≥0∞ := fun x ↦ w x ^ (1 - q)
  have hσ_meas : AEMeasurable σ μ := hw.pow_const _
  set h₂ : X → ℝ≥0∞ := fun x ↦ (f x / A) ^ (p - 1) * w x
  set H₂ : X → ℝ≥0∞ := rubioDeFrancia M K₂ h₂
  have hh₂_meas : AEMeasurable h₂ μ := ((hf.div_const A).pow_const _).mul hw
  have hH₂_meas : AEMeasurable H₂ μ := aemeasurable_rubioDeFrancia hM_meas K₂ hh₂_meas
  have hh₂_norm : ∫⁻ x, h₂ x ^ q * σ x ∂μ = 1 := (lintegral_congr_ae <| by
    filter_upwards [hw_pos, hw_top] with x hx0 hxtop
    rw [ENNReal.mul_rpow_of_nonneg _ _ hpq.symm.pos.le, ← ENNReal.rpow_mul, mul_assoc,
      ← ENNReal.rpow_add _ _ hx0.ne' hxtop, hpq.sub_one_mul_conj, add_sub_cancel,
      ENNReal.rpow_one]).trans hI_norm
  have hH₂_norm := lintegral_rubioDeFrancia_rpow_le
    (fun v hv ↦ (hM_meas v (hv.mono_ac (withDensity_absolutelyContinuous' hσ_meas
      ((hw_pos.and hw_top).mono fun _ ⟨h0, ht⟩ ↦ (ENNReal.rpow_pos h0 ht).ne')))).mono_ac
      (withDensity_absolutelyContinuous μ σ))
    hpq.symm.lt.le hK₂0 hK₂top hM_dual (hh₂_meas.mono_ac (withDensity_absolutelyContinuous μ σ))
  have hrew_d : ∀ {v}, AEMeasurable v μ →
      ∫⁻ x, v x ^ q ∂(μ.withDensity σ) = ∫⁻ x, v x ^ q * σ x ∂μ := fun hv ↦
    (lintegral_withDensity_eq_lintegral_mul₀ hσ_meas (hv.pow_const q)).trans
      (lintegral_congr fun _ ↦ mul_comm _ _)
  rw [hrew_d hH₂_meas, hrew_d hh₂_meas, hh₂_norm, mul_one,
    ← ENNReal.rpow_inv_le_iff hpq.symm.pos, ← one_div] at hH₂_norm
  refine (lintegral_congr_ae ?_).le.trans ((ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq
    (hu.mul (hw.pow_const (1 / p))) (hH₂_meas.mul (hw.pow_const (-(1 / p))))).trans ?_)
  · filter_upwards [hw_pos, hw_top] with x h0 ht
    rw [Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, mul_mul_mul_comm,
      ← ENNReal.rpow_add _ _ h0.ne' ht, add_neg_cancel, ENNReal.rpow_zero, mul_one]
  · have hexp : -(1 / p) * q = 1 - q := by
      rw [neg_mul, one_div, inv_mul_eq_div, hpq.symm.div_conj_eq_sub_one]; ring
    simp_rw [Pi.mul_apply, ENNReal.mul_rpow_of_nonneg _ _ hpq.pos.le,
      ENNReal.mul_rpow_of_nonneg _ _ hpq.symm.pos.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hpq.pos.ne', ENNReal.rpow_one, hexp]; gcongr

/-- **Rubio de Francia extrapolation from `p₀ = 1` (`A₁` weights) to `1 < p < ∞`.**
Let `M` be a countably subadditive, positively homogeneous operator preserving a.e. measurability,
let `p, q` be Hölder conjugate exponents, and let `w` be an a.e. positive finite weight such that
`M` is bounded on `L^q(μ.withDensity (w ^ (1 - q)))` with constant `K₂ ∈ (0, ∞)`. If a pair
`(f, g)` of a.e. measurable nonnegative functions satisfies `∫⁻ f * v ∂μ ≤ N * ∫⁻ g * v ∂μ` for
every a.e. measurable `v` with `M v ≤ (2 * K₂) * v` and `∫⁻ f * v ∂μ ≠ ∞`, then
`∫⁻ f ^ p * w ∂μ ≤ (2 * N) ^ p * ∫⁻ g ^ p * w ∂μ` whenever `∫⁻ f ^ p * w ∂μ ≠ ∞`. -/
theorem lintegral_rpow_mul_le_of_extrapolation_one
    {M : (X → ℝ≥0∞) → (X → ℝ≥0∞)}
    (hsub : ∀ (u : ℕ → X → ℝ≥0∞), (∀ k, AEMeasurable (u k) μ) →
      ∀ x, M (fun y ↦ ∑' k, u k y) x ≤ ∑' k, M (u k) x)
    (hhom : ∀ (c : ℝ≥0∞) (u : X → ℝ≥0∞) (x : X), c ≠ ∞ → M (fun y ↦ c * u y) x ≤ c * M u x)
    (hM_meas : ∀ u, AEMeasurable u μ → AEMeasurable (M u) μ)
    {p q : ℝ} (hpq : p.HolderConjugate q)
    {w : X → ℝ≥0∞} (hw : AEMeasurable w μ)
    (hw_pos : ∀ᵐ x ∂μ, 0 < w x) (hw_top : ∀ᵐ x ∂μ, w x ≠ ∞)
    {K₂ N : ℝ≥0∞} (hK₂0 : K₂ ≠ 0) (hK₂top : K₂ ≠ ∞)
    (hM_dual : ∀ u, AEMeasurable u (μ.withDensity fun x ↦ w x ^ (1 - q)) →
      eLpNorm (M u) (ENNReal.ofReal q) (μ.withDensity fun x ↦ w x ^ (1 - q)) ≤
        K₂ * eLpNorm u (ENNReal.ofReal q) (μ.withDensity fun x ↦ w x ^ (1 - q)))
    {f g : X → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (hextrap : ∀ v : X → ℝ≥0∞, AEMeasurable v μ → (∀ x, M v x ≤ (2 * K₂) * v x) →
      ∫⁻ x, f x * v x ∂μ ≠ ∞ → ∫⁻ x, f x * v x ∂μ ≤ N * ∫⁻ x, g x * v x ∂μ)
    (hfin : ∫⁻ x, f x ^ p * w x ∂μ ≠ ∞) :
    ∫⁻ x, f x ^ p * w x ∂μ ≤ (2 * N) ^ p * ∫⁻ x, g x ^ p * w x ∂μ := by
  rcases eq_or_ne (∫⁻ x, f x ^ p * w x ∂μ) 0 with hI0 | hI0; · simp [hI0]
  set A := (∫⁻ x, f x ^ p * w x ∂μ) ^ (1 / p)
  have hA0 : A ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hI0) hfin).ne'
  have hAtop : A ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr hpq.pos.le) hfin
  have hI_norm : ∫⁻ x, (f x / A) ^ p * w x ∂μ = 1 := by
    have hrew : (fun x ↦ (f x / A) ^ p * w x) =
        fun x ↦ (∫⁻ y, f y ^ p * w y ∂μ)⁻¹ * (f x ^ p * w x) := funext fun x ↦ by
      dsimp only [A]; rw [ENNReal.div_eq_inv_mul, ENNReal.mul_rpow_of_nonneg _ _ hpq.pos.le,
        ENNReal.inv_rpow, one_div, ENNReal.rpow_inv_rpow hpq.pos.ne', mul_assoc]
    rw [hrew, lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hI0),
      ENNReal.inv_mul_cancel hI0 hfin]
  set h₂ : X → ℝ≥0∞ := fun x ↦ (f x / A) ^ (p - 1) * w x
  set H₂ : X → ℝ≥0∞ := rubioDeFrancia M K₂ h₂
  have hh₂_meas : AEMeasurable h₂ μ := ((hf.div_const A).pow_const _).mul hw
  have hH₂_mul := fun {u} (hu : AEMeasurable u μ) ↦ lintegral_mul_rubioDeFrancia_dual_le hM_meas
    hpq hw hw_pos hw_top hK₂0 hK₂top hM_dual hf hu hI_norm
  have hA_le : A ≤ (2 * N) * (∫⁻ x, g x ^ p * w x ∂μ) ^ (1 / p) := calc
    A ≤ ∫⁻ x, f x * H₂ x ∂μ := by
        rw [← mul_one A, ← hI_norm, ← lintegral_const_mul' A _ hAtop]
        refine lintegral_mono fun x ↦ ?_
        have hpow : (f x / A) ^ p = (f x / A) * (f x / A) ^ (p - 1) := by
          simpa [add_sub_cancel] using ENNReal.rpow_add_of_nonneg (x := f x / A) 1 (p - 1)
            zero_le_one (sub_nonneg.mpr hpq.lt.le)
        rw [hpow, ← mul_assoc, ← mul_assoc, ENNReal.mul_div_cancel hA0 hAtop, mul_assoc]
        exact mul_le_mul_right (le_rubioDeFrancia M K₂ h₂ x) _
    _ ≤ N * ∫⁻ x, g x * H₂ x ∂μ := hextrap H₂ (aemeasurable_rubioDeFrancia hM_meas K₂ hh₂_meas)
        (apply_rubioDeFrancia_le_of_aemeasurable hM_meas hsub hhom hK₂0 hK₂top hh₂_meas)
        (ne_top_of_le_ne_top (ENNReal.mul_ne_top hAtop (by norm_num)) (hH₂_mul hf))
    _ ≤ N * ((∫⁻ x, g x ^ p * w x ∂μ) ^ (1 / p) * 2) := by gcongr; exact hH₂_mul hg
    _ = (2 * N) * (∫⁻ x, g x ^ p * w x ∂μ) ^ (1 / p) := by ring
  dsimp only [A] at hA_le; rwa [one_div, ENNReal.rpow_inv_le_iff hpq.pos,
    ENNReal.mul_rpow_of_nonneg _ _ hpq.pos.le, ENNReal.rpow_inv_rpow hpq.pos.ne'] at hA_le

end Extrapolation

end TauCeti
