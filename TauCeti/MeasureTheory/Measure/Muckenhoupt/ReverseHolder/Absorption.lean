/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.MeasureTheory.Integral.LayerCake
public import TauCeti.MeasureTheory.Measure.Muckenhoupt.ReverseHolder.LayerCake

/-!
# Absorption step for the reverse Hölder inequality
Absorbs the outer-ball term from `TauCeti.setLIntegral_mul_min_rpow_le_of_aInfty` and passes to
the limit `k → ∞` to prove `TauCeti.setLIntegral_rpow_half_ball_le_of_aInfty`.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal
namespace TauCeti

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable {μ : Measure X} {D Dw : ℝ≥0} {w : X → ℝ≥0∞}

private lemma toReal_setLIntegral_mul_min_rpow_le_half_add [IsLocallyFiniteMeasure μ]
    [μ.IsOpenPosMeasure] (hD : IsDoubling μ D) (hw : Measurable w)
    {α β : ℝ≥0∞} (hβ1 : β < 1) {ε : ℝ} (hε0 : 0 < ε) (k : ℝ≥0)
    (hsmall : (Dw : ℝ≥0∞) * (D : ℝ≥0∞) * α⁻¹ * ENNReal.ofReal (ε / (1 + ε)) *
      (((1 - β) / 2)⁻¹) ^ (1 + ε) ≤ 2⁻¹) (hDw : IsDoubling (μ.withDensity w) Dw)
    (hαβ : ∀ (y : X) (ρ : ℝ) (E : Set X), MeasurableSet E → E ⊆ ball y ρ →
      μ E ≤ α * μ (ball y ρ) → (μ.withDensity w) E ≤ β * (μ.withDensity w) (ball y ρ))
    {x₀ : X} {R r s : ℝ} (hr0 : 0 < r) (hrs : r < s) (hsR : s ≤ R)
    (hνR_fin : (μ.withDensity w) (ball x₀ R) ≠ ∞)
    (hB_fin : ((⨍⁻ z in ball x₀ R, w z ∂μ) ^ ε * (μ.withDensity w) (ball x₀ R)) ≠ ∞)
    (hφs_fin : (∫⁻ z in ball x₀ s, w z * min (w z) k ^ ε ∂μ) ≠ ∞) :
    (∫⁻ z in ball x₀ r, w z * min (w z) k ^ ε ∂μ).toReal ≤
      (1 / 2) * (∫⁻ z in ball x₀ s, w z * min (w z) k ^ ε ∂μ).toReal +
        (((max (D : ℝ) 2 * (8 * R) ^ Real.logb 2 (max (D : ℝ) 2)) ^ ε) *
          ((⨍⁻ z in ball x₀ R, w z ∂μ) ^ ε * (μ.withDensity w) (ball x₀ R)).toReal) *
          (s - r) ^ (-(ε * Real.logb 2 (max (D : ℝ) 2))) := by
  set C₀ : ℝ := max (D : ℝ) 2; set γ : ℝ := ε * Real.logb 2 C₀
  have hR : 0 < R := by linarith
  have hsr : 0 < s - r := sub_pos.2 hrs
  have hstep := setLIntegral_mul_min_rpow_le_of_aInfty hD hw hβ1 hr0 hrs hsR hε0 k hDw hνR_fin hαβ
  have hfac : (C₀ * (8 * R / (s - r)) ^ Real.logb 2 C₀) ^ ε =
      (C₀ * (8 * R) ^ Real.logb 2 C₀) ^ ε * (s - r) ^ (-γ) := by
    rw [Real.div_rpow (by positivity) hsr.le, ← mul_div_assoc,
      Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul hsr.le,
      div_eq_mul_inv, ← Real.rpow_neg hsr.le, mul_comm (Real.logb 2 C₀) ε]
  have hstep' : ∫⁻ z in ball x₀ r, w z * min (w z) k ^ ε ∂μ ≤
      ENNReal.ofReal ((((C₀ * (8 * R) ^ Real.logb 2 C₀) ^ ε) *
        ((⨍⁻ z in ball x₀ R, w z ∂μ) ^ ε * (μ.withDensity w) (ball x₀ R)).toReal) *
        (s - r) ^ (-γ)) + (2 : ℝ≥0∞)⁻¹ * ∫⁻ z in ball x₀ s, w z * min (w z) k ^ ε ∂μ := by
    refine hstep.trans (add_le_add ?_ (mul_le_mul_left hsmall _))
    rw [ENNReal.mul_rpow_of_nonneg _ _ hε0.le,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hε0.le, hfac, mul_assoc]
    conv_lhs => rw [← ENNReal.ofReal_toReal hB_fin]
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2
    ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (by norm_num)) hφs_fin⟩) hstep'
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (by norm_num)) hφs_fin),
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul (a := (2 : ℝ≥0∞)⁻¹),
    ENNReal.toReal_inv, ENNReal.toReal_ofNat] at h1
  linarith

/-- **Half-ball reverse Hölder estimate** obtained by absorbing the `s`-ball term and sending
`k → ∞`. -/
theorem setLIntegral_rpow_half_ball_le_of_aInfty [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hD : IsDoubling μ D) (hw : Measurable w) {α β : ℝ≥0∞} (hβ1 : β < 1)
    {ε c_abs : ℝ} (hε0 : 0 < ε) (hc_abs_pos : 0 < c_abs)
    (habs : ∀ {f : ℝ → ℝ} {r₀ r₁ A B : ℝ}, r₀ < r₁ → 0 ≤ A → 0 ≤ B → BddAbove (f '' Icc r₀ r₁) →
      (∀ s t, r₀ ≤ s → s < t → t ≤ r₁ →
        f s ≤ (1 / 2) * f t + A * (t - s) ^ (-(ε * Real.logb 2 (max (D : ℝ) 2))) + B) →
      f r₀ ≤ c_abs * (A * (r₁ - r₀) ^ (-(ε * Real.logb 2 (max (D : ℝ) 2))) + B))
    (hsmall : (Dw : ℝ≥0∞) * (D : ℝ≥0∞) * α⁻¹ * ENNReal.ofReal (ε / (1 + ε)) *
      (((1 - β) / 2)⁻¹) ^ (1 + ε) ≤ 2⁻¹) (hDw : IsDoubling (μ.withDensity w) Dw)
    (hαβ : ∀ (y : X) (ρ : ℝ) (E : Set X), MeasurableSet E → E ⊆ ball y ρ →
      μ E ≤ α * μ (ball y ρ) → (μ.withDensity w) E ≤ β * (μ.withDensity w) (ball y ρ))
    {x₀ : X} {R : ℝ} (hR : 0 < R) (hνR_fin : (μ.withDensity w) (ball x₀ R) ≠ ∞) :
    ∫⁻ z in ball x₀ (R / 2), w z ^ (1 + ε) ∂μ ≤
      ENNReal.ofReal (c_abs * (max (D : ℝ) 2 * (16 : ℝ) ^ Real.logb 2 (max (D : ℝ) 2)) ^ ε) *
        (⨍⁻ z in ball x₀ R, w z ∂μ) ^ ε * (μ.withDensity w) (ball x₀ R) := by
  set C₀ : ℝ := max (D : ℝ) 2; set γ : ℝ := ε * Real.logb 2 C₀
  have htrunc : ∀ k : ℝ≥0, ∫⁻ z in ball x₀ (R / 2), w z * min (w z) k ^ ε ∂μ ≤
      ENNReal.ofReal (c_abs * (C₀ * (16 : ℝ) ^ Real.logb 2 C₀) ^ ε) *
        (⨍⁻ z in ball x₀ R, w z ∂μ) ^ ε * (μ.withDensity w) (ball x₀ R) := fun k ↦ by
    set φ : ℝ → ℝ := fun r ↦ (∫⁻ z in ball x₀ r, w z * min (w z) k ^ ε ∂μ).toReal
    have hφ_le : ∀ r ≤ R, ∫⁻ z in ball x₀ r, w z * min (w z) k ^ ε ∂μ ≤
        (k : ℝ≥0∞) ^ ε * (μ.withDensity w) (ball x₀ R) := fun r hr ↦
      calc ∫⁻ z in ball x₀ r, w z * min (w z) k ^ ε ∂μ
          ≤ ∫⁻ z in ball x₀ R, w z * (k : ℝ≥0∞) ^ ε ∂μ :=
            (lintegral_mono_set (ball_subset_ball hr)).trans
              (setLIntegral_mono_ae (hw.mul_const _).aemeasurable (.of_forall fun z _ ↦
                mul_le_mul_right (ENNReal.rpow_le_rpow (min_le_right _ _) hε0.le) _))
        _ = (k : ℝ≥0∞) ^ ε * (μ.withDensity w) (ball x₀ R) := by
            rw [withDensity_apply _ measurableSet_ball, ← lintegral_const_mul _ hw]
            congr 1; ext z; ring
    have htop_fin : ((k : ℝ≥0∞) ^ ε * (μ.withDensity w) (ball x₀ R)) ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hε0.le ENNReal.coe_ne_top) hνR_fin
    have hφ_fin : ∀ r ≤ R, (∫⁻ z in ball x₀ r, w z * min (w z) k ^ ε ∂μ) ≠ ∞ :=
      fun r hr ↦ ne_top_of_le_ne_top htop_fin (hφ_le r hr)
    have hB_fin : ((⨍⁻ z in ball x₀ R, w z ∂μ) ^ ε * (μ.withDensity w) (ball x₀ R)) ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hε0.le (by
        rw [setLAverage_eq, ← withDensity_apply _ measurableSet_ball]
        exact ENNReal.div_ne_top hνR_fin (measure_ball_pos μ x₀ hR).ne')) hνR_fin
    set A_val : ℝ := ((C₀ * (8 * R) ^ Real.logb 2 C₀) ^ ε) *
      ((⨍⁻ z in ball x₀ R, w z ∂μ) ^ ε * (μ.withDensity w) (ball x₀ R)).toReal
    have hbound := habs (f := φ) (r₀ := R / 2) (r₁ := R) (A := A_val) (B := 0) (by linarith)
      (by positivity) le_rfl ⟨((k : ℝ≥0∞) ^ ε * (μ.withDensity w) (ball x₀ R)).toReal, by
        rintro _ ⟨r, hr, rfl⟩; exact ENNReal.toReal_mono htop_fin (hφ_le r hr.2)⟩
      fun r s hr hrs hsR ↦ by
        rw [add_zero]; exact toReal_setLIntegral_mul_min_rpow_le_half_add hD hw hβ1 hε0 k
          hsmall hDw hαβ (by linarith) hrs hsR hνR_fin hB_fin (hφ_fin s hsR)
    rw [add_zero, show R - R / 2 = R / 2 by ring] at hbound
    have h16 : (C₀ * (8 * R) ^ Real.logb 2 C₀) ^ ε * (R / 2) ^ (-γ) =
        (C₀ * (16 : ℝ) ^ Real.logb 2 C₀) ^ ε := by
      have h16' : (8 * R) ^ Real.logb 2 C₀ * (R / 2) ^ (-Real.logb 2 C₀) =
          (16 : ℝ) ^ Real.logb 2 C₀ := by
        rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv,
          ← Real.div_rpow (by positivity) (by positivity)]; congr 1; field_simp; ring
      rw [show (R / 2) ^ (-γ) = ((R / 2) ^ (-Real.logb 2 C₀)) ^ ε by
        rw [← Real.rpow_mul (by positivity)]; congr 1; dsimp only [γ]; ring]
      rw [← Real.mul_rpow (by positivity) (by positivity), mul_assoc, h16']
    rw [show A_val * (R / 2) ^ (-γ) = (C₀ * (16 : ℝ) ^ Real.logb 2 C₀) ^ ε *
      ((⨍⁻ z in ball x₀ R, w z ∂μ) ^ ε * (μ.withDensity w) (ball x₀ R)).toReal by
      dsimp only [A_val]; rw [mul_right_comm, h16]] at hbound
    rw [← ENNReal.ofReal_toReal (hφ_fin (R / 2) (by linarith)), mul_assoc,
      ← ENNReal.ofReal_toReal hB_fin, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have htend := Measure.tendsto_lintegral_mul_min_rpow (μ.restrict (ball x₀ (R / 2))) hw
    zero_le_one hε0
  simp only [ENNReal.rpow_one] at htend
  exact le_of_tendsto htend (Eventually.of_forall fun k ↦ htrunc k)

end TauCeti
