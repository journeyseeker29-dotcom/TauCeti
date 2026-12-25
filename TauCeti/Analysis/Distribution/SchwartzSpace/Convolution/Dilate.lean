/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.SchwartzSpace.NormalizedDilation
public import Mathlib.Analysis.Convolution
import TauCeti.Analysis.Convolution.Basic
import TauCeti.MeasureTheory.Integral.Dilation
import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution

/-!
# Convolutions with the dilates of a Schwartz function

For a complex-valued Schwartz function `φ` on a finite-dimensional real normed space `E` of
dimension `n` and `c ≠ 0`, let `φ_c x = |c ^ n| φ (c x)`. This file evaluates and bounds the
convolutions `φ_c ⋆ g` of `φ_c` with a function `g`, taken with respect to an additive Haar
measure `μ`: it locates the support of `φ_c ⋆ g`, computes `φ_c ⋆ f` at a point where `f` is
constant, and bounds `φ_c ⋆ f` uniformly in the scale.

* `SchwartzMap.support_convolution_abs_pow_finrank_smul_dilate_subset`: if `φ` and `g` have
  support in `ball 0 R` and `ball 0 ρ`, and `c ≠ 0`, then `φ_c ⋆ g` has its support in
  `ball 0 (|c|⁻¹ * R + ρ)`.
* `SchwartzMap.convolution_abs_pow_finrank_smul_dilate_apply_of_eq`: if `F` is complete, `φ` has
  support in `ball 0 R`, `c ≠ 0` and `f = a` on `ball x (|c|⁻¹ * R)`, then
  `(φ_c ⋆ f) x = (∫ φ ∂μ) • a`.
* `SchwartzMap.norm_convolution_abs_pow_finrank_smul_dilate_le`: if `f` is almost everywhere
  strongly measurable and `‖f‖ ≤ M` almost everywhere, then
  `‖(φ_c ⋆ f) x‖ ≤ (∫ ‖φ‖ ∂μ) * M` for every `c ≠ 0` and `x`.
* `SchwartzMap.exists_norm_convolution_abs_pow_finrank_smul_dilate_le_mul_pow`: if `g` and
  `t ↦ ‖t‖ ‖g t‖` are integrable and `∫ g ∂μ = 0`, then
  `‖(φ_c ⋆ g) x‖ ≤ C |c| ^ (n + 1)` for every `c ≠ 0` and
  `x`, with `C` independent of `c`. The bound is small as `c → 0`, that is, when the kernel `φ_c`
  is spread over a scale `|c|⁻¹ → ∞`.
-/

public section

open ContinuousLinearMap MeasureTheory Metric Module
open scoped Convolution SchwartzMap

namespace SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- If `φ` has support in `ball 0 R` and `g` in `ball 0 ρ`, the convolution of
`x ↦ |c ^ dim E| φ (c x)`, `c ≠ 0`, with `g` has its support in `ball 0 (|c|⁻¹ * R + ρ)`. -/
theorem support_convolution_abs_pow_finrank_smul_dilate_subset {φ : 𝓢(E, ℂ)} {g : E → F} {R ρ : ℝ}
    (hφ : Function.support φ ⊆ ball 0 R) (hg : Function.support g ⊆ ball 0 ρ) {c : ℝ}
    (hc : c ≠ 0) :
    Function.support (⇑(|c ^ finrank ℝ E| • φ.dilate hc) ⋆[lsmul ℂ ℂ, μ] g) ⊆
      ball 0 (|c|⁻¹ * R + ρ) := by
  refine (support_convolution_subset _).trans ?_
  rintro _ ⟨a, ha, b, hb, rfl⟩
  have h₁ := mem_ball_zero_iff.1 (support_abs_pow_finrank_smul_dilate_subset hφ hc ha)
  have h₂ := mem_ball_zero_iff.1 (hg hb)
  exact mem_ball_zero_iff.2 ((norm_add_le a b).trans_lt (add_lt_add h₁ h₂))

/-- If `φ` has support in `ball 0 R` and `f` is the constant `a` on `ball x (|c|⁻¹ * R)`,
`c ≠ 0`, then the convolution of `y ↦ |c ^ dim E| φ (c y)` with `f` has the value
`(∫ φ ∂μ) • a` at `x`. -/
theorem convolution_abs_pow_finrank_smul_dilate_apply_of_eq [CompleteSpace F] {φ : 𝓢(E, ℂ)} {R : ℝ}
    (hφ : Function.support φ ⊆ ball 0 R) {c : ℝ} (hc : c ≠ 0) {f : E → F} {x : E} {a : F}
    (hf : ∀ y ∈ ball x (|c|⁻¹ * R), f y = a) :
    (⇑(|c ^ finrank ℝ E| • φ.dilate hc) ⋆[lsmul ℂ ℂ, μ] f) x = (∫ y, φ y ∂μ) • a := by
  rcases le_or_gt R 0 with hR | hR
  · have hφ0 : φ = 0 := by
      ext y
      by_contra hy
      have hy' := mem_ball_zero_iff.1 (hφ hy)
      linarith [norm_nonneg y]
    rw [hφ0]
    have hz : ⇑(|c ^ finrank ℝ E| • (0 : 𝓢(E, ℂ)).dilate hc) = 0 := by
      ext y
      simp
    rw [hz, zero_convolution]
    simp
  · have hrad : 0 < |c|⁻¹ * R := mul_pos (inv_pos.2 (abs_pos.2 hc)) hR
    rw [convolution_eq_right' _ (support_abs_pow_finrank_smul_dilate_subset hφ hc)
      fun y hy ↦ (hf y hy).trans (hf x (mem_ball_self hrad)).symm]
    simp_rw [lsmul_apply, hf x (mem_ball_self hrad), integral_smul_const,
      integral_abs_pow_finrank_smul_dilate φ hc]

/-- If `f` is almost everywhere strongly measurable and `‖f‖ ≤ M` almost everywhere, the
convolutions of `f` with the dilates `x ↦ |c ^ dim E| φ (c x)`, `c ≠ 0`, are at most
`(∫ ‖φ‖ ∂μ) * M` in norm. -/
theorem norm_convolution_abs_pow_finrank_smul_dilate_le (φ : 𝓢(E, ℂ)) {c : ℝ} (hc : c ≠ 0)
    {f : E → F}
    (hf : AEStronglyMeasurable f μ) {M : ℝ} (hM : ∀ᵐ y ∂μ, ‖f y‖ ≤ M) (x : E) :
    ‖(⇑(|c ^ finrank ℝ E| • φ.dilate hc) ⋆[lsmul ℂ ℂ, μ] f) x‖ ≤ (∫ y, ‖φ y‖ ∂μ) * M := by
  obtain ⟨y, hy⟩ := hM.exists
  have hG := (memLp_top_of_bound hf M hM).coeFn_toLp
  have hGM : ‖(memLp_top_of_bound hf M hM).toLp f‖ ≤ M :=
    Lp.norm_le_of_ae_bound_top ((norm_nonneg _).trans hy)
      (by filter_upwards [hG, hM] with y h₁ h₂; rwa [h₁])
  rw [convolution_congr (lsmul ℂ ℂ) (.refl _ _) hG.symm]
  refine (norm_convolution_lsmul_le_integral_norm_mul_norm
    (|c ^ finrank ℝ E| • φ.dilate hc).integrable _ x).trans ?_
  have hnorm : ∫ y, ‖(|c ^ finrank ℝ E| • φ.dilate hc) y‖ ∂μ = ∫ y, ‖φ y‖ ∂μ := by
    simpa [smul_apply, dilate_apply, norm_smul, inv_pow, inv_inv] using
      TauCeti.integral_norm_inv_pow_finrank_smul_comp_inv_smul (μ := μ) (⇑φ) (inv_ne_zero hc)
  rw [hnorm]
  gcongr

/-- **Convolutions of a function of integral zero, small as `c → 0`.** Let `g` and
`t ↦ ‖t‖ ‖g t‖` be integrable, and let `∫ g ∂μ = 0`. Then the convolutions of `g` with the
dilates `x ↦ |c ^ dim E| φ (c x)`, `c ≠ 0`, are at most `C * |c| ^ (dim E + 1)` in norm, with `C`
independent of `c`. The bound tends to `0` as `c → 0`, that is, when the kernel `φ_c` is spread
over a scale `|c|⁻¹ → ∞`. -/
theorem exists_norm_convolution_abs_pow_finrank_smul_dilate_le_mul_pow (φ : 𝓢(E, ℂ)) {g : E → F}
    (hg : Integrable g μ) (hg1 : Integrable (fun t ↦ ‖t‖ * ‖g t‖) μ) (hg0 : ∫ x, g x ∂μ = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {c : ℝ} (hc : c ≠ 0) (x : E),
      ‖(⇑(|c ^ finrank ℝ E| • φ.dilate hc) ⋆[lsmul ℂ ℂ, μ] g) x‖ ≤
        C * |c| ^ (finrank ℝ E + 1) := by
  set Λ := SchwartzMap.seminorm ℝ 0 1 φ
  have hΛ (u v : E) : ‖φ u - φ v‖ ≤ Λ * ‖u - v‖ := by
    simpa only [norm_sub_rev] using φ.norm_sub_le_seminorm_mul_norm ℝ (x := u) (y := v)
  refine ⟨Λ * ∫ t, ‖t‖ * ‖g t‖ ∂μ, by positivity, fun {c} hc x ↦ ?_⟩
  have hle (t : E) : ‖(|c ^ finrank ℝ E| • φ.dilate hc) (x - t) -
      (|c ^ finrank ℝ E| • φ.dilate hc) x‖ ≤ Λ * |c| ^ (finrank ℝ E + 1) * ‖t‖ := by
    simp only [smul_apply, dilate_apply, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_abs,
      abs_pow]
    calc
      |c| ^ finrank ℝ E * ‖φ (c • (x - t)) - φ (c • x)‖
          ≤ |c| ^ finrank ℝ E * (Λ * ‖c • (x - t) - c • x‖) := by
            gcongr
            exact hΛ _ _
      _ = Λ * |c| ^ (finrank ℝ E + 1) * ‖t‖ := by
            rw [← smul_sub, sub_sub_cancel_left, norm_smul, norm_neg, Real.norm_eq_abs]
            ring
  generalize |c ^ finrank ℝ E| • φ.dilate hc = φc at hle ⊢
  have h₁ : Integrable (fun t ↦ φc (x - t) • g t) μ :=
    φc.integrable_sub_smul le_rfl (memLp_one_iff_integrable.2 hg) x
  have h₂ : Integrable (fun t ↦ φc x • g t) μ := hg.smul _
  have h : (⇑φc ⋆[lsmul ℂ ℂ, μ] g) x = ∫ t, (φc (x - t) - φc x) • g t ∂μ := by
    rw [convolution_lsmul_swap]
    simp only [sub_smul]
    rw [integral_sub h₁ h₂, integral_smul, hg0, smul_zero, sub_zero]
  rw [h]
  refine (norm_integral_le_of_norm_le (hg1.const_mul (Λ * |c| ^ (finrank ℝ E + 1)))
    (.of_forall fun t ↦ ?_)).trans_eq ?_
  · rw [norm_smul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hle t) (norm_nonneg _)
  · rw [integral_const_mul]
    ring

end SchwartzMap
