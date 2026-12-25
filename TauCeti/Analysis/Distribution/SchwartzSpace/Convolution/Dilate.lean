/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution
public import TauCeti.Analysis.Distribution.SchwartzSpace.Dilation
import TauCeti.Analysis.Convolution.Basic
import TauCeti.MeasureTheory.Integral.Dilation

/-!
# Convolutions with the dilates of a Schwartz function

For a complex-valued Schwartz function `φ` on a real inner product space `E` of dimension `n` and
`c ≠ 0`, let `φ_c x = |c ^ n| φ (c x)`. This file evaluates and bounds the convolutions `φ_c ⋆ f`
with a Schwartz function `f`: it computes `φ_c ⋆ f` where `f` is constant, and bounds
`φ_c ⋆ f` uniformly in the scale. These are the evaluations and uniform bounds of convolutions of a
cutoff with dilated kernels used for identities such as `Π_b 1 = b` for paraproducts.

* `SchwartzMap.support_convolution_abs_smul_dilate_subset`: if `φ` and `f` have topological support
  in `ball 0 R` and `ball 0 ρ`, then `φ_c ⋆ f` has its support in `ball 0 (|c|⁻¹ * R + ρ)`.
* `SchwartzMap.norm_convolution_abs_smul_dilate_le`: `‖(φ_c ⋆ f) x‖ ≤ (∫ ‖φ‖) * M`
  for every `c ≠ 0` and `x` if `‖f‖ ≤ M`.
* `SchwartzMap.convolution_abs_smul_dilate_apply_of_eq`: `(φ_c ⋆ f) x = (∫ φ) a` if `φ` has
  topological support in `ball 0 R` and `f = a` on `ball x (|c|⁻¹ * R)`.
* `SchwartzMap.exists_norm_convolution_abs_smul_dilate_le_mul_pow`: if `∫ f = 0`, then
  `‖φ_c ⋆ f‖ ≤ C |c| ^ (n + 1)` with `C` independent of `c`. The bound is small as `c → 0`,
  that is, when the kernel `φ_c` is spread over a scale `|c|⁻¹ → ∞`.
-/

public section

open ContinuousLinearMap MeasureTheory Metric Module
open scoped Convolution SchwartzMap

namespace SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The integral of the normalized dilate `x ↦ |c ^ n| φ (c x)`, `c ≠ 0`, equals `∫ φ`. -/
theorem integral_abs_smul_dilate {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : 𝓢(E, F)) {c : ℝ} (hc : c ≠ 0) :
    ∫ y, (|c ^ finrank ℝ E| • φ.dilate hc) y = ∫ y, φ y := by
  simp only [smul_apply, dilate_apply]
  rw [integral_smul, Measure.integral_comp_smul volume]
  simp only [smul_smul]
  rw [← abs_mul, mul_inv_cancel₀ (pow_ne_zero _ hc), abs_one, one_smul]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- If `φ` has topological support in `ball 0 R`, then `x ↦ |c ^ n| φ (c x)`, `c ≠ 0`, has
topological support in `ball 0 (|c|⁻¹ * R)`. -/
private theorem tsupport_abs_smul_dilate_subset {φ : 𝓢(E, ℂ)} {R : ℝ}
    (hφ : tsupport φ ⊆ ball 0 R) {c : ℝ} (hc : c ≠ 0) :
    tsupport (|c ^ finrank ℝ E| • φ.dilate hc) ⊆ ball 0 (|c|⁻¹ * R) :=
  (tsupport_smul_subset_right (fun _ : E ↦ |c ^ finrank ℝ E|) _).trans
    (tsupport_dilate_subset hφ hc)

/-- If `φ` has topological support in `ball 0 R` and `g` in `ball 0 ρ`, the convolution of
`x ↦ |c ^ dim E| φ (c x)`, `c ≠ 0`, with `g` has its support in `ball 0 (|c|⁻¹ * R + ρ)`. -/
theorem support_convolution_abs_smul_dilate_subset {φ : 𝓢(E, ℂ)} {g : 𝓢(E, F)} {R ρ : ℝ}
    (hφ : tsupport φ ⊆ ball 0 R) (hg : tsupport g ⊆ ball 0 ρ) {c : ℝ} (hc : c ≠ 0) :
    Function.support (convolution (lsmul ℂ ℂ) (|c ^ finrank ℝ E| • φ.dilate hc) g) ⊆
      ball 0 (|c|⁻¹ * R + ρ) := by
  rw [funext (convolution_lsmul_apply _ g)]
  refine (support_convolution_subset _).trans ?_
  rintro _ ⟨a, ha, b, hb, rfl⟩
  have hsupp : a ∈ tsupport (|c ^ finrank ℝ E| • φ.dilate hc) := subset_tsupport _ ha
  have h₁ := mem_ball_zero_iff.1 (tsupport_abs_smul_dilate_subset hφ hc hsupp)
  have h₂ := mem_ball_zero_iff.1 (hg (subset_tsupport _ hb))
  exact mem_ball_zero_iff.2 ((norm_add_le a b).trans_lt (add_lt_add h₁ h₂))

/-- If `φ` has topological support in `ball 0 R` and `f` is the constant `a` on
`ball x (|c|⁻¹ * R)`, `c ≠ 0`, then the convolution of `y ↦ |c ^ dim E| φ (c y)` with `f` has the
value `(∫ φ) • a` at `x`. -/
theorem convolution_abs_smul_dilate_apply_of_eq [CompleteSpace F] {φ : 𝓢(E, ℂ)} {R : ℝ}
    (hφ : tsupport φ ⊆ ball 0 R) {c : ℝ} (hc : c ≠ 0) {f : 𝓢(E, F)} {x : E} {a : F}
    (hf : ∀ y ∈ ball x (|c|⁻¹ * R), f y = a) :
    convolution (lsmul ℂ ℂ) (|c ^ finrank ℝ E| • φ.dilate hc) f x = (∫ y, φ y) • a := by
  have hsupp : Function.support (fun t ↦ (|c ^ finrank ℝ E| • φ.dilate hc) t) ⊆
      ball 0 (|c|⁻¹ * R) :=
    (subset_tsupport _).trans (tsupport_abs_smul_dilate_subset hφ hc)
  rw [convolution_lsmul_apply]
  by_cases hball : x ∈ ball x (|c|⁻¹ * R)
  · have hfx : f x = a := hf x hball
    have hg : ∀ y ∈ ball x (|c|⁻¹ * R), f y = f x := fun y hy ↦ (hf y hy).trans hfx.symm
    rw [convolution_eq_right' (L := lsmul ℂ ℂ) hsupp hg]
    simp only [lsmul_apply]
    rw [integral_smul_const, hfx, integral_abs_smul_dilate φ hc]
  · have hrad : |c|⁻¹ * R ≤ 0 := by
      simpa [mem_ball, dist_self] using hball
    have hφ0 : φ = 0 := by
      ext y
      by_contra hy
      have hyR : ‖y‖ < R := mem_ball_zero_iff.1 (hφ (subset_tsupport _ hy))
      have : 0 < R := (norm_nonneg y).trans_lt hyR
      exact not_lt.2 hrad (mul_pos (inv_pos.2 (abs_pos.2 hc)) this)
    subst hφ0
    have hz : (|c ^ finrank ℝ E| • (0 : 𝓢(E, ℂ)).dilate hc) = 0 := by ext y; simp
    rw [hz]
    simp

/-- If `‖f‖ ≤ M`, the convolutions of `f` with the dilates `x ↦ |c ^ dim E| φ (c x)`, `c ≠ 0`, are
at most `(∫ ‖φ‖) * M`. -/
theorem norm_convolution_abs_smul_dilate_le (φ : 𝓢(E, ℂ)) {c : ℝ} (hc : c ≠ 0)
    {f : 𝓢(E, F)} {M : ℝ} (hf : ∀ y, ‖f y‖ ≤ M) (x : E) :
    ‖convolution (lsmul ℂ ℂ) (|c ^ finrank ℝ E| • φ.dilate hc) f x‖ ≤ (∫ y, ‖φ y‖) * M := by
  rw [convolution_lsmul_apply]
  by_cases hF : CompleteSpace F
  · have hM : ‖f.toLp ⊤‖ ≤ M := Lp.norm_le_of_ae_bound_top ((norm_nonneg _).trans (hf 0))
      ((f.coeFn_toLp ENNReal.top_ne_zero volume).mono fun y hy ↦ by rw [hy]; exact hf y)
    rw [convolution_congr (lsmul ℂ ℂ) (.refl _ _)
      (f.coeFn_toLp ENNReal.top_ne_zero volume).symm]
    refine (norm_convolution_lsmul_le_integral_norm_mul_norm
      (|c ^ finrank ℝ E| • φ.dilate hc).integrable (f.toLp ⊤) x).trans ?_
    have hnorm : ∫ y, ‖(|c ^ finrank ℝ E| • φ.dilate hc) y‖ = ∫ y, ‖φ y‖ := by
      simpa [smul_apply, dilate_apply, norm_smul, inv_pow, inv_inv] using
        TauCeti.integral_norm_inv_pow_finrank_smul_comp_inv_smul (μ := volume) (⇑φ)
          (inv_ne_zero hc)
    rw [hnorm]
    gcongr
  · simp only [MeasureTheory.convolution_def, integral_of_not_completeSpace hF, norm_zero]
    exact mul_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) ((norm_nonneg _).trans (hf 0))

/-- **Convolutions of a function of integral zero, small as `c → 0`.** Let `∫ g = 0`. Then the
convolutions of `g` with the dilates `x ↦ |c ^ dim E| φ (c x)`, `c ≠ 0`, are at most
`C * |c| ^ (dim E + 1)` in norm, with `C` independent of `c`. The bound tends to `0` as `c → 0`,
that is, when the kernel `φ_c` is spread over a scale `|c|⁻¹ → ∞`. -/
theorem exists_norm_convolution_abs_smul_dilate_le_mul_pow (φ : 𝓢(E, ℂ)) {g : 𝓢(E, F)}
    (hg0 : ∫ x, g x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {c : ℝ} (hc : c ≠ 0) (x : E),
      ‖convolution (lsmul ℂ ℂ) (|c ^ finrank ℝ E| • φ.dilate hc) g x‖ ≤
        C * |c| ^ (finrank ℝ E + 1) := by
  set Λ := SchwartzMap.seminorm ℝ 0 1 φ
  have hΛ (u v : E) : ‖φ u - φ v‖ ≤ Λ * ‖u - v‖ := by
    simpa only [norm_sub_rev] using φ.norm_sub_le_seminorm_mul_norm ℝ (x := u) (y := v)
  refine ⟨Λ * ∫ t, ‖t‖ ^ 1 * ‖g t‖, by positivity, fun {c} hc x ↦ ?_⟩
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
  have h₁ : Integrable fun t ↦ φc (x - t) • g t :=
    φc.integrable_sub_smul le_rfl (memLp_one_iff_integrable.2 g.integrable) x
  have h₂ : Integrable fun t ↦ φc x • g t := g.integrable.smul _
  have h : convolution (lsmul ℂ ℂ) φc g x = ∫ t, (φc (x - t) - φc x) • g t := by
    rw [convolution_lsmul_apply, MeasureTheory.convolution_eq_swap]
    simp only [lsmul_apply, sub_smul]
    rw [integral_sub h₁ h₂, integral_smul, hg0, smul_zero, sub_zero]
  rw [h]
  refine (norm_integral_le_of_norm_le ((g.integrable_pow_mul volume 1).const_mul
    (Λ * |c| ^ (finrank ℝ E + 1))) (.of_forall fun t ↦ ?_)).trans_eq ?_
  · rw [norm_smul, pow_one, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hle t) (norm_nonneg _)
  · rw [integral_const_mul]
    ring

end SchwartzMap
