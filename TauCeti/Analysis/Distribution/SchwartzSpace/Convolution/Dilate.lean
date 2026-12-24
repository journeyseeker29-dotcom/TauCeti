/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.Convolution
public import TauCeti.Analysis.Distribution.SchwartzSpace.Dilation
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Convolutions with the dilates of a Schwartz function

For a Schwartz function `φ` on a real inner product space `E` of dimension `n` and `c > 0`, the
dilate `φ_c x = |c ^ n| φ (c x)` has the same integral as `φ`
(`SchwartzMap.integral_abs_smul_dilate`), and its support shrinks by the factor `c⁻¹`
(`SchwartzMap.tsupport_abs_smul_dilate_subset`). This file bounds the convolutions `φ_c ⋆ f`:

* `SchwartzMap.norm_convolution_abs_smul_dilate_le`: they are at most `‖φ‖₁ sup ‖f‖`.
* `SchwartzMap.convolution_abs_smul_dilate_apply_of_eq`: `(φ_c ⋆ f) x = (∫ φ) a` if `f = a` on the
  ball around `x` that contains the support of `φ_c (x - ·)`.
* `SchwartzMap.exists_norm_convolution_abs_smul_dilate_le_mul_pow`: if `g` has compact support and
  `∫ g = 0`, then `‖φ_c ⋆ g‖ ≤ C c ^ (n + 1)`.
-/

public section

open ContinuousLinearMap MeasureTheory Metric Module
open scoped FourierTransform SchwartzMap

namespace SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- If `φ` has topological support in `ball 0 R`, then `x ↦ |c ^ dim E| φ (c x)`, `c > 0`, has
topological support in `ball 0 (c⁻¹ * R)`. -/
theorem tsupport_abs_smul_dilate_subset {φ : 𝓢(E, ℂ)} {R : ℝ} (hφ : tsupport φ ⊆ ball 0 R) {c : ℝ}
    (hc : 0 < c) : tsupport (|c ^ finrank ℝ E| • φ.dilate hc.ne') ⊆ ball 0 (c⁻¹ * R) := by
  rw [FunLike.coe_smul, coe_dilate]
  refine (tsupport_smul_subset_right (fun _ : E ↦ |c ^ finrank ℝ E|) _).trans fun x hx ↦ ?_
  have h := hφ (tsupport_comp_subset_preimage φ (f := fun u : E ↦ c • u) (by fun_prop) hx)
  rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hc.le] at h
  rwa [mem_ball_zero_iff, lt_inv_mul_iff₀ hc]

/-- If `φ` has topological support in `ball 0 R` and `g` in `ball 0 ρ`, the convolution of
`x ↦ |c ^ dim E| φ (c x)`, `c > 0`, with `g` has its support in `ball 0 (c⁻¹ * R + ρ)`. -/
theorem support_convolution_abs_smul_dilate_subset [CompleteSpace F] {φ : 𝓢(E, ℂ)} {g : 𝓢(E, F)}
    {R ρ : ℝ} (hφ : tsupport φ ⊆ ball 0 R) (hg : tsupport g ⊆ ball 0 ρ) {c : ℝ} (hc : 0 < c) :
    Function.support (convolution (lsmul ℂ ℂ) (|c ^ finrank ℝ E| • φ.dilate hc.ne') g) ⊆
      ball 0 (c⁻¹ * R + ρ) := by
  rw [funext (convolution_apply _ _ g)]
  refine (support_convolution_subset _).trans ?_
  rintro _ ⟨a, ha, b, hb, rfl⟩
  have h₁ := mem_ball_zero_iff.1 (tsupport_abs_smul_dilate_subset hφ hc (subset_tsupport _ ha))
  have h₂ := mem_ball_zero_iff.1 (hg (subset_tsupport _ hb))
  exact mem_ball_zero_iff.2 ((norm_add_le a b).trans_lt (add_lt_add h₁ h₂))

/-- Convolutions with two complex-valued Schwartz functions commute. -/
theorem convolution_left_comm [CompleteSpace F] (f g : 𝓢(E, ℂ)) (h : 𝓢(E, F)) :
    convolution (lsmul ℂ ℂ) f (convolution (lsmul ℂ ℂ) g h) =
      convolution (lsmul ℂ ℂ) g (convolution (lsmul ℂ ℂ) f h) := by
  refine (FourierTransform.fourierCLE ℂ 𝓢(E, F)).injective (SchwartzMap.ext fun ξ ↦ ?_)
  simp only [FourierTransform.fourierCLE_apply, fourier_convolution, pairing_apply_apply,
    lsmul_apply]
  exact smul_comm _ _ _

private theorem abs_smul_integral_comp_smul {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : E → G) {c : ℝ} (hc : c ≠ 0) :
    |c ^ finrank ℝ E| • ∫ x, f (c • x) = ∫ x, f x := by
  rw [Measure.integral_comp_smul, smul_smul, ← abs_mul, mul_inv_cancel₀ (pow_ne_zero _ hc), abs_one,
    one_smul]

/-- For `c ≠ 0`, the dilate `x ↦ |c ^ dim E| φ (c x)` has the same integral as `φ`. -/
theorem integral_abs_smul_dilate (φ : 𝓢(E, ℂ)) {c : ℝ} (hc : c ≠ 0) :
    ∫ x, (|c ^ finrank ℝ E| • φ.dilate hc) x = ∫ x, φ x := by
  simp only [smul_apply, dilate_apply]
  rw [integral_smul, abs_smul_integral_comp_smul φ hc]

/-- If `φ` is supported in `ball 0 R`, `R > 0`, and `f` is the constant `a` on `ball x (c⁻¹ * R)`,
`c > 0`, then the convolution of `y ↦ |c ^ dim E| φ (c y)` with `f` has the value `(∫ φ) • a` at
`x`. -/
theorem convolution_abs_smul_dilate_apply_of_eq [CompleteSpace F] {φ : 𝓢(E, ℂ)} {R : ℝ}
    (hφ : tsupport φ ⊆ ball 0 R) (hR : 0 < R) {c : ℝ} (hc : 0 < c) {f : 𝓢(E, F)} {x : E} {a : F}
    (hf : ∀ y ∈ ball x (c⁻¹ * R), f y = a) :
    convolution (lsmul ℂ ℂ) (|c ^ finrank ℝ E| • φ.dilate hc.ne') f x = (∫ y, φ y) • a := by
  have hx : f x = a := hf x (mem_ball_self (by positivity))
  rw [convolution_apply, convolution_eq_right' _
    ((subset_tsupport _).trans (tsupport_abs_smul_dilate_subset hφ hc))
    fun y hy ↦ (hf y hy).trans hx.symm, hx]
  simp only [lsmul_apply]
  rw [integral_smul_const, integral_abs_smul_dilate]

/-- If `‖f‖ ≤ M`, the convolutions of `f` with the dilates `x ↦ |c ^ dim E| φ (c x)`, `c ≠ 0`, are
at most `(∫ ‖φ‖) * M`. -/
theorem norm_convolution_abs_smul_dilate_le [CompleteSpace F] (φ : 𝓢(E, ℂ)) {c : ℝ} (hc : c ≠ 0)
    {f : 𝓢(E, F)} {M : ℝ} (hf : ∀ y, ‖f y‖ ≤ M) (x : E) :
    ‖convolution (lsmul ℂ ℂ) (|c ^ finrank ℝ E| • φ.dilate hc) f x‖ ≤ (∫ y, ‖φ y‖) * M := by
  have h : ∫ y, ‖(|c ^ finrank ℝ E| • φ.dilate hc) y‖ = ∫ y, ‖φ y‖ := by
    simp only [smul_apply, dilate_apply, norm_smul, Real.norm_eq_abs, abs_abs]
    rw [integral_const_mul, ← smul_eq_mul, abs_smul_integral_comp_smul (fun y ↦ ‖φ y‖) hc]
  rw [convolution_apply, convolution_def, ← h, ← integral_mul_const]
  refine norm_integral_le_of_norm_le
    ((|c ^ finrank ℝ E| • φ.dilate hc).integrable.norm.mul_const M) (.of_forall fun y ↦ ?_)
  rw [lsmul_apply, norm_smul]
  gcongr
  exact hf _

/-- **Convolutions of a function of integral zero at large scales.** Let `g` have compact support
and `∫ g = 0`. Then the convolutions of `g` with the dilates `x ↦ |c ^ dim E| φ (c x)`, `c > 0`, are
at most `C * c ^ (dim E + 1)`, with `C` independent of `c`. -/
theorem exists_norm_convolution_abs_smul_dilate_le_mul_pow (φ : 𝓢(E, ℂ)) {g : 𝓢(E, ℂ)}
    (hg : HasCompactSupport g) (hg0 : ∫ x, g x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {c : ℝ} (hc : 0 < c) (x : E),
      ‖convolution (lsmul ℂ ℂ) (|c ^ finrank ℝ E| • φ.dilate hc.ne') g x‖ ≤
        C * c ^ (finrank ℝ E + 1) := by
  obtain ⟨ρ, hρ, hgρ⟩ := hg.isCompact.isBounded.subset_ball_lt 0 0
  set Λ := SchwartzMap.seminorm ℝ 0 1 φ
  have hΛ0 : 0 ≤ Λ := apply_nonneg _ _
  have hΛ (u v : E) : ‖φ u - φ v‖ ≤ Λ * ‖u - v‖ :=
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun z _ ↦ φ.differentiableAt)
      (fun z _ ↦ by rw [← norm_iteratedFDeriv_one]; exact φ.norm_iteratedFDeriv_le_seminorm ℝ 1 z)
      (Set.mem_univ v) (Set.mem_univ u)
  let L : ℂ →L[ℂ] ℂ →L[ℂ] ℂ := (lsmul ℂ ℂ).flip
  refine ⟨‖L‖ * (∫ x, ‖g x‖) * (Λ * ρ), by positivity, fun {c} hc x ↦ ?_⟩
  rw [convolution_apply, ← MeasureTheory.convolution_flip]
  refine (norm_convolution_le_of_integral_eq_zero L (R := ρ)
    (w := c ^ finrank ℝ E * (Λ * (c * ρ))) (by positivity) g.integrable hg0
    ((subset_tsupport _).trans hgρ) (SchwartzMap.continuous _).aestronglyMeasurable
    fun y hy ↦ ?_).trans_eq (by ring)
  rw [dist_eq_norm, smul_apply, smul_apply, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_abs,
    abs_of_pos (by positivity), dilate_apply, dilate_apply]
  gcongr
  refine (hΛ _ _).trans ?_
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg hc.le]
  gcongr
  exact (mem_ball_iff_norm.1 hy).le

end SchwartzMap
