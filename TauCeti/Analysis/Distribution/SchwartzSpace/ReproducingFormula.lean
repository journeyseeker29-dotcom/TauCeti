/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.Convolution
public import TauCeti.Analysis.Distribution.SchwartzSpace.Dilation
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.SchwartzSpace.RadialWavelet
import TauCeti.Analysis.Fourier.Continuous

/-!
# A discrete reproducing formula with compactly supported factors

For a function `g` on a real inner product space `E` of dimension `n` and `c ≠ 0` write
`g_c x = |c ^ n| g (c x)`. This file constructs Schwartz functions `Φ`, `ψ` and `θ` supported in a
given ball around `0`, with `∫ Φ = 1`, `∫ ψ = 0` and `∫ θ = 0`, such that

`Φ_{2 c} ⋆ f - Φ_c ⋆ f = θ_c ⋆ (ψ_c ⋆ f)`

for all `c ≠ 0` and all Schwartz functions `f`
(`SchwartzMap.exists_convolution_dilate_two_mul_sub_eq`). Summed over the scales `c = 2 ^ j`, it
writes `Φ_{2 ^ J} ⋆ f - Φ_{2 ^ (-J)} ⋆ f` as a finite sum of terms `θ_{2 ^ j} ⋆ (ψ_{2 ^ j} ⋆ f)`.

The formula is algebraic. If `φ` has integral `1` and `P x = 3 x ^ 2 - 2 x ^ 3`, then
`P q - P p = (3 (p + q) - 2 (p ^ 2 + p q + q ^ 2)) (q - p)`. With convolution as the product,
`p = φ_c` and `q = φ_{2 c}`, the left side is `Φ_{2 c} - Φ_c` for `Φ = 3 φ ⋆ φ - 2 φ ⋆ φ ⋆ φ`, and
the two factors on the right are `θ_c` and `ψ_c`. The integral of `ψ = φ_2 - φ` is `1 - 1 = 0`, and
that of `θ` is `P' 1 = 0`. The identity is checked on the Fourier side, where dilation acts by
`SchwartzMap.fourier_abs_smul_dilate_apply`.

## References

* G. David and J.-L. Journé, *A boundedness criterion for generalized Calderón–Zygmund
  operators*, Ann. of Math. 120 (1984), 371–397.
* E. M. Stein, *Harmonic Analysis*, Princeton University Press, 1993, Ch. VII, §3.
-/

public section

open ContinuousLinearMap MeasureTheory Metric Module
open scoped FourierTransform SchwartzMap

namespace SchwartzMap

/-- A Schwartz function that vanishes for `3 / 4 * r < ‖x‖`, `r > 0`, has its topological support
in `ball 0 r`. -/
private theorem tsupport_subset_ball {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : 𝓢(E, ℂ)} {r : ℝ} (hr : 0 < r)
    (hf : ∀ x, 3 / 4 * r < ‖x‖ → f x = 0) : tsupport f ⊆ ball 0 r :=
  (closure_minimal (fun x hx ↦ mem_closedBall_zero_iff.2 (not_lt.1 (mt (hf x) hx)))
    isClosed_closedBall).trans (closedBall_subset_ball (by linarith))

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- For `c ≠ 0`, the Fourier transform of the dilate `x ↦ |c ^ dim E| f (c x)`, which has the same
integral as `f`, is `y ↦ 𝓕 f (c⁻¹ y)`. -/
theorem fourier_abs_smul_dilate_apply (f : 𝓢(E, F)) {c : ℝ} (hc : c ≠ 0) (y : E) :
    𝓕 (|c ^ finrank ℝ E| • f.dilate hc) y = 𝓕 f (c⁻¹ • y) := by
  rw [FourierTransform.fourier_smul, smul_apply, fourier_dilate_apply,
    smul_inv_smul₀ (abs_ne_zero.2 (pow_ne_zero _ hc))]

/-- If `f x = 0` for `s < ‖x‖` and `g x = 0` for `t < ‖x‖`, then `(f ⋆ g) x = 0` for
`s + t < ‖x‖`. -/
private theorem convolution_apply_eq_zero {f g : 𝓢(E, ℂ)} {s t : ℝ}
    (hf : ∀ x, s < ‖x‖ → f x = 0) (hg : ∀ x, t < ‖x‖ → g x = 0) (x : E) (hx : s + t < ‖x‖) :
    convolution (lsmul ℂ ℂ) f g x = 0 := by
  rw [convolution_apply]
  by_contra h
  obtain ⟨a, ha, b, hb, rfl⟩ := support_convolution_subset _ h
  linarith [norm_add_le a b, not_lt.1 (mt (hf a) ha), not_lt.1 (mt (hg b) hb)]

/-- For every `r > 0` there is a Schwartz function with integral `1` that vanishes for `r < ‖x‖`. -/
private theorem exists_integral_eq_one_of_pos {r : ℝ} (hr : 0 < r) :
    ∃ φ : 𝓢(E, ℂ), ∫ x, φ x = 1 ∧ ∀ x, r < ‖x‖ → φ x = 0 := by
  have hr' : r⁻¹ ≠ 0 := by positivity
  refine ⟨|r⁻¹ ^ finrank ℝ E| • (TauCeti.normalizedRadialBump E).dilate hr', ?_, fun x hx ↦ ?_⟩
  · rw [← Real.fourier_apply_zero, ← fourier_coe, fourier_abs_smul_dilate_apply, smul_zero,
      fourier_coe, Real.fourier_apply_zero, TauCeti.integral_normalizedRadialBump]
  · have h1 : 1 < ‖r⁻¹ • x‖ := by
      rwa [norm_smul, Real.norm_of_nonneg (by positivity), ← div_eq_inv_mul, one_lt_div hr]
    have h2 : r⁻¹ • x ∉ Function.support (TauCeti.normalizedRadialBump E) := by
      rw [TauCeti.support_normalizedRadialBump, mem_ball_zero_iff]; linarith
    simp [Function.notMem_support.1 h2]

/-- **A discrete reproducing formula.** For every `r > 0` there are Schwartz functions `Φ`, `ψ`,
`θ` with topological support in `ball 0 r`, `∫ Φ = 1`, `∫ ψ = 0` and `∫ θ = 0`, such that

`Φ_{2 c} ⋆ f - Φ_c ⋆ f = θ_c ⋆ (ψ_c ⋆ f)`, where `g_c x = |c ^ dim E| g (c x)`,

for every `c ≠ 0` and every Schwartz function `f` with values in a complex Banach space. -/
theorem exists_convolution_dilate_two_mul_sub_eq [CompleteSpace F] {r : ℝ} (hr : 0 < r) :
    ∃ Φ ψ θ : 𝓢(E, ℂ), tsupport Φ ⊆ ball 0 r ∧ tsupport ψ ⊆ ball 0 r ∧ tsupport θ ⊆ ball 0 r ∧
      ∫ x, Φ x = 1 ∧ ∫ x, ψ x = 0 ∧ ∫ x, θ x = 0 ∧ ∀ {c : ℝ} (hc : c ≠ 0) (f : 𝓢(E, F)),
        convolution (lsmul ℂ ℂ)
            (|(2 * c) ^ finrank ℝ E| • Φ.dilate (mul_ne_zero two_ne_zero hc)) f -
          convolution (lsmul ℂ ℂ) (|c ^ finrank ℝ E| • Φ.dilate hc) f =
        convolution (lsmul ℂ ℂ) (|c ^ finrank ℝ E| • θ.dilate hc)
          (convolution (lsmul ℂ ℂ) (|c ^ finrank ℝ E| • ψ.dilate hc) f) := by
  obtain ⟨φ, hφ, hφs⟩ := exists_integral_eq_one_of_pos (E := E) (by positivity : 0 < r / 4)
  set φ₂ : 𝓢(E, ℂ) := |(2 : ℝ) ^ finrank ℝ E| • φ.dilate two_ne_zero with hφ₂
  -- The Fourier transform turns convolutions into products and integrals into values at `0`.
  have hφ1 : 𝓕 φ 0 = 1 := by rw [fourier_coe, Real.fourier_apply_zero, hφ]
  have hφ₂1 : 𝓕 φ₂ 0 = 1 := by rw [hφ₂, fourier_abs_smul_dilate_apply, smul_zero, hφ1]
  have hφ₂s (x : E) (hx : r / 4 < ‖x‖) : φ₂ x = 0 := by
    simp [hφ₂, hφs ((2 : ℝ) • x) (by rw [norm_smul, Real.norm_two]; linarith [norm_nonneg x])]
  have h₁₁ := convolution_apply_eq_zero hφs hφs
  have h₁₂ := convolution_apply_eq_zero hφs hφ₂s
  have h₂₂ := convolution_apply_eq_zero hφ₂s hφ₂s
  have h₁₁₁ := convolution_apply_eq_zero hφs h₁₁
  refine ⟨(3 : ℂ) • convolution (lsmul ℂ ℂ) φ φ -
      (2 : ℂ) • convolution (lsmul ℂ ℂ) φ (convolution (lsmul ℂ ℂ) φ φ), φ₂ - φ,
    (3 : ℂ) • (φ + φ₂) - (2 : ℂ) • (convolution (lsmul ℂ ℂ) φ φ + convolution (lsmul ℂ ℂ) φ φ₂ +
      convolution (lsmul ℂ ℂ) φ₂ φ₂), tsupport_subset_ball hr fun x hx ↦ ?_,
    tsupport_subset_ball hr fun x hx ↦ ?_, tsupport_subset_ball hr fun x hx ↦ ?_, ?_, ?_, ?_,
    fun {c} hc f ↦ ?_⟩
  · simp [h₁₁ x (by linarith), h₁₁₁ x (by linarith)]
  · simp [hφs x (by linarith), hφ₂s x (by linarith)]
  · simp [hφs x (by linarith), hφ₂s x (by linarith), h₁₁ x (by linarith), h₁₂ x (by linarith),
      h₂₂ x (by linarith)]
  · rw [← Real.fourier_apply_zero, ← fourier_coe]
    simp [FourierTransform.fourier_sub, FourierTransform.fourier_smul, fourier_convolution, hφ1]
    norm_num
  · rw [← Real.fourier_apply_zero, ← fourier_coe]
    simp [FourierTransform.fourier_sub, hφ1, hφ₂1]
  · rw [← Real.fourier_apply_zero, ← fourier_coe]
    simp [FourierTransform.fourier_sub, FourierTransform.fourier_add,
      FourierTransform.fourier_smul, fourier_convolution, hφ1, hφ₂1]
    norm_num
  · refine (FourierTransform.fourierCLE ℂ 𝓢(E, F)).injective (SchwartzMap.ext fun ξ ↦ ?_)
    have h2 : 𝓕 φ₂ (c⁻¹ • ξ) = 𝓕 φ ((2 * c)⁻¹ • ξ) := by
      rw [hφ₂, fourier_abs_smul_dilate_apply, smul_smul, mul_inv]
    simp only [FourierTransform.fourierCLE_apply, FourierTransform.fourier_sub,
      fourier_convolution, sub_apply, pairing_apply_apply, lsmul_apply,
      fourier_abs_smul_dilate_apply, h2]
    simp only [FourierTransform.fourier_add, FourierTransform.fourier_smul, fourier_convolution,
      add_apply, smul_apply, pairing_apply_apply, lsmul_apply, h2, smul_eq_mul, smul_smul,
      ← sub_smul]
    congr 1
    ring

end SchwartzMap
