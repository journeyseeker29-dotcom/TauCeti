/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.Convolution
import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution

/-!
# Identities for convolutions of Schwartz functions

For Schwartz functions `f` and `g` with values in complex normed spaces and a continuous bilinear
map `B`:

* `SchwartzMap.coe_convolution`: the convolution of `f` and `g` as Schwartz functions is their
  convolution as functions.
* `SchwartzMap.integral_convolution`: the integral of the convolution is `B (∫ f) (∫ g)`.

For complex-valued Schwartz functions `f` and `g` and a Schwartz function `h` with values in a
complex normed space:

* `SchwartzMap.convolution_left_comm`: `f ⋆ (g ⋆ h) = g ⋆ (f ⋆ h)`.
-/

public section

open ContinuousLinearMap MeasureTheory
open scoped Convolution SchwartzMap

namespace SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The convolution of Schwartz functions is the convolution of functions. It is
`SchwartzMap.convolution_apply` without completeness of the target space: if that space is not
complete, both sides are `0`. The spaces of values of `f` and `g` have to be complete, since
otherwise only the left side is `0` in general. -/
theorem coe_convolution {F₁ F₂ F₃ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℂ F₁]
    [CompleteSpace F₁] [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] [CompleteSpace F₂]
    [NormedAddCommGroup F₃] [NormedSpace ℂ F₃] (B : F₁ →L[ℂ] F₂ →L[ℂ] F₃) (f : 𝓢(E, F₁))
    (g : 𝓢(E, F₂)) : ⇑(convolution B f g) = f ⋆[B] g := by
  funext x
  by_cases hF : CompleteSpace F₃
  · exact convolution_apply _ f g x
  · simp [convolution_eq_zero_of_not_completeSpace_target _ hF, MeasureTheory.convolution_def,
      integral_of_not_completeSpace hF]

/-- **Convolutions with scalar Schwartz functions commute**: `f ⋆ (g ⋆ h) = g ⋆ (f ⋆ h)` for
complex-valued `f` and `g`. -/
theorem convolution_left_comm (f g : 𝓢(E, ℂ)) (h : 𝓢(E, F)) :
    convolution (lsmul ℂ ℂ) f (convolution (lsmul ℂ ℂ) g h) =
      convolution (lsmul ℂ ℂ) g (convolution (lsmul ℂ ℂ) f h) := by
  by_cases hF : CompleteSpace F
  swap
  · simp [convolution_eq_zero_of_not_completeSpace_target _ hF]
  refine (FourierTransform.fourierCLE ℂ 𝓢(E, F)).injective (SchwartzMap.ext fun ξ ↦ ?_)
  simp only [FourierTransform.fourierCLE_apply, fourier_convolution, pairing_apply_apply,
    lsmul_apply]
  exact smul_comm _ _ _

/-- **The integral of a convolution of Schwartz functions.** For a continuous bilinear map `B`, it
is `B (∫ f) (∫ g)`. Only the target space has to be complete: if one of the other two spaces is not
complete, both sides are `0`. -/
theorem integral_convolution {F₁ F₂ F₃ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℂ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] [NormedAddCommGroup F₃] [NormedSpace ℂ F₃]
    [CompleteSpace F₃] (B : F₁ →L[ℂ] F₂ →L[ℂ] F₃) (f : 𝓢(E, F₁)) (g : 𝓢(E, F₂)) :
    ∫ x, convolution B f g x = B (∫ x, f x) (∫ x, g x) := by
  by_cases h₁ : CompleteSpace F₁
  swap
  · simp [convolution_eq_zero_of_not_completeSpace_left B h₁, integral_of_not_completeSpace h₁]
  by_cases h₂ : CompleteSpace F₂
  swap
  · simp [convolution_eq_zero_of_not_completeSpace_right B h₂, integral_of_not_completeSpace h₂]
  simp only [convolution_apply]
  exact MeasureTheory.integral_convolution B f.integrable g.integrable

end SchwartzMap
