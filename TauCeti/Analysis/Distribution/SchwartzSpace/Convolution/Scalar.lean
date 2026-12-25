/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.Convolution
import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution

/-!
# Convolutions with scalar Schwartz functions

For complex-valued Schwartz functions `f` and `g` and a Schwartz function `h` with values in a
complex normed space:

* `SchwartzMap.coe_convolution_lsmul`: `f ⋆ h` is the convolution of the functions `f` and `h`.
* `SchwartzMap.convolution_left_comm`: `f ⋆ (g ⋆ h) = g ⋆ (f ⋆ h)`.
* `SchwartzMap.integral_convolution_lsmul`: `∫ f ⋆ h = (∫ f) • ∫ h`.
-/

public section

open ContinuousLinearMap MeasureTheory
open scoped Convolution SchwartzMap

namespace SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The convolution of a complex-valued Schwartz function `f` with a Schwartz function `g` is the
convolution of functions. It is `SchwartzMap.convolution_apply` without completeness: if `F` is not
complete, both sides are `0`. -/
theorem coe_convolution_lsmul (f : 𝓢(E, ℂ)) (g : 𝓢(E, F)) :
    ⇑(convolution (lsmul ℂ ℂ) f g) = f ⋆[lsmul ℂ ℂ] g := by
  funext x
  by_cases hF : CompleteSpace F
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

/-- The integral of the convolution of a complex-valued Schwartz function `f` with a Schwartz
function `g` is `(∫ f) • ∫ g`. -/
theorem integral_convolution_lsmul (f : 𝓢(E, ℂ)) (g : 𝓢(E, F)) :
    ∫ x, convolution (lsmul ℂ ℂ) f g x = (∫ x, f x) • ∫ x, g x := by
  by_cases hF : CompleteSpace F
  · simp only [coe_convolution_lsmul]
    rw [MeasureTheory.integral_convolution _ f.integrable g.integrable, lsmul_apply]
  · rw [integral_of_not_completeSpace hF, integral_of_not_completeSpace hF, smul_zero]

end SchwartzMap
