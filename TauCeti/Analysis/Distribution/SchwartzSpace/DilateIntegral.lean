/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.Convolution
public import TauCeti.Analysis.Distribution.SchwartzSpace.Dilation
import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution
import TauCeti.MeasureTheory.Integral.Dilation

/-!
# The `L¹` norm of a normalized dilate of a Schwartz function

For `c ≠ 0`, the normalized dilate `y ↦ |c ^ dim E| • φ (c y)` of a Schwartz function `φ` has the
same integral of the norm as `φ`.

## Main results

* `SchwartzMap.integral_norm_abs_smul_dilate`: `∫ y, ‖(|c ^ dim E| • φ.dilate hc) y‖ = ∫ y, ‖φ y‖`.
-/

public section

open MeasureTheory Module

namespace SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The normalized dilate `y ↦ |c ^ dim E| • φ (c y)`, `c ≠ 0`, has the same `L¹` norm as `φ`. -/
theorem integral_norm_abs_smul_dilate (φ : 𝓢(E, F)) {c : ℝ} (hc : c ≠ 0) :
    ∫ y, ‖(|c ^ finrank ℝ E| • φ.dilate hc) y‖ = ∫ y, ‖φ y‖ := by
  simp only [smul_apply, dilate_apply, norm_smul, Real.norm_eq_abs, abs_abs]
  rw [integral_const_mul, ← smul_eq_mul]
  have h' := TauCeti.integral_norm_inv_pow_finrank_smul_comp_inv_smul (μ := volume)
    (fun y ↦ φ y) (inv_ne_zero hc)
  simp only [inv_pow, inv_inv] at h'
  rw [← integral_smul]
  simp only [norm_smul, Real.norm_eq_abs] at h'
  exact h'

end SchwartzMap
