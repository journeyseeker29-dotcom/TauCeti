/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral

/-!
# Integrals of normalized translated dilates

Let `E` be a real normed space of dimension `n`, let `c ≠ 0` and `a : E`. For every function `g`
on `E`, the normalized translated dilate `x ↦ |cⁿ| • g (c • (x - a))` has the same integral and
the same `L¹` norm as `g`, for every additive Haar measure. The scale `c` may be negative. The case
`a = 0`, with `c = ε⁻¹` for `ε > 0`, is
`TauCeti.integral_inv_pow_finrank_smul_comp_inv_smul`.

## Main results

* `TauCeti.integral_abs_pow_finrank_smul_comp_smul_sub`: the integral.
* `TauCeti.integral_norm_abs_pow_finrank_smul_comp_smul_sub`: the `L¹` norm.
-/

public section

namespace TauCeti

open MeasureTheory Module

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {c : ℝ}

/-- For `c ≠ 0`, the normalized translated dilate `x ↦ |c ^ dim E| • g (c • (x - a))` of a function
`g` has the same integral as `g`. -/
theorem integral_abs_pow_finrank_smul_comp_smul_sub (g : E → V) (hc : c ≠ 0) (a : E) :
    ∫ x, |c ^ finrank ℝ E| • g (c • (x - a)) ∂μ = ∫ x, g x ∂μ := by
  rw [integral_sub_right_eq_self (μ := μ) (fun x ↦ |c ^ finrank ℝ E| • g (c • x)) a,
    integral_smul, Measure.integral_comp_smul μ g c, abs_inv,
    smul_inv_smul₀ (abs_ne_zero.2 (pow_ne_zero _ hc))]

/-- For `c ≠ 0`, the normalized translated dilate `x ↦ |c ^ dim E| • g (c • (x - a))` of a function
`g` has the same `L¹` norm as `g`. -/
theorem integral_norm_abs_pow_finrank_smul_comp_smul_sub (g : E → V) (hc : c ≠ 0) (a : E) :
    ∫ x, ‖|c ^ finrank ℝ E| • g (c • (x - a))‖ ∂μ = ∫ x, ‖g x‖ ∂μ := by
  simpa only [norm_smul, Real.norm_eq_abs, abs_abs, smul_eq_mul] using
    integral_abs_pow_finrank_smul_comp_smul_sub (μ := μ) (fun x ↦ ‖g x‖) hc a

end TauCeti
