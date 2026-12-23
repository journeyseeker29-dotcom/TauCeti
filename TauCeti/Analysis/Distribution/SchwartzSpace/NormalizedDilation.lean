/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.SchwartzSpace.Dilation
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.Analysis.Calculus.BumpFunction.Translates
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.MeasureTheory.Integral.Dilation

/-!
# `L¹`-normalized dilates of Schwartz functions

For a Schwartz function `f` on a real normed space `E` with `n = Module.finrank ℝ E`, a centre `y`
and a scale `s ≠ 0`, this file defines the Schwartz function

`x ↦ (s ^ n)⁻¹ • f (s⁻¹ • (x - y))`.

At `y = 0` this is the dilate `f_s(x) = s⁻ⁿ f(x / s)` of Littlewood–Paley theory. In finite
dimension its integral against an additive Haar measure is that of `f` when `s > 0`, and its `L¹`
norm is that of `f` for every `s ≠ 0`.

## Main definitions

* `SchwartzMap.normalizedDilateAt`: the `L¹`-normalized dilate of `f` at centre `y` and scale `s`.

## Main results

* `SchwartzMap.tsupport_normalizedDilateAt_subset_closedBall`: its support.
* `SchwartzMap.integral_normalizedDilateAt`, `SchwartzMap.integral_norm_normalizedDilateAt`: its
  integral and its `L¹` norm.

## References

* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Chapter III,
  §2.2.
-/

public section

open Metric Module

namespace SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The **`L¹`-normalized dilate** `x ↦ (s ^ n)⁻¹ • f (s⁻¹ • (x - y))` of a Schwartz function `f`
at centre `y` and scale `s ≠ 0`, where `n = Module.finrank ℝ E`. -/
noncomputable def normalizedDilateAt (f : 𝓢(E, F)) (y : E) {s : ℝ} (hs : s ≠ 0) : 𝓢(E, F) :=
  (s ^ finrank ℝ E)⁻¹ • (f.dilate (inv_ne_zero hs)).compSubConstCLM ℝ y

/-- The normalized dilate is `(s ^ n)⁻¹` times the translate by `y` of the dilate by `s⁻¹`. -/
theorem normalizedDilateAt_def (f : 𝓢(E, F)) (y : E) {s : ℝ} (hs : s ≠ 0) :
    f.normalizedDilateAt y hs =
      (s ^ finrank ℝ E)⁻¹ • (f.dilate (inv_ne_zero hs)).compSubConstCLM ℝ y :=
  (rfl)

/-- The value of the normalized dilate at `x` is `(s ^ n)⁻¹ • f (s⁻¹ • (x - y))`. -/
@[simp]
theorem normalizedDilateAt_apply (f : 𝓢(E, F)) (y : E) {s : ℝ} (hs : s ≠ 0) (x : E) :
    f.normalizedDilateAt y hs x = (s ^ finrank ℝ E)⁻¹ • f (s⁻¹ • (x - y)) := by
  simp [normalizedDilateAt_def]

/-- The normalized dilate, as a function. -/
theorem coe_normalizedDilateAt (f : 𝓢(E, F)) (y : E) {s : ℝ} (hs : s ≠ 0) :
    ⇑(f.normalizedDilateAt y hs) = fun x ↦ (s ^ finrank ℝ E)⁻¹ • f (s⁻¹ • (x - y)) :=
  funext (f.normalizedDilateAt_apply y hs)

/-- At centre `0` and scale `1` the normalized dilate is `f` itself. -/
@[simp]
theorem normalizedDilateAt_zero_one (f : 𝓢(E, F)) :
    f.normalizedDilateAt 0 (s := 1) one_ne_zero = f := by
  ext x
  simp

/-- The normalized dilates of the zero function are zero. -/
@[simp]
theorem normalizedDilateAt_zero (y : E) {s : ℝ} (hs : s ≠ 0) :
    (0 : 𝓢(E, F)).normalizedDilateAt y hs = 0 := by
  ext x
  simp

/-- The normalized dilate of a sum is the sum of the normalized dilates. -/
theorem normalizedDilateAt_add (f g : 𝓢(E, F)) (y : E) {s : ℝ} (hs : s ≠ 0) :
    (f + g).normalizedDilateAt y hs = f.normalizedDilateAt y hs + g.normalizedDilateAt y hs := by
  ext x
  simp [smul_add]

/-- The normalized dilate of `-f` is the negative of that of `f`. -/
theorem normalizedDilateAt_neg (f : 𝓢(E, F)) (y : E) {s : ℝ} (hs : s ≠ 0) :
    (-f).normalizedDilateAt y hs = -f.normalizedDilateAt y hs := by
  ext x
  simp

/-- Normalized dilation commutes with multiplication by scalars. -/
theorem normalizedDilateAt_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F]
    [SMulCommClass ℝ 𝕜 F] (c : 𝕜) (f : 𝓢(E, F)) (y : E) {s : ℝ} (hs : s ≠ 0) :
    (c • f).normalizedDilateAt y hs = c • f.normalizedDilateAt y hs := by
  ext x
  simp only [normalizedDilateAt_apply, _root_.smul_apply]
  exact smul_comm _ _ _

/-- For `0 < s`, if `f` is supported in the closed ball of radius `r` about `0`, then its
normalized dilate is supported in the closed ball of radius `s * r` about `y`. -/
theorem tsupport_normalizedDilateAt_subset_closedBall {f : 𝓢(E, F)} {r : ℝ}
    (hf : tsupport f ⊆ closedBall 0 r) (y : E) {s : ℝ} (hs : 0 < s) :
    tsupport (f.normalizedDilateAt y hs.ne') ⊆ closedBall y (s * r) := by
  rw [coe_normalizedDilateAt]
  refine (tsupport_smul_subset_right (fun _ : E ↦ (s ^ finrank ℝ E)⁻¹)
    fun x ↦ f (s⁻¹ • (x - y))).trans ?_
  exact TauCeti.tsupport_comp_inv_smul_sub_subset_closedBall hf hs y

/-- The normalized dilates of a compactly supported Schwartz function are compactly supported. -/
theorem hasCompactSupport_normalizedDilateAt {f : 𝓢(E, F)} (hf : HasCompactSupport f) (y : E)
    {s : ℝ} (hs : s ≠ 0) : HasCompactSupport (f.normalizedDilateAt y hs) := by
  rw [coe_normalizedDilateAt]
  exact (hf.comp_inv_smul_sub hs y).smul_left (f := fun _ : E ↦ (s ^ finrank ℝ E)⁻¹)

section Integral

open MeasureTheory

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure]

/-- For `0 < s`, the normalized dilate has the same integral as `f`. -/
theorem integral_normalizedDilateAt (f : 𝓢(E, F)) (y : E) {s : ℝ} (hs : 0 < s) :
    ∫ x, f.normalizedDilateAt y hs.ne' x ∂μ = ∫ x, f x ∂μ := by
  simp only [normalizedDilateAt_apply]
  rw [integral_sub_right_eq_self (μ := μ) (fun z : E ↦ (s ^ finrank ℝ E)⁻¹ • f (s⁻¹ • z)) y]
  exact TauCeti.integral_inv_pow_finrank_smul_comp_inv_smul hs f

/-- For `s ≠ 0`, the normalized dilate has the same `L¹` norm `∫ ‖f‖` as `f`. -/
theorem integral_norm_normalizedDilateAt (f : 𝓢(E, F)) (y : E) {s : ℝ} (hs : s ≠ 0) :
    ∫ x, ‖f.normalizedDilateAt y hs x‖ ∂μ = ∫ x, ‖f x‖ ∂μ := by
  simp only [normalizedDilateAt_apply]
  rw [integral_sub_right_eq_self (μ := μ)
    (fun z : E ↦ ‖(s ^ finrank ℝ E)⁻¹ • f (s⁻¹ • z)‖) y]
  exact TauCeti.integral_norm_inv_pow_finrank_smul_comp_inv_smul f hs

end Integral

end SchwartzMap
