/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.SchwartzSpace.Dilation
import TauCeti.Analysis.Calculus.BumpFunction.Translates
import TauCeti.Analysis.Normed.Module.Ball

/-!
# `L¹`-normalized dilates of Schwartz functions

For a Schwartz function `f` on a real normed space `E` with `n = Module.finrank ℝ E`, a centre `y`
and a scale `s ≠ 0`, this file defines the Schwartz function

`x ↦ (s ^ n)⁻¹ • f (s⁻¹ • (x - y))`.

At `y = 0` this is the dilate `f_s(x) = s⁻ⁿ f(x / s)` of Littlewood–Paley theory. On a
finite-dimensional `E` the factor `(s ^ n)⁻¹` makes the `L¹` norm independent of `s`.

## Main definitions

* `SchwartzMap.normalizedDilateAt`: the `L¹`-normalized dilate of `f` at centre `y` and scale `s`.

## Main results

* `SchwartzMap.normalizedDilateAt_add`, `SchwartzMap.normalizedDilateAt_smul`: linearity in `f`.
* `SchwartzMap.tsupport_normalizedDilateAt_subset_closedBall`: if `f` is supported in the closed
  ball of radius `r` about `0`, its dilate is supported in that of radius `|s| * r` about `y`.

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
@[simp]
theorem normalizedDilateAt_add (f g : 𝓢(E, F)) (y : E) {s : ℝ} (hs : s ≠ 0) :
    (f + g).normalizedDilateAt y hs = f.normalizedDilateAt y hs + g.normalizedDilateAt y hs := by
  ext x
  simp [smul_add]

/-- The normalized dilate of `-f` is the negative of that of `f`. -/
@[simp]
theorem normalizedDilateAt_neg (f : 𝓢(E, F)) (y : E) {s : ℝ} (hs : s ≠ 0) :
    (-f).normalizedDilateAt y hs = -f.normalizedDilateAt y hs := by
  ext x
  simp

/-- The normalized dilate of a difference is the difference of the normalized dilates. -/
@[simp]
theorem normalizedDilateAt_sub (f g : 𝓢(E, F)) (y : E) {s : ℝ} (hs : s ≠ 0) :
    (f - g).normalizedDilateAt y hs = f.normalizedDilateAt y hs - g.normalizedDilateAt y hs := by
  ext x
  simp [smul_sub]

/-- Normalized dilation commutes with multiplication by scalars. -/
@[simp]
theorem normalizedDilateAt_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F]
    [SMulCommClass ℝ 𝕜 F] (c : 𝕜) (f : 𝓢(E, F)) (y : E) {s : ℝ} (hs : s ≠ 0) :
    (c • f).normalizedDilateAt y hs = c • f.normalizedDilateAt y hs := by
  ext x
  simp only [normalizedDilateAt_apply, _root_.smul_apply]
  exact smul_comm _ _ _

/-- If `f` is supported in the closed ball of radius `r` about `0`, then its normalized dilate at
centre `y` and scale `s` is supported in the closed ball of radius `|s| * r` about `y`. -/
theorem tsupport_normalizedDilateAt_subset_closedBall {f : 𝓢(E, F)} {r : ℝ}
    (hf : tsupport f ⊆ closedBall 0 r) (y : E) {s : ℝ} (hs : s ≠ 0) :
    tsupport (f.normalizedDilateAt y hs) ⊆ closedBall y (|s| * r) := by
  rw [coe_normalizedDilateAt]
  refine (tsupport_smul_subset_right (fun _ : E ↦ (s ^ finrank ℝ E)⁻¹)
    fun x ↦ f (s⁻¹ • (x - y))).trans fun x hx ↦ ?_
  have h : s⁻¹ • (x - y) ∈ closedBall (0 : E) r :=
    hf (tsupport_comp_subset_preimage (f : E → F) (f := fun x : E ↦ s⁻¹ • (x - y))
      (by fun_prop) hx)
  rwa [← TauCeti.preimage_add_smul_closedBall y hs r, Set.mem_preimage, smul_inv_smul₀ hs,
    add_sub_cancel] at h

/-- The normalized dilates of a compactly supported Schwartz function are compactly supported. -/
theorem hasCompactSupport_normalizedDilateAt {f : 𝓢(E, F)} (hf : HasCompactSupport f) (y : E)
    {s : ℝ} (hs : s ≠ 0) : HasCompactSupport (f.normalizedDilateAt y hs) := by
  rw [coe_normalizedDilateAt]
  exact (hf.comp_inv_smul_sub hs y).smul_left (f := fun _ : E ↦ (s ^ finrank ℝ E)⁻¹)

end SchwartzMap
