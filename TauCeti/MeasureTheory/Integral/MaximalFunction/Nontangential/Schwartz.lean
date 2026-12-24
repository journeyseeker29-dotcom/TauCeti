/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.MaximalFunction.Nontangential
public import TauCeti.MeasureTheory.Integral.MaximalFunction.Smooth
import TauCeti.MeasureTheory.Integral.Radial.Shift
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-!
# Nontangential smooth maximal functions of Schwartz kernels are bounded by the maximal function

For a Schwartz function `φ` on a finite-dimensional real normed space `E` and any aperture `α`,
the nontangential smooth maximal function `M^*_{α, φ} f` is at most
`K * ENNReal.ofReal (2 ^ (n + 1) * (‖φ‖_{0,0} + ‖φ‖_{n+1,0})) * M f`, where `M f` is the centred
Hardy–Littlewood maximal function, `n = finrank ℝ E`, `‖φ‖_{k,0}` is the Schwartz seminorm
`SchwartzMap.seminorm 𝕜 k 0 φ`, and `K = ∫⁻ z, ENNReal.ofReal ((1 + max (‖z‖ - α) 0) ^ (-(n + 1)))`
is finite and does not depend on `φ`. So one constant works for all `φ` with bounded seminorms,
as needed for the grand maximal function.

## References

* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton University Press, 1993, Chapter II, §2.1 and Chapter III, §1.1.
-/

public section

open MeasureTheory Metric Set Module Filter
open scoped Convolution
open scoped ENNReal SchwartzMap

namespace TauCeti

section Majorant

variable {E 𝕜 F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NontriviallyNormedField 𝕜] [NormedSpace ℝ 𝕜]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F]

/-- **Nontangential majorization for kernels with a radially decreasing majorant.** If `ρ` is
antitone on `[0, ∞)` and `‖φ z‖ₑ ≤ ρ ‖z‖` almost everywhere, then
`nontangentialSmoothMaximalFunction μ α φ f x ≤ (∫⁻ z, ρ (max (‖z‖ - α) 0) ∂μ) *
maximalFunction μ f x` for every `f` with `‖f ·‖ₑ` almost everywhere measurable. -/
theorem nontangentialSmoothMaximalFunction_le_lintegral_mul_maximalFunction {α : ℝ} {φ : E → 𝕜}
    {ρ : ℝ → ℝ≥0∞} (hρ : AntitoneOn ρ (Ici 0)) (hφ : ∀ᵐ z ∂μ, ‖φ z‖ₑ ≤ ρ ‖z‖) {f : E → F}
    (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) μ) (x : E) :
    nontangentialSmoothMaximalFunction μ α φ f x ≤
      (∫⁻ z, ρ (max (‖z‖ - α) 0) ∂μ) * maximalFunction μ f x := by
  refine nontangentialSmoothMaximalFunction_le_iff.2 fun t ht y hy ↦ ?_
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  simp_rw [ContinuousLinearMap.lsmul_apply]
  refine le_of_eq_of_le (lintegral_congr fun a ↦ eNorm_smul _ _) ?_
  exact lintegral_eNorm_dilation_mul_le_lintegral_mul_maximalFunction_of_dist_le hρ hφ hf ht hy.le

end Majorant

end TauCeti

/-- **Pointwise Schwartz decay.** `‖φ x‖ ≤ 2 ^ k * (SchwartzMap.seminorm 𝕜 0 0 φ +
SchwartzMap.seminorm 𝕜 k 0 φ) * (1 + ‖x‖) ^ (-k)`. -/
theorem SchwartzMap.norm_le_mul_one_add_norm_rpow_neg {𝕜 E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NontriviallyNormedField 𝕜] [NormedSpace ℝ 𝕜] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] (φ : 𝓢(E, F)) (k : ℕ) (x : E) :
    ‖φ x‖ ≤ 2 ^ k * (SchwartzMap.seminorm 𝕜 0 0 φ + SchwartzMap.seminorm 𝕜 k 0 φ) *
      (1 + ‖x‖) ^ (-(k : ℝ)) := by
  simpa using pow_mul_le_of_le_of_pow_mul_le (k := 0) (l := k) (norm_nonneg x) (norm_nonneg _)
    (φ.norm_le_seminorm 𝕜 x) (by simpa using φ.norm_pow_mul_le_seminorm 𝕜 k x)

namespace TauCeti

variable {E 𝕜 F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NontriviallyNormedField 𝕜] [NormedSpace ℝ 𝕜] [SMulCommClass ℝ 𝕜 𝕜]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F]

/-- The shifted profile mass `∫⁻ z, ENNReal.ofReal ((1 + max (‖z‖ - α) 0) ^ (-(n + 1))) ∂μ`, with
`n = finrank ℝ E`, is finite. It is the kernel-independent factor of the constant in
`TauCeti.nontangentialSmoothMaximalFunction_le_mul_maximalFunction`. -/
theorem lintegral_ofReal_one_add_max_sub_zero_rpow_ne_top (α : ℝ) :
    ∫⁻ z, ENNReal.ofReal ((1 + max (‖z‖ - α) 0) ^ (-(finrank ℝ E + 1 : ℝ))) ∂μ ≠ ∞ := by
  have hanti : AntitoneOn (fun r : ℝ ↦ ENNReal.ofReal ((1 + r) ^ (-(finrank ℝ E + 1 : ℝ))))
      (Ici 0) := fun a ha b _ hab ↦ ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos
        (by linarith [Set.mem_Ici.1 ha]) (by linarith)
        (by linarith [Nat.cast_nonneg (α := ℝ) (finrank ℝ E)]))
  have hmass : ∫⁻ z, ENNReal.ofReal ((1 + ‖z‖) ^ (-(finrank ℝ E + 1 : ℝ))) ∂μ ≠ ∞ :=
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z ↦
      Real.rpow_nonneg (by positivity) _)).1
      (integrable_one_add_norm (μ := μ) (r := (finrank ℝ E + 1 : ℝ)) (by simp)).hasFiniteIntegral
      |>.ne
  exact hanti.lintegral_comp_max_sub_zero_ne_top ENNReal.ofReal_ne_top hmass α

/-- **Nontangential Hardy–Littlewood majorization for Schwartz kernels, explicit constant.** For
every Schwartz function `φ`, aperture `α`, and `f` with `‖f ·‖ₑ` almost everywhere measurable,
`nontangentialSmoothMaximalFunction μ α φ f x ≤ K * ENNReal.ofReal (2 ^ (n + 1) *
(SchwartzMap.seminorm 𝕜 0 0 φ + SchwartzMap.seminorm 𝕜 (n + 1) 0 φ)) * maximalFunction μ f x`,
where `n = finrank ℝ E` and `K = ∫⁻ z, ENNReal.ofReal ((1 + max (‖z‖ - α) 0) ^ (-(n + 1))) ∂μ`
does not depend on `φ`. -/
theorem nontangentialSmoothMaximalFunction_le_mul_maximalFunction (α : ℝ) (φ : 𝓢(E, 𝕜))
    {f : E → F} (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) μ) (x : E) :
    nontangentialSmoothMaximalFunction μ α φ f x ≤
      (∫⁻ z, ENNReal.ofReal ((1 + max (‖z‖ - α) 0) ^ (-(finrank ℝ E + 1 : ℝ))) ∂μ) *
        ENNReal.ofReal (2 ^ (finrank ℝ E + 1) * (SchwartzMap.seminorm 𝕜 0 0 φ +
          SchwartzMap.seminorm 𝕜 (finrank ℝ E + 1) 0 φ)) * maximalFunction μ f x := by
  set n : ℕ := finrank ℝ E
  set A : ℝ := 2 ^ (n + 1) * (SchwartzMap.seminorm 𝕜 0 0 φ + SchwartzMap.seminorm 𝕜 (n + 1) 0 φ)
  have hA0 : 0 ≤ A := by
    have := apply_nonneg (SchwartzMap.seminorm 𝕜 0 0) φ
    have := apply_nonneg (SchwartzMap.seminorm 𝕜 (n + 1) 0) φ
    positivity
  set ρ : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (A * (1 + r) ^ (-(n + 1 : ℝ)))
  have hρ_anti : AntitoneOn ρ (Ici 0) := by
    intro a ha b _ hab
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hA0)
    exact Real.rpow_le_rpow_of_nonpos (by linarith [Set.mem_Ici.1 ha]) (by linarith)
      (by linarith [Nat.cast_nonneg (α := ℝ) n])
  -- Pointwise majorization `‖φ z‖ₑ ≤ ρ ‖z‖` from the Schwartz decay.
  have hρ_bound : ∀ z : E, ‖φ z‖ₑ ≤ ρ ‖z‖ := fun z ↦ by
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    have h := φ.norm_le_mul_one_add_norm_rpow_neg 𝕜 (n + 1) z
    push_cast at h
    simpa only [ρ, A, mul_assoc] using h
  have hρ_eq : ∫⁻ z, ρ (max (‖z‖ - α) 0) ∂μ =
      ENNReal.ofReal A * ∫⁻ z, ENNReal.ofReal ((1 + max (‖z‖ - α) 0) ^ (-(n + 1 : ℝ))) ∂μ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_congr fun z ↦ ENNReal.ofReal_mul hA0
  refine (nontangentialSmoothMaximalFunction_le_lintegral_mul_maximalFunction hρ_anti
    (Eventually.of_forall hρ_bound) hf x).trans_eq ?_
  rw [hρ_eq, mul_comm]

/-- **Nontangential Hardy–Littlewood majorization for Schwartz kernels.** For every Schwartz
function `φ` and every aperture `α` there is a finite constant `C` such that
`nontangentialSmoothMaximalFunction μ α φ f x ≤ C * maximalFunction μ f x` for every `f` with
`‖f ·‖ₑ` almost everywhere measurable and every `x`. -/
theorem exists_nontangentialSmoothMaximalFunction_le_mul_maximalFunction (α : ℝ) (φ : 𝓢(E, 𝕜)) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ {f : E → F}, AEMeasurable (fun y ↦ ‖f y‖ₑ) μ → ∀ x : E,
      nontangentialSmoothMaximalFunction μ α φ f x ≤ C * maximalFunction μ f x :=
  ⟨_, ENNReal.mul_ne_top (lintegral_ofReal_one_add_max_sub_zero_rpow_ne_top α)
    ENNReal.ofReal_ne_top, fun hf x ↦
      nontangentialSmoothMaximalFunction_le_mul_maximalFunction α φ hf x⟩

end TauCeti
