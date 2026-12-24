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
the nontangential smooth maximal function `M^*_{α, φ} f` is bounded by a finite multiple of the
centred Hardy–Littlewood maximal function `M f`, for every `f` with `‖f ·‖ₑ` almost everywhere
measurable (`TauCeti.exists_nontangentialSmoothMaximalFunction_le_mul_maximalFunction`). The
Schwartz decay gives `‖φ z‖ ≤ A (1 + ‖z‖) ^ (-(n + 1))`, and the nontangential bound for dilated
kernels with a radially decreasing majorant
(`TauCeti.lintegral_eNorm_dilation_mul_le_lintegral_mul_maximalFunction_of_dist_le`) turns this
into the estimate, with constant `∫⁻ z, ρ (max (‖z‖ - α) 0)`, finite by
`AntitoneOn.lintegral_comp_max_sub_zero_ne_top`.

## Main declarations

* `TauCeti.exists_nontangentialSmoothMaximalFunction_le_mul_maximalFunction`: for a Schwartz
  kernel `φ` and an aperture `α`, there is a finite `C` with
  `nontangentialSmoothMaximalFunction μ α φ f x ≤ C * maximalFunction μ f x`.

## References

* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton University Press, 1993, Chapter II, §2.1 and Chapter III, §1.1.
-/

public section

open MeasureTheory Metric Set Module Filter
open scoped Convolution
open scoped ENNReal SchwartzMap

namespace TauCeti

variable {E 𝕜 F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NontriviallyNormedField 𝕜] [NormedSpace ℝ 𝕜] [SMulCommClass ℝ 𝕜 𝕜]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F]

/-- **Nontangential Hardy–Littlewood majorization for Schwartz kernels.** For every Schwartz
function `φ` and every aperture `α` there is a finite constant `C` such that
`nontangentialSmoothMaximalFunction μ α φ f x ≤ C * maximalFunction μ f x` for every `f` with
`‖f ·‖ₑ` almost everywhere measurable and every `x`, on a finite-dimensional real normed space
with an additive Haar measure. -/
theorem exists_nontangentialSmoothMaximalFunction_le_mul_maximalFunction (α : ℝ) (φ : 𝓢(E, 𝕜)) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ {f : E → F}, AEMeasurable (fun y ↦ ‖f y‖ₑ) μ → ∀ x : E,
      nontangentialSmoothMaximalFunction μ α φ f x ≤ C * maximalFunction μ f x := by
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
  -- Pointwise majorization `‖φ z‖ₑ ≤ ρ ‖z‖` from the seminorms of order `0` and `n + 1`.
  have hρ_bound : ∀ z : E, ‖φ z‖ₑ ≤ ρ ‖z‖ := fun z ↦ by
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1pos : (0 : ℝ) < 1 + ‖z‖ := by positivity
    have hcast : (n + 1 : ℝ) = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [Real.rpow_neg h1pos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos h1pos _),
      hcast, Real.rpow_natCast]
    have h2 : (1 + ‖z‖) ^ (n + 1) ≤ 2 ^ (n + 1) * (1 + ‖z‖ ^ (n + 1)) := by
      rcases le_total ‖z‖ 1 with hle | hle
      · exact (pow_le_pow_left₀ (by positivity) (by linarith : 1 + ‖z‖ ≤ 2) _).trans (by
          nlinarith [pow_nonneg (norm_nonneg z) (n + 1), pow_pos (two_pos : (0 : ℝ) < 2) (n + 1)])
      · exact (pow_le_pow_left₀ (by positivity) (by linarith : 1 + ‖z‖ ≤ 2 * ‖z‖) _).trans (by
          rw [mul_pow]; nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) (n + 1)])
    have hs0 : ‖φ z‖ ≤ SchwartzMap.seminorm 𝕜 0 0 φ := by
      simpa only [pow_zero, one_mul] using SchwartzMap.norm_pow_mul_le_seminorm 𝕜 φ 0 z
    have hsn := SchwartzMap.norm_pow_mul_le_seminorm 𝕜 φ (n + 1) z
    calc ‖φ z‖ * (1 + ‖z‖) ^ (n + 1)
        ≤ ‖φ z‖ * (2 ^ (n + 1) * (1 + ‖z‖ ^ (n + 1))) :=
          mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ = 2 ^ (n + 1) * (‖φ z‖ + ‖z‖ ^ (n + 1) * ‖φ z‖) := by ring
      _ ≤ A := by dsimp only [A]; gcongr
  -- The profile has finite mass, hence so does its shift.
  have hmass : ∫⁻ z, ρ ‖z‖ ∂μ ≠ ∞ := by
    have hint : Integrable (fun z : E ↦ A * (1 + ‖z‖) ^ (-(n + 1 : ℝ))) μ :=
      (integrable_one_add_norm (μ := μ) (r := (n + 1 : ℝ)) (by simp [n])).const_mul A
    exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z ↦
      mul_nonneg hA0 (Real.rpow_nonneg (by positivity) _))).1 hint.hasFiniteIntegral |>.ne
  refine ⟨∫⁻ z, ρ (max (‖z‖ - α) 0) ∂μ,
    hρ_anti.lintegral_comp_max_sub_zero_ne_top ENNReal.ofReal_ne_top hmass α, fun hf x ↦ ?_⟩
  refine nontangentialSmoothMaximalFunction_le_iff.2 fun t ht y hy ↦ ?_
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  simp_rw [ContinuousLinearMap.lsmul_apply]
  refine le_of_eq_of_le (lintegral_congr fun a ↦ eNorm_smul _ _) ?_
  exact lintegral_eNorm_dilation_mul_le_lintegral_mul_maximalFunction_of_dist_le hρ_anti
    (Eventually.of_forall hρ_bound) hf ht hy.le

end TauCeti
