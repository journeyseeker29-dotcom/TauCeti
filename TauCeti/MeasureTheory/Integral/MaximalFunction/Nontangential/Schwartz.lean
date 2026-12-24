/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.MaximalFunction.Smooth
import TauCeti.MeasureTheory.Integral.Radial.Shift
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-!
# Nontangential smooth maximal functions of Schwartz kernels are bounded by the maximal function

For a Schwartz function `φ` on a finite-dimensional real normed space `E`, any aperture `α` and
any order `k : ℕ`, the nontangential smooth maximal function `M^*_{α, φ} f` is at most
`K * ENNReal.ofReal (2 ^ k * (‖φ‖_{0,0} + ‖φ‖_{k,0})) * M f`, where `M f` is the centred
Hardy–Littlewood maximal function, `‖φ‖_{j,0}` is the Schwartz seminorm
`SchwartzMap.seminorm ℝ j 0 φ`, and `K = ∫⁻ z, ENNReal.ofReal ((1 + max (‖z‖ - α) 0) ^ (-k))`
does not depend on `φ`. For `k > finrank ℝ E` the constant is finite, so one finite constant works
for all `φ` with bounded seminorms, as needed for the grand maximal function. The proof combines
the Schwartz decay given by Mathlib's `pow_mul_le_of_le_of_pow_mul_le` with the nontangential bound
`TauCeti.nontangentialSmoothMaximalFunction_le_lintegral_mul_maximalFunction` for kernels with a
radially decreasing majorant.

## References

* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton University Press, 1993, Chapter II, §2.1 and Chapter III, §1.1.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal SchwartzMap

namespace TauCeti

variable {E 𝕜 F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NontriviallyNormedField 𝕜] [NormedSpace ℝ 𝕜]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F]

/-- **Nontangential Hardy–Littlewood majorization for Schwartz kernels, explicit constant.** For
every Schwartz function `φ`, aperture `α`, order `k : ℕ`, and `f` with `‖f ·‖ₑ` almost everywhere
measurable,
`nontangentialSmoothMaximalFunction μ α φ f x ≤ K * ENNReal.ofReal (2 ^ k *
(SchwartzMap.seminorm ℝ 0 0 φ + SchwartzMap.seminorm ℝ k 0 φ)) * maximalFunction μ f x`,
where `K = ∫⁻ z, ENNReal.ofReal ((1 + max (‖z‖ - α) 0) ^ (-k)) ∂μ` does not depend on `φ`. -/
theorem nontangentialSmoothMaximalFunction_le_mul_maximalFunction (α : ℝ) (φ : 𝓢(E, 𝕜)) (k : ℕ)
    {f : E → F} (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) μ) (x : E) :
    nontangentialSmoothMaximalFunction μ α φ f x ≤
      (∫⁻ z, ENNReal.ofReal ((1 + max (‖z‖ - α) 0) ^ (-(k : ℝ))) ∂μ) *
        ENNReal.ofReal (2 ^ k * (SchwartzMap.seminorm ℝ 0 0 φ + SchwartzMap.seminorm ℝ k 0 φ)) *
          maximalFunction μ f x := by
  set A : ℝ := 2 ^ k * (SchwartzMap.seminorm ℝ 0 0 φ + SchwartzMap.seminorm ℝ k 0 φ)
  have hA0 : 0 ≤ A := by
    have := apply_nonneg (SchwartzMap.seminorm ℝ 0 0) φ
    have := apply_nonneg (SchwartzMap.seminorm ℝ k 0) φ
    positivity
  set σ : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal ((1 + s) ^ (-(k : ℝ)))
  have hρ_anti : AntitoneOn (fun s ↦ ENNReal.ofReal A * σ s) (Ici 0) :=
    fun a ha b hb hab ↦
      mul_le_mul_right (antitoneOn_ofReal_one_add_rpow_neg (Nat.cast_nonneg k) ha hb hab) _
  -- Pointwise majorization `‖φ z‖ₑ ≤ A * σ ‖z‖` from the Schwartz decay.
  have hρ_bound : ∀ z : E, ‖φ z‖ₑ ≤ ENNReal.ofReal A * σ ‖z‖ := fun z ↦ by
    simp only [σ]
    rw [← ENNReal.ofReal_mul hA0, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    simpa using pow_mul_le_of_le_of_pow_mul_le (k := 0) (l := k) (norm_nonneg z)
      (norm_nonneg _) (φ.norm_le_seminorm ℝ z) (by simpa using φ.norm_pow_mul_le_seminorm ℝ k z)
  have hρ_eq : ∫⁻ z, ENNReal.ofReal A * σ (max (‖z‖ - α) 0) ∂μ =
      ENNReal.ofReal A * ∫⁻ z, ENNReal.ofReal ((1 + max (‖z‖ - α) 0) ^ (-(k : ℝ))) ∂μ :=
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  refine (nontangentialSmoothMaximalFunction_le_lintegral_mul_maximalFunction hρ_anti
    (Filter.Eventually.of_forall hρ_bound) hf x).trans_eq ?_
  rw [hρ_eq]
  ac_rfl

/-- **Nontangential Hardy–Littlewood majorization for Schwartz kernels.** For every Schwartz
function `φ` and every aperture `α` there is a finite constant `C` such that
`nontangentialSmoothMaximalFunction μ α φ f x ≤ C * maximalFunction μ f x` for every `f` with
`‖f ·‖ₑ` almost everywhere measurable and every `x`. -/
theorem exists_nontangentialSmoothMaximalFunction_le_mul_maximalFunction (α : ℝ) (φ : 𝓢(E, 𝕜)) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ {f : E → F}, AEMeasurable (fun y ↦ ‖f y‖ₑ) μ → ∀ x : E,
      nontangentialSmoothMaximalFunction μ α φ f x ≤ C * maximalFunction μ f x :=
  ⟨_, ENNReal.mul_ne_top
    (lintegral_ofReal_one_add_max_sub_zero_rpow_ne_top
      (r := ((Module.finrank ℝ E + 1 : ℕ) : ℝ)) (by push_cast; linarith) α)
    ENNReal.ofReal_ne_top, fun hf x ↦
      nontangentialSmoothMaximalFunction_le_mul_maximalFunction α φ (Module.finrank ℝ E + 1) hf x⟩

end TauCeti
