/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convolution
public import TauCeti.Analysis.Distribution.SchwartzSpace.Dilation
public import TauCeti.MeasureTheory.Integral.MaximalFunction
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Distribution.SchwartzSpace.ApproximateIdentity
import TauCeti.MeasureTheory.Integral.MaximalFunction.Nontangential
import TauCeti.MeasureTheory.Integral.Radial.Shift
import TauCeti.MeasureTheory.Measure.Carleson.Embedding
import TauCeti.MeasureTheory.Measure.Doubling.Haar

/-!
# Maximal bounds for convolution with dilated Schwartz functions

Let `Φ` be a Schwartz function on a real normed space `E` of finite dimension `n`, and for `c ≠ 0`
write `Φ_c z = |cⁿ| Φ(c z)`. For an additive Haar measure `μ` on `E`, the convolutions `Φ_c ⋆ f`
are at most a constant times the centred maximal function `M f x` at all points `y` with
`|c| d(y, x) ≤ α`. With Carleson's embedding this bounds, for `1 < p < ∞`, the sum over the
dyadic scales `c = 2 ^ j` of the integrals of `a j * ‖Φ_c ⋆ f‖ᵖ` by the integral of `‖f‖ᵖ`, if the
weights `a j` satisfy the Carleson condition on all balls.

## Main results

* `SchwartzMap.exists_eNorm_convolution_dilate_le_mul_maximalFunction`: the pointwise bound.
* `SchwartzMap.exists_tsum_lintegral_mul_eNorm_convolution_dilate_rpow_le`: the bound for the
  weighted sum over dyadic scales.

## References

* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton University Press, 1993, Chapter II, §2 and Chapter IV, §4.3.
-/

public section

open MeasureTheory Metric Module Set TauCeti
open ContinuousLinearMap (lsmul)
open scoped Convolution ENNReal NNReal SchwartzMap

namespace SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **Nontangential maximal bound for Schwartz kernels.** For a Schwartz function `Φ` on a real
normed space `E` of finite dimension `n`, an additive Haar measure `μ` and a real `α` there is a
constant `C` such that, for every `c ≠ 0` and every `f : E → F` with a.e. measurable norm,
`‖(Φ_c ⋆ f) y‖ ≤ C * M f x` whenever `|c| * d(y, x) ≤ α`. Here `Φ_c z = |cⁿ| Φ(c z)` and `M f` is
the centred maximal function. -/
theorem exists_eNorm_convolution_dilate_le_mul_maximalFunction (μ : Measure E)
    [μ.IsAddHaarMeasure] (Φ : 𝓢(E, ℂ)) (α : ℝ) :
    ∃ C : ℝ≥0, ∀ {c : ℝ} (hc : c ≠ 0) {f : E → F}, AEMeasurable (fun z ↦ ‖f z‖ₑ) μ →
      ∀ {x y : E}, |c| * dist y x ≤ α →
        ‖((|c ^ finrank ℝ E| • Φ.dilate hc : 𝓢(E, ℂ)) ⋆[lsmul ℂ ℂ, μ] f) y‖ₑ ≤
          C * maximalFunction μ f x := by
  obtain ⟨ρ₀, hρ₀, hmass, hΦ⟩ := Φ.exists_antitoneOn_lintegral_ne_top_eNorm_le μ
  -- Truncate the radial majorant at the supremum of `Φ`, to make it finite at `0`.
  set ρ : ℝ → ℝ≥0∞ := fun r ↦ min (ρ₀ r) (ENNReal.ofReal (SchwartzMap.seminorm ℝ 0 0 Φ))
  have hρ : AntitoneOn ρ (Ici 0) := fun a ha b hb hab ↦ min_le_min_right _ (hρ₀ ha hb hab)
  have hle (z : E) : ‖Φ z‖ₑ ≤ ρ ‖z‖ := le_min (hΦ z) <| by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (norm_le_seminorm ℝ Φ z)
  have hfin : ∫⁻ z, ρ (max (‖z‖ - α) 0) ∂μ ≠ ∞ := hρ.lintegral_comp_max_sub_zero_ne_top
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _))
    (ne_top_of_le_ne_top hmass (lintegral_mono fun _ ↦ min_le_left _ _)) α
  refine ⟨(∫⁻ z, ρ (max (‖z‖ - α) 0) ∂μ).toNNReal, fun {c} hc {f} hf {x y} hxy ↦ ?_⟩
  have hc' : 0 < |c| := abs_pos.2 hc
  rw [ENNReal.coe_toNNReal hfin]
  -- The kernel `Φ_c` is the dilate by `|c|` of `z ↦ Φ (± z)`, with the sign of `c`.
  have key := lintegral_eNorm_dilation_mul_le_lintegral_mul_maximalFunction_of_dist_le
    (k := fun z ↦ Φ (c • |c|⁻¹ • z)) hρ (ae_of_all μ fun z ↦ (hle _).trans_eq (by
      rw [norm_smul, norm_smul, norm_inv, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs,
        mul_inv_cancel_left₀ hc'.ne'])) hf (inv_pos.2 hc')
    (show dist y x ≤ α * |c|⁻¹ by rwa [← div_eq_mul_inv, le_div_iff₀' hc'])
  refine (enorm_convolution_le_lintegral (lsmul ℂ ℂ) μ y).trans <|
    (mul_le_of_le_one_left' ContinuousLinearMap.opENorm_lsmul_le).trans <|
      (lintegral_congr fun z ↦ ?_).trans_le key
  simp only [smul_apply, dilate_apply, abs_pow, inv_pow, inv_inv, inv_smul_smul₀ hc'.ne']

/-- **Carleson's embedding for dyadic convolutions.** For a Schwartz function `Φ` on a real normed
space `E` of finite dimension `n`, an additive Haar measure `μ` and `1 < p < ∞` there is a constant
`C` with the following property. Let `a j : E → [0, ∞]`, `j ∈ ℤ`, be a.e. measurable with
`∑ j ∈ s, ∫_{B(x, r)} a j dμ ≤ A * μ (B(x, r))` for all `x`, `r` and all finite `s ⊆ ℤ` with
`2 ^ (-j) < r` for `j ∈ s`. Then, for every `f : E → F` with a.e. measurable norm,
`∑ j, ∫ a j * ‖Φ_j ⋆ f‖ᵖ dμ ≤ C * A * ∫ ‖f‖ᵖ dμ`, where `Φ_j z = 2 ^ (j n) Φ(2 ^ j z)`. -/
theorem exists_tsum_lintegral_mul_eNorm_convolution_dilate_rpow_le (μ : Measure E)
    [μ.IsAddHaarMeasure] (Φ : 𝓢(E, ℂ)) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0, ∀ {a : ℤ → E → ℝ≥0∞} {A : ℝ≥0∞}, (∀ j, AEMeasurable (a j) μ) →
      (∀ (x : E) (r : ℝ) (s : Finset ℤ), (∀ j ∈ s, (2 : ℝ) ^ (-j) < r) →
        ∑ j ∈ s, ∫⁻ y in ball x r, a j y ∂μ ≤ A * μ (ball x r)) →
      ∀ {f : E → F}, AEMeasurable (fun z ↦ ‖f z‖ₑ) μ →
        ∑' j, ∫⁻ y, a j y * ‖((|((2 : ℝ) ^ j) ^ finrank ℝ E| •
          Φ.dilate (zpow_ne_zero j two_ne_zero) : 𝓢(E, ℂ)) ⋆[lsmul ℂ ℂ, μ] f) y‖ₑ ^ p ∂μ ≤
            C * A * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  obtain ⟨C, hC⟩ := Φ.exists_eNorm_convolution_dilate_le_mul_maximalFunction (F := F) μ 1
  have hp0 : 0 ≤ p := zero_le_one.trans hp.le
  refine ⟨(2 ^ finrank ℝ E) ^ 2 * (C ^ p * (maximalFunctionConst (finrank ℝ E) p).toNNReal),
    fun {a A} ha hA {f} hf ↦ ?_⟩
  refine ((isDoubling_two_pow_finrank μ).tsum_lintegral_mul_le_of_forall_sum_setLIntegral_ball_le
    (t := fun j : ℤ ↦ (2 : ℝ) ^ (-j)) (H := fun x ↦ (C * maximalFunction μ f x) ^ p)
    (fun j ↦ by positivity) ha hA fun j x y hxy ↦ ENNReal.rpow_le_rpow
      (hC (zpow_ne_zero j two_ne_zero) hf ?_) hp0).trans ?_
  · have h2 : (0 : ℝ) < 2 ^ j := by positivity
    rw [zpow_neg, ← one_div, lt_div_iff₀' h2] at hxy
    rw [abs_of_pos h2]
    exact hxy.le
  calc ((2 ^ finrank ℝ E : ℝ≥0) : ℝ≥0∞) ^ 2 * A * ∫⁻ x, (C * maximalFunction μ f x) ^ p ∂μ
      = ((2 ^ finrank ℝ E : ℝ≥0) : ℝ≥0∞) ^ 2 * A *
          (C ^ p * ∫⁻ x, maximalFunction μ f x ^ p ∂μ) := by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp0]
        rw [lintegral_const_mul _ ((measurable_maximalFunction μ f).pow_const p)]
    _ ≤ ((2 ^ finrank ℝ E : ℝ≥0) : ℝ≥0∞) ^ 2 * A *
          (C ^ p * (maximalFunctionConst (finrank ℝ E) p * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ)) := by
        gcongr
        exact lintegral_rpow_maximalFunction_le μ hf hp
    _ = _ := by
        rw [ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ hp0,
          ENNReal.coe_toNNReal (maximalFunctionConst_ne_top _ _), ENNReal.coe_pow]
        ring

end SchwartzMap
