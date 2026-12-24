/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.PoissonIntegral.Euclidean
public import TauCeti.MeasureTheory.Integral.MaximalFunction
public import TauCeti.MeasureTheory.Measure.Carleson.Cone
-- Proof-only: `TauCeti.lintegral_eNorm_dilation_mul_le_lintegral_mul_maximalFunction_of_dist_le`.
import TauCeti.MeasureTheory.Integral.MaximalFunction.Nontangential

/-!
# The Poisson integral is bounded by the maximal function on nontangential cones

Let `P_t` be the Euclidean Poisson kernel on `ℝⁿ` (`TauCeti.euclideanPoissonKernel`), let `f` be any
function on `ℝⁿ` with values in a real normed space, and let `M f` be its centred maximal function
for Lebesgue measure (`TauCeti.maximalFunction`). Then `‖(P_t * f)(y)‖ ≤ (1 + α)ⁿ⁺¹ M f(x)` whenever
`t ≥ 0` and `|y - x| ≤ α t`.

## Main results

* `TauCeti.eNorm_integral_euclideanPoissonKernel_smul_le`: the bound at one point `(y, t)` with
  `t ≥ 0` and `|y - x| ≤ α t`.
* `TauCeti.iSup_coneAt_eNorm_integral_euclideanPoissonKernel_smul_le`: for `α ≥ 0`, the supremum of
  `‖(P_t * f)(y)‖` over the cone of aperture `α` with vertex `x` is at most `(1 + α)ⁿ⁺¹ M f(x)`.

## References

* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton University Press, 1993, Chapter II, §2.1 and Chapter III, §1.1.
-/

public section

open MeasureTheory Metric Set Module TauCeti.Carleson
open scoped ENNReal

namespace TauCeti

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- For real `α, s ≥ 0` and `m` with `s ≤ m + α`, the value of `(1 + r²)^{-(n + 1) / 2}` at `r = m`
is at most `(1 + α)ⁿ⁺¹` times its value at `r = s`. -/
private theorem inv_one_add_sq_rpow_le {α m s : ℝ} (hα : 0 ≤ α) (hs : 0 ≤ s) (h : s ≤ m + α) :
    ((1 ^ 2 + m ^ 2) ^ (((n : ℝ) + 1) / 2))⁻¹ ≤
      (1 + α) ^ (n + 1) * ((1 ^ 2 + s ^ 2) ^ (((n : ℝ) + 1) / 2))⁻¹ := by
  have hsq : 1 ^ 2 + s ^ 2 ≤ (1 + α) ^ 2 * (1 ^ 2 + m ^ 2) := by
    have h1 : s ^ 2 ≤ (m + α) ^ 2 := by gcongr
    nlinarith [mul_nonneg hα (sq_nonneg (m - 1)), mul_nonneg hα (sq_nonneg m), sq_nonneg (α * m)]
  have hpow : ((1 + α) ^ 2) ^ (((n : ℝ) + 1) / 2) = (1 + α) ^ (n + 1) := by
    rw [← Real.rpow_natCast_mul (by positivity), ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  have hle : (1 ^ 2 + s ^ 2) ^ (((n : ℝ) + 1) / 2) ≤
      (1 + α) ^ (n + 1) * (1 ^ 2 + m ^ 2) ^ (((n : ℝ) + 1) / 2) := by
    rw [← hpow, ← Real.mul_rpow (by positivity) (by positivity)]
    gcongr
  rwa [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀' (by positivity)]

/-- The centred maximal function `M f` for Lebesgue measure controls the Poisson integral of any
function `f` on `ℝⁿ` with values in a real normed space: if `t ≥ 0` and `|y - x| ≤ α t`, then
`‖∫ P_t(y - z) f(z) dz‖ ≤ (1 + α)ⁿ⁺¹ M f(x)`. -/
theorem eNorm_integral_euclideanPoissonKernel_smul_le (f : EuclideanSpace ℝ (Fin n) → F)
    {x y : EuclideanSpace ℝ (Fin n)} {α t : ℝ} (ht : 0 ≤ t) (h : dist y x ≤ α * t) :
    ‖∫ z, euclideanPoissonKernel t (y - z) • f z‖ₑ ≤
      ENNReal.ofReal (1 + α) ^ (n + 1) * maximalFunction volume f x := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  have hα : 0 ≤ α := (mul_nonneg_iff_of_pos_right ht).1 (dist_nonneg.trans h)
  by_cases hf : AEStronglyMeasurable f volume
  swap
  · -- The kernel is continuous and positive, so the integrand is not measurable either.
    have hpos (z : EuclideanSpace ℝ (Fin n)) := (euclideanPoissonKernel_pos ht (y - z)).ne'
    have hcont : Continuous fun z => euclideanPoissonKernel t (y - z) :=
      (continuous_euclideanPoissonKernel t).comp (continuous_const.sub continuous_id)
    rw [integral_undef fun hi => hf <| ((hcont.inv₀ hpos).aestronglyMeasurable.smul
      hi.aestronglyMeasurable).congr (ae_of_all _ fun z => inv_smul_smul₀ (hpos z) (f z))]
    simp
  set c := Real.Gamma (((n : ℝ) + 1) / 2) / Real.pi ^ (((n : ℝ) + 1) / 2)
  have hc : 0 ≤ c := div_nonneg (Real.Gamma_nonneg_of_nonneg (by positivity)) (by positivity)
  set ρ : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (c * ((1 ^ 2 + s ^ 2) ^ (((n : ℝ) + 1) / 2))⁻¹)
  have hker (z : EuclideanSpace ℝ (Fin n)) : ‖euclideanPoissonKernel 1 z‖ₑ = ρ ‖z‖ := by
    rw [Real.eNorm_of_nonneg (euclideanPoissonKernel_nonneg zero_le_one z),
      euclideanPoissonKernel_def, mul_one, div_eq_mul_inv]
  have hρ : AntitoneOn ρ (Ici 0) := fun a ha b _ hab => by
    have ha' := mem_Ici.1 ha
    exact ENNReal.ofReal_le_ofReal (by gcongr)
  have hmass : ∫⁻ z : EuclideanSpace ℝ (Fin n), ρ (max (‖z‖ - α) 0) ≤
      ENNReal.ofReal (1 + α) ^ (n + 1) := by
    have hone : ∫⁻ z : EuclideanSpace ℝ (Fin n), ρ ‖z‖ = 1 := by
      simp_rw [← hker]
      rw [← ofReal_integral_norm_eq_lintegral_eNorm (integrable_euclideanPoissonKernel 1)]
      simp_rw [Real.norm_of_nonneg (euclideanPoissonKernel_nonneg zero_le_one _)]
      rw [integral_euclideanPoissonKernel one_pos, ENNReal.ofReal_one]
    rw [← mul_one (ENNReal.ofReal (1 + α) ^ (n + 1)), ← hone,
      ← lintegral_const_mul' _ _ (by finiteness)]
    refine lintegral_mono fun z => ?_
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity), mul_left_comm]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hc)
    exact inv_one_add_sq_rpow_le hα (norm_nonneg z) (sub_le_iff_le_add.1 (le_max_left _ _))
  calc ‖∫ z, euclideanPoissonKernel t (y - z) • f z‖ₑ
      = ‖∫ z, euclideanPoissonKernel t z • f (y - z)‖ₑ := by
        simpa only [sub_sub_cancel] using congrArg (‖·‖ₑ)
          (integral_sub_left_eq_self (fun z => euclideanPoissonKernel t z • f (y - z)) volume y)
    _ ≤ ∫⁻ z, ‖euclideanPoissonKernel t z‖ₑ * ‖f (y - z)‖ₑ := by
        simpa only [eNorm_smul] using
          eNorm_integral_le_lintegral_eNorm (μ := volume)
            fun z => euclideanPoissonKernel t z • f (y - z)
    _ ≤ (∫⁻ z : EuclideanSpace ℝ (Fin n), ρ (max (‖z‖ - α) 0)) * maximalFunction volume f x := by
        simpa only [finrank_euclideanSpace_fin, smul_eq_mul,
          ← euclideanPoissonKernel_eq_inv_pow_mul_inv_smul ht] using
          lintegral_eNorm_dilation_mul_le_lintegral_mul_maximalFunction_of_dist_le hρ
            (ae_of_all _ fun z => (hker z).le) hf.eNorm ht h
    _ ≤ _ := by gcongr

/-- For any function `f` on `ℝⁿ` with values in a real normed space and any aperture `α ≥ 0`, the
supremum of the norm of the Poisson integral of `f` over the cone `{(y, t) | |y - x| < α t}` is at
most `(1 + α)ⁿ⁺¹ M f(x)`, for the centred maximal function `M f` for Lebesgue measure. -/
theorem iSup_coneAt_eNorm_integral_euclideanPoissonKernel_smul_le
    (f : EuclideanSpace ℝ (Fin n) → F) {α : ℝ} (hα : 0 ≤ α) (x : EuclideanSpace ℝ (Fin n)) :
    ⨆ p ∈ coneAt α x, ‖∫ z, euclideanPoissonKernel p.2 (p.1 - z) • f z‖ₑ ≤
      ENNReal.ofReal (1 + α) ^ (n + 1) * maximalFunction volume f x :=
  iSup₂_le fun _ hp => eNorm_integral_euclideanPoissonKernel_smul_le f
    (snd_pos_of_mem_coneAt hα hp).le (mem_coneAt.1 hp).le

end TauCeti
