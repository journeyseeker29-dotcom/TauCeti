/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.PoissonIntegral.Euclidean
public import TauCeti.MeasureTheory.Integral.MaximalFunction
public import TauCeti.MeasureTheory.Measure.Carleson.Cone
-- Proof-only: `TauCeti.one_add_norm_sq_rpow_le_of_le_sq_mul`.
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre
-- Proof-only: `TauCeti.lintegral_eNorm_dilation_mul_le_lintegral_mul_maximalFunction_of_dist_le`.
import TauCeti.MeasureTheory.Integral.MaximalFunction.Nontangential

/-!
# The Poisson integral is bounded by the maximal function on nontangential cones

Let `P_t` be the Euclidean Poisson kernel on `ℝⁿ` (`TauCeti.euclideanPoissonKernel`), let `f` be any
function on `ℝⁿ` with values in a real normed space, and let `M f` be its centred maximal function
for Lebesgue measure (`TauCeti.maximalFunction`). Then `‖(P_t * f)(y)‖ ≤ (1 + α)ⁿ⁺¹ M f(x)` whenever
`t ≥ 0` and `|y - x| ≤ α t`.

For the Poisson integral in the complex upper half-plane see
`TauCeti.nontangentialMaximalFunction_upperHalfPlanePoissonIntegral_le`.

## Main results

* `TauCeti.eNorm_integral_euclideanPoissonKernel_smul_le_mul_maximalFunction`: the bound at one
  point `(y, t)` with `t ≥ 0` and `|y - x| ≤ α t`.
* `TauCeti.iSup_coneAt_eNorm_integral_euclideanPoissonKernel_smul_le_mul_maximalFunction`: for
  `α ≥ 0`, the supremum of `‖(P_t * f)(y)‖` over the cone of aperture `α` with vertex `x` is at
  most `(1 + α)ⁿ⁺¹ M f(x)`.

## References

* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton University Press, 1993, Chapter II, §2.1 and Chapter III, §1.1.
-/

public section

open MeasureTheory Metric Set Module TauCeti.Carleson
open scoped ENNReal

namespace TauCeti

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The Poisson kernel `P_1` on `ℝⁿ` is `ρ(|z|)` for a profile `ρ` that is nonincreasing on
`[0, ∞)`, and for `α ≥ 0` the integral of `ρ(max(|z| - α, 0))` is at most `(1 + α)ⁿ⁺¹`. -/
private theorem exists_antitoneOn_eNorm_euclideanPoissonKernel_one_eq {α : ℝ} (hα : 0 ≤ α) :
    ∃ ρ : ℝ → ℝ≥0∞, AntitoneOn ρ (Ici 0) ∧
      (∀ z : EuclideanSpace ℝ (Fin n), ‖euclideanPoissonKernel 1 z‖ₑ = ρ ‖z‖) ∧
      ∫⁻ z : EuclideanSpace ℝ (Fin n), ρ (max (‖z‖ - α) 0) ≤ ENNReal.ofReal (1 + α) ^ (n + 1) := by
  set c := Real.Gamma (((n : ℝ) + 1) / 2) / Real.pi ^ (((n : ℝ) + 1) / 2)
  have hc : 0 ≤ c := div_nonneg (Real.Gamma_nonneg_of_nonneg (by positivity)) (by positivity)
  set ρ : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (c * (1 + s ^ 2) ^ (-((n : ℝ) + 1) / 2))
  have hker (z : EuclideanSpace ℝ (Fin n)) : ‖euclideanPoissonKernel 1 z‖ₑ = ρ ‖z‖ := by
    have hinv : (1 + ‖z‖ ^ 2) ^ (-((n : ℝ) + 1) / 2) =
        ((1 ^ 2 + ‖z‖ ^ 2) ^ (((n : ℝ) + 1) / 2))⁻¹ := by
      rw [one_pow, neg_div, Real.rpow_neg (by positivity)]
    simp only [ρ, hinv]
    rw [Real.eNorm_of_nonneg (euclideanPoissonKernel_nonneg zero_le_one z),
      euclideanPoissonKernel_def, mul_one, div_eq_mul_inv]
  refine ⟨ρ, fun a ha b _ hab => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hc),
    hker, ?_⟩
  · have ha' := mem_Ici.1 ha
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr)
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (by positivity)) zero_le_two)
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
  -- `|z|` and `m = max(|z| - α, 0)` differ by at most `α`, so the brackets are comparable.
  have hm₀ : 0 ≤ max (‖z‖ - α) 0 := le_max_right _ _
  have hm₁ : ‖z‖ ≤ max (‖z‖ - α) 0 + α := sub_le_iff_le_add.1 (le_max_left _ _)
  have hm₂ : max (‖z‖ - α) 0 ≤ ‖z‖ := max_le (sub_le_self _ hα) (norm_nonneg z)
  generalize max (‖z‖ - α) 0 = m at hm₀ hm₁ hm₂ ⊢
  have hexp : (1 + α) ^ |-((n : ℝ) + 1)| = (1 + α) ^ (n + 1) := by
    rw [abs_neg, abs_of_nonneg (by positivity), ← Nat.cast_add_one, Real.rpow_natCast]
  have h := one_add_norm_sq_rpow_le_of_le_sq_mul (x := m) (y := z) (le_add_of_nonneg_right hα)
    (-((n : ℝ) + 1)) ?_ ?_
  · rwa [hexp, Real.norm_of_nonneg hm₀] at h
  · rw [Real.norm_of_nonneg hm₀]
    nlinarith [mul_nonneg hα (sq_nonneg ‖z‖), sq_nonneg (α * ‖z‖), pow_le_pow_left₀ hm₀ hm₂ 2]
  · rw [Real.norm_of_nonneg hm₀]
    nlinarith [pow_le_pow_left₀ (norm_nonneg z) hm₁ 2, mul_nonneg hα (sq_nonneg (m - 1)),
      mul_nonneg hα (sq_nonneg m), sq_nonneg (α * m)]

/-- The centred maximal function `M f` for Lebesgue measure controls the Poisson integral of any
function `f` on `ℝⁿ` with values in a real normed space: if `t ≥ 0` and `|y - x| ≤ α t`, then
`‖∫ P_t(y - z) f(z) dz‖ ≤ (1 + α)ⁿ⁺¹ M f(x)`. -/
theorem eNorm_integral_euclideanPoissonKernel_smul_le_mul_maximalFunction
    (f : EuclideanSpace ℝ (Fin n) → F) {x y : EuclideanSpace ℝ (Fin n)} {α t : ℝ} (ht : 0 ≤ t)
    (h : dist y x ≤ α * t) :
    ‖∫ z, euclideanPoissonKernel t (y - z) • f z‖ₑ ≤
      ENNReal.ofReal (1 + α) ^ (n + 1) * maximalFunction volume f x := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  have hα : 0 ≤ α := (mul_nonneg_iff_of_pos_right ht).1 (dist_nonneg.trans h)
  by_cases hf : AEStronglyMeasurable f volume
  swap
  · -- The kernel is continuous and positive, so the integrand is not measurable either.
    have hcont : Continuous fun z => euclideanPoissonKernel t (y - z) :=
      (continuous_euclideanPoissonKernel t).comp (continuous_const.sub continuous_id)
    rw [integral_non_aestronglyMeasurable fun hi => hf <| (aestronglyMeasurable_fun_smul_iff₀
      hcont.aestronglyMeasurable
      (ae_of_all _ fun z => (euclideanPoissonKernel_pos ht (y - z)).ne')).1 hi]
    simp
  obtain ⟨ρ, hρ, hker, hmass⟩ := exists_antitoneOn_eNorm_euclideanPoissonKernel_one_eq (n := n) hα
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
theorem iSup_coneAt_eNorm_integral_euclideanPoissonKernel_smul_le_mul_maximalFunction
    (f : EuclideanSpace ℝ (Fin n) → F) {α : ℝ} (hα : 0 ≤ α) (x : EuclideanSpace ℝ (Fin n)) :
    ⨆ p ∈ coneAt α x, ‖∫ z, euclideanPoissonKernel p.2 (p.1 - z) • f z‖ₑ ≤
      ENNReal.ofReal (1 + α) ^ (n + 1) * maximalFunction volume f x :=
  iSup₂_le fun _ hp => eNorm_integral_euclideanPoissonKernel_smul_le_mul_maximalFunction f
    (snd_pos_of_mem_coneAt hα hp).le (mem_coneAt.1 hp).le

end TauCeti
