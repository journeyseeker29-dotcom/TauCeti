/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.PoissonIntegral.Euclidean
public import TauCeti.MeasureTheory.Measure.Carleson.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The Poisson test for Carleson measures

Let `ν` be a measure on `ℝⁿ × ℝ` and let `P_t` be the Euclidean Poisson kernel
(`TauCeti.euclideanPoissonKernel`). If the Poisson integral `f ↦ ∫ P_t(y - z) f(z) dz` is bounded
from `Lᵖ(ℝⁿ)` to `Lᵖ(ν)`, then `ν` is a Carleson measure for Lebesgue measure. It is enough to test
on indicators of balls: the Poisson integral of the indicator of `B(x, 2r)` is at least
`c₀ = ∫_{B(0, 1)} P_1 > 0` on the Carleson box over `B(x, r)`.

## Main results

* `MeasureTheory.Measure.ofReal_rpow_mul_carlesonNorm_le_of_forall_ball`: the bound
  `c₀ᵖ ‖ν‖_C ≤ 2ⁿ C` for a real `p ≥ 0`, if `∫⁻ |∫_B P_t(y - z) dz|ᵖ dν(y, t) ≤ C |B|` for every
  ball `B` of positive radius.
* `MeasureTheory.Measure.isCarlesonMeasure_of_forall_memLp_lintegral_poisson_le`: `ν` is a Carleson
  measure if, for some real `p > 0` and some `C < ∞`,
  `∫⁻ |∫ P_t(y - z) f(z) dz|ᵖ dν(y, t) ≤ C ∫⁻ |f|ᵖ` for every `f ∈ Lᵖ(ℝⁿ)`.

## References

* L. Carleson, *Interpolations by bounded analytic functions and the corona problem*, Ann. of
  Math. (2) **76** (1962), 547–559.
* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton University Press, 1993, Chapter II, §2.2.
-/

public section

open Metric Set TauCeti TauCeti.Carleson
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

variable {n : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin n) × ℝ)} {p : ℝ≥0} {C : ℝ≥0∞}

/-- **The Poisson test on balls.** Let `ν` be a measure on `ℝⁿ × ℝ`, let `p ≥ 0` be real and let
`C ∈ [0, ∞]`. If `∫⁻ |∫_{B(x, r)} P_t(y - z) dz|ᵖ dν(y, t) ≤ C |B(x, r)|` for all `x` and all
`r > 0`, then `c₀ᵖ ‖ν‖_C ≤ 2ⁿ C` for the Carleson norm of `ν` with respect to Lebesgue measure and
`c₀ = ∫_{B(0, 1)} P_1`. -/
theorem ofReal_rpow_mul_carlesonNorm_le_of_forall_ball
    (h : ∀ (x : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r →
      ∫⁻ q, ‖∫ z in ball x r, euclideanPoissonKernel q.2 (q.1 - z)‖ₑ ^ (p : ℝ) ∂ν ≤
        C * volume (ball x r)) :
    ENNReal.ofReal (∫ w in ball (0 : EuclideanSpace ℝ (Fin n)) 1, euclideanPoissonKernel 1 w) ^
      (p : ℝ) * ν.carlesonNorm volume ≤ 2 ^ n * C := by
  set c₀ := ∫ w in ball (0 : EuclideanSpace ℝ (Fin n)) 1, euclideanPoissonKernel 1 w
  simp_rw [carlesonNorm_def, ENNReal.mul_iSup]
  refine iSup₂_le fun x r => ?_
  rcases le_or_gt r 0 with hr | hr
  · simp [carlesonBox_eq_empty_of_nonpos hr]
  have hlow {q : EuclideanSpace ℝ (Fin n) × ℝ} (hq : q ∈ carlesonBox x r) :
      c₀ ≤ ∫ z in ball x (2 * r), euclideanPoissonKernel q.2 (q.1 - z) := by
    obtain ⟨hd, ht, htr⟩ := mem_carlesonBox.1 hq
    have hc₀ := setIntegral_ball_euclideanPoissonKernel_sub ht q.1 1
    rw [mul_one] at hc₀
    refine hc₀.symm.le.trans (setIntegral_mono_set
      ((integrable_euclideanPoissonKernel q.2).comp_sub_left q.1).integrableOn
      (ae_of_all _ fun z => euclideanPoissonKernel_nonneg ht.le _)
      (ball_subset_ball' ?_).eventuallySubset)
    linarith
  rw [← mul_div_assoc]
  refine ENNReal.div_le_of_le_mul ?_
  calc ENNReal.ofReal c₀ ^ (p : ℝ) * ν (carlesonBox x r)
      = ∫⁻ _ in carlesonBox x r, ENNReal.ofReal c₀ ^ (p : ℝ) ∂ν := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ q in carlesonBox x r,
          ‖∫ z in ball x (2 * r), euclideanPoissonKernel q.2 (q.1 - z)‖ₑ ^ (p : ℝ) ∂ν :=
        setLIntegral_mono' (measurableSet_carlesonBox x r) fun q hq => ENNReal.rpow_le_rpow
          ((ENNReal.ofReal_le_ofReal (hlow hq)).trans (Real.ofReal_le_eNorm _)) p.coe_nonneg
    _ ≤ C * volume (ball x (2 * r)) :=
        (setLIntegral_le_lintegral _ _).trans (h x (2 * r) (by positivity))
    _ = 2 ^ n * C * volume (ball x r) := by
        rw [addHaar_ball_two_mul, finrank_euclideanSpace_fin]
        ring

/-- **The Poisson test, sufficiency.** Let `ν` be a measure on `ℝⁿ × ℝ`, let `p > 0` be real and
let `C < ∞`. If `∫⁻ |∫ P_t(y - z) f(z) dz|ᵖ dν(y, t) ≤ C ∫⁻ |f|ᵖ` for every real-valued
`f ∈ Lᵖ(ℝⁿ)`, then `ν` is a Carleson measure with respect to Lebesgue measure. -/
theorem isCarlesonMeasure_of_forall_memLp_lintegral_poisson_le (hp : p ≠ 0) (hC : C ≠ ∞)
    (h : ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, MemLp f p volume →
      ∫⁻ q, ‖∫ z, euclideanPoissonKernel q.2 (q.1 - z) * f z‖ₑ ^ (p : ℝ) ∂ν ≤
        C * ∫⁻ z, ‖f z‖ₑ ^ (p : ℝ)) :
    ν.IsCarlesonMeasure volume := by
  have hball := ofReal_rpow_mul_carlesonNorm_le_of_forall_ball (ν := ν) (p := p) (C := C)
    fun x r _ => by
      have hmul (q : EuclideanSpace ℝ (Fin n) × ℝ) :
          ∫ z, euclideanPoissonKernel q.2 (q.1 - z) * (ball x r).indicator (fun _ => (1 : ℝ)) z =
            ∫ z in ball x r, euclideanPoissonKernel q.2 (q.1 - z) := by
        rw [← integral_indicator measurableSet_ball]
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        by_cases hz : z ∈ ball x r <;> simp [hz]
      have hvol : ∫⁻ z, ‖(ball x r).indicator (fun _ => (1 : ℝ)) z‖ₑ ^ (p : ℝ) =
          volume (ball x r) := by
        rw [← lintegral_indicator_one measurableSet_ball]
        refine lintegral_congr fun z => ?_
        by_cases hz : z ∈ ball x r <;> simp [hz, pos_iff_ne_zero, hp]
      simpa only [hmul, hvol] using h ((ball x r).indicator fun _ => 1) (memLp_indicator_const p
        measurableSet_ball.nullMeasurableSet 1 (Or.inr measure_ball_lt_top.ne))
  have hc₀ : 0 < ∫ w in ball (0 : EuclideanSpace ℝ (Fin n)) 1, euclideanPoissonKernel 1 w :=
    setIntegral_pos_of_ae_pos (measure_ball_pos volume 0 one_pos).ne'
      (integrable_euclideanPoissonKernel 1).integrableOn
      (ae_of_all _ fun w => euclideanPoissonKernel_pos one_pos w)
  rw [isCarlesonMeasure_iff]
  refine ENNReal.lt_top_of_mul_ne_top_right (ne_top_of_le_ne_top (by finiteness) hball) ?_
  exact (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hc₀) ENNReal.ofReal_ne_top).ne'

end MeasureTheory.Measure
