/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.PoissonIntegral.Euclidean
public import TauCeti.MeasureTheory.Integral.MaximalFunction
public import TauCeti.MeasureTheory.Measure.Carleson.Basic
import TauCeti.Analysis.PDE.PoissonIntegral.Nontangential
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Integral.Lebesgue.Basic
import TauCeti.MeasureTheory.Integral.Lebesgue.Indicator
import TauCeti.MeasureTheory.Measure.Carleson.Embedding
import TauCeti.MeasureTheory.Measure.Carleson.Tent
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The Poisson test for Carleson measures

Let `ν` be a measure on `ℝⁿ × ℝ` and let `P_t` be the Euclidean Poisson kernel
(`TauCeti.euclideanPoissonKernel`). If the Poisson integral `f ↦ ∫ P_t(y - z) f(z) dz` is bounded
from `Lᵖ(ℝⁿ)` to `Lᵖ(ν)`, then `ν` is a Carleson measure for Lebesgue measure. It is enough to test
on indicators of balls: the Poisson integral of the indicator of `B(x, 2r)` is at least
`c₀ = ∫_{B(0, 1)} P_1 > 0` on the Carleson box over `B(x, r)`.

Conversely, if `ν` gives no mass to `{q | q.2 ≤ 0}` and `1 < p < ∞`, a Carleson measure `ν` makes
the Poisson integral bounded from `Lᵖ(ℝⁿ)` to `Lᵖ(ν)`. This direction combines Carleson's
embedding, the bound of the Poisson integral by the maximal function on cones, and the strong-type
maximal inequality.

## Main results

In the namespace `MeasureTheory.Measure`:

* `ofReal_rpow_mul_carlesonNorm_le_of_forall_lintegral_euclideanPoissonKernel_ball_le`: the bound
  `c₀ᵖ ‖ν‖_C ≤ 2ⁿ C` for a real `p ≥ 0`, if `∫⁻ |∫_B P_t(y - z) dz|ᵖ dν(y, t) ≤ C |B|` for every
  ball `B` of positive radius.
* `isCarlesonMeasure_of_forall_memLp_lintegral_euclideanPoissonKernel_le`: `ν` is a Carleson
  measure if, for some real `p > 0` and some `C < ∞`,
  `∫⁻ |∫ P_t(y - z) f(z) dz|ᵖ dν(y, t) ≤ C ∫⁻ |f|ᵖ` for every `f ∈ Lᵖ(ℝⁿ)`.
* `lintegral_rpow_enorm_integral_euclideanPoissonKernel_smul_le`: the converse bound, for
  `ν {q | q.2 ≤ 0} = 0` and `1 < p < ∞`.
* `isCarlesonMeasure_iff_exists_forall_memLp_lintegral_euclideanPoissonKernel_le`: for
  `ν {q | q.2 ≤ 0} = 0` and `1 < p < ∞`, `ν` is a Carleson measure if and only if the Poisson
  integral is bounded from `Lᵖ(ℝⁿ)` to `Lᵖ(ν)`.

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
theorem ofReal_rpow_mul_carlesonNorm_le_of_forall_lintegral_euclideanPoissonKernel_ball_le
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
    obtain ⟨ht, hsub⟩ := mem_tent.1 (carlesonBox_subset_tent_ball x r hq)
    have hc₀ := setIntegral_ball_euclideanPoissonKernel_sub ht q.1 1
    rw [mul_one] at hc₀
    exact hc₀.symm.le.trans (setIntegral_mono_set
      ((integrable_euclideanPoissonKernel q.2).comp_sub_left q.1).integrableOn
      (ae_of_all _ fun z => euclideanPoissonKernel_nonneg ht.le _) hsub.eventuallySubset)
  rw [← mul_div_assoc]
  refine ENNReal.div_le_of_le_mul ?_
  calc ENNReal.ofReal c₀ ^ (p : ℝ) * ν (carlesonBox x r)
      ≤ ∫⁻ q in carlesonBox x r,
          ‖∫ z in ball x (2 * r), euclideanPoissonKernel q.2 (q.1 - z)‖ₑ ^ (p : ℝ) ∂ν :=
        mul_measure_le_setLIntegral₀ (measurableSet_carlesonBox x r).nullMeasurableSet
          fun q hq => ENNReal.rpow_le_rpow
            ((ENNReal.ofReal_le_ofReal (hlow hq)).trans (Real.ofReal_le_eNorm _)) p.coe_nonneg
    _ ≤ C * volume (ball x (2 * r)) :=
        (setLIntegral_le_lintegral _ _).trans (h x (2 * r) (by positivity))
    _ = 2 ^ n * C * volume (ball x r) := by
        rw [addHaar_ball_two_mul, finrank_euclideanSpace_fin]
        ring

/-- **The Poisson test, sufficiency.** Let `ν` be a measure on `ℝⁿ × ℝ`, let `p > 0` be real and
let `C < ∞`. If `∫⁻ |∫ P_t(y - z) f(z) dz|ᵖ dν(y, t) ≤ C ∫⁻ |f|ᵖ` for every real-valued
`f ∈ Lᵖ(ℝⁿ)`, then `ν` is a Carleson measure with respect to Lebesgue measure. -/
theorem isCarlesonMeasure_of_forall_memLp_lintegral_euclideanPoissonKernel_le
    (hp : p ≠ 0) (hC : C ≠ ∞)
    (h : ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, MemLp f p volume →
      ∫⁻ q, ‖∫ z, euclideanPoissonKernel q.2 (q.1 - z) * f z‖ₑ ^ (p : ℝ) ∂ν ≤
        C * ∫⁻ z, ‖f z‖ₑ ^ (p : ℝ)) :
    ν.IsCarlesonMeasure volume := by
  have hball :=
    ofReal_rpow_mul_carlesonNorm_le_of_forall_lintegral_euclideanPoissonKernel_ball_le
      (ν := ν) (p := p) (C := C) fun x r _ => by
        have hmul (q : EuclideanSpace ℝ (Fin n) × ℝ) :
            ∫ z, euclideanPoissonKernel q.2 (q.1 - z) * (ball x r).indicator (fun _ => (1 : ℝ)) z =
              ∫ z in ball x r, euclideanPoissonKernel q.2 (q.1 - z) := by
          simpa only [smul_eq_mul, mul_comm] using integral_indicator_one_smul (𝕜 := ℝ)
            (f := fun z => euclideanPoissonKernel q.2 (q.1 - z)) (μ := volume)
            (measurableSet_ball (x := x) (ε := r))
        have hvol := lintegral_enorm_rpow_indicator_one (E := ℝ) volume
          (measurableSet_ball (x := x) (ε := r)).nullMeasurableSet
          (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hp))
        rw [Pi.one_def] at hvol
        simpa only [hmul, hvol] using h ((ball x r).indicator fun _ => 1) (memLp_indicator_const p
          measurableSet_ball.nullMeasurableSet 1 (Or.inr measure_ball_lt_top.ne))
  have hc₀ : 0 < ∫ w in ball (0 : EuclideanSpace ℝ (Fin n)) 1, euclideanPoissonKernel 1 w :=
    setIntegral_pos_of_ae_pos (measure_ball_pos volume 0 one_pos).ne'
      (integrable_euclideanPoissonKernel 1).integrableOn
      (ae_of_all _ fun w => euclideanPoissonKernel_pos one_pos w)
  rw [isCarlesonMeasure_iff]
  refine ENNReal.lt_top_of_mul_ne_top_right (ne_top_of_le_ne_top (by finiteness) hball) ?_
  exact (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hc₀) ENNReal.ofReal_ne_top).ne'

/-- Lebesgue measure on `ℝⁿ` is doubling with constant `2ⁿ`. -/
private theorem isDoubling_volume_euclideanSpace (n : ℕ) :
    IsDoubling (volume : Measure (EuclideanSpace ℝ (Fin n))) (2 ^ n) :=
  isDoubling_iff.2 fun x r => by
  rw [addHaar_ball_two_mul, finrank_euclideanSpace_fin]
  simp

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The Poisson integral `(y, t) ↦ ∫ P_t(y - z) f(z) dz` of an a.e. strongly measurable `f` is
strongly measurable on `ℝⁿ × ℝ`. -/
private theorem stronglyMeasurable_integral_euclideanPoissonKernel_smul
    {f : EuclideanSpace ℝ (Fin n) → F} (hf : AEStronglyMeasurable f volume) :
    StronglyMeasurable fun q : EuclideanSpace ℝ (Fin n) × ℝ =>
      ∫ z, euclideanPoissonKernel q.2 (q.1 - z) • f z := by
  have hEq : (fun q : EuclideanSpace ℝ (Fin n) × ℝ =>
      ∫ z, euclideanPoissonKernel q.2 (q.1 - z) • f z) =
      fun q => ∫ z, euclideanPoissonKernel q.2 (q.1 - z) • hf.mk f z :=
    funext fun q => integral_congr_ae (hf.ae_eq_mk.mono fun z hz => by dsimp only; rw [hz])
  rw [hEq]
  have hker : Measurable fun qz : (EuclideanSpace ℝ (Fin n) × ℝ) × EuclideanSpace ℝ (Fin n) =>
      euclideanPoissonKernel qz.1.2 (qz.1.1 - qz.2) := by
    simp only [euclideanPoissonKernel_def]
    fun_prop
  have hjoint : StronglyMeasurable
      fun qz : (EuclideanSpace ℝ (Fin n) × ℝ) × EuclideanSpace ℝ (Fin n) =>
        euclideanPoissonKernel qz.1.2 (qz.1.1 - qz.2) • hf.mk f qz.2 :=
    hker.stronglyMeasurable.smul (hf.stronglyMeasurable_mk.comp_measurable measurable_snd)
  exact hjoint.integral_prod_right' (ν := (volume : Measure (EuclideanSpace ℝ (Fin n))))

/-- **The Poisson test, necessity.** Let `ν` be a measure on `ℝⁿ × ℝ` with `ν {q | q.2 ≤ 0} = 0`
and let `1 < p < ∞`. Then for every
a.e. strongly measurable `f` on `ℝⁿ` with values in a real normed space,
`∫⁻ ‖∫ P_t(y - z) f(z) dz‖ᵖ dν(y, t) ≤ 2²ⁿ 2^{(n+1)p} C(n, p) ‖ν‖_C ∫⁻ ‖f‖ᵖ`, where `C(n, p)` is
`TauCeti.maximalFunctionConst n p`. -/
theorem lintegral_rpow_enorm_integral_euclideanPoissonKernel_smul_le
    (hν : ν {q | q.2 ≤ 0} = 0) (hp : 1 < p)
    {f : EuclideanSpace ℝ (Fin n) → F} (hf : AEStronglyMeasurable f volume) :
    ∫⁻ q, ‖∫ z, euclideanPoissonKernel q.2 (q.1 - z) • f z‖ₑ ^ (p : ℝ) ∂ν ≤
      2 ^ (2 * n) * 2 ^ (((n : ℝ) + 1) * p) * maximalFunctionConst n p *
        ν.carlesonNorm volume * ∫⁻ x, ‖f x‖ₑ ^ (p : ℝ) := by
  have hp0 : (0 : ℝ) ≤ p := p.coe_nonneg
  have hD := isDoubling_volume_euclideanSpace n
  -- Carleson's embedding applied to the Poisson integral.
  have hemb := hD.lintegral_enorm_rpow_le_carlesonNorm_mul_lintegral_iSup_coneAt_rpow hν
    (F := fun q : EuclideanSpace ℝ (Fin n) × ℝ =>
      ∫ z, euclideanPoissonKernel q.2 (q.1 - z) • f z)
    (stronglyMeasurable_integral_euclideanPoissonKernel_smul hf).eNorm.aemeasurable hp0
  -- On the cone of aperture one, the Poisson integral is at most `2ⁿ⁺¹ M f`.
  have hcone (x : EuclideanSpace ℝ (Fin n)) :
      ⨆ q ∈ coneAt 1 x, ‖∫ z, euclideanPoissonKernel q.2 (q.1 - z) • f z‖ₑ ≤
        2 ^ (n + 1) * maximalFunction volume f x := by
    simpa [show (1 : ℝ) + 1 = 2 by norm_num] using
      iSup_coneAt_eNorm_integral_euclideanPoissonKernel_smul_le_mul_maximalFunction f zero_le_one x
  have hN : ∫⁻ x, (⨆ q ∈ coneAt 1 x, ‖∫ z, euclideanPoissonKernel q.2 (q.1 - z) • f z‖ₑ) ^ (p : ℝ) ≤
      2 ^ (((n : ℝ) + 1) * p) * ∫⁻ x, maximalFunction volume f x ^ (p : ℝ) := by
    calc ∫⁻ x, (⨆ q ∈ coneAt 1 x, ‖∫ z, euclideanPoissonKernel q.2 (q.1 - z) • f z‖ₑ) ^ (p : ℝ)
        ≤ ∫⁻ x, (2 ^ (n + 1) * maximalFunction volume f x) ^ (p : ℝ) :=
          lintegral_mono fun x => ENNReal.rpow_le_rpow (hcone x) hp0
      _ = ∫⁻ x, 2 ^ (((n : ℝ) + 1) * p) * maximalFunction volume f x ^ (p : ℝ) := by
          refine lintegral_congr fun x => ?_
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp0, ← ENNReal.rpow_natCast (2 : ℝ≥0∞) (n + 1),
            ← ENNReal.rpow_mul]
          rw [Nat.cast_add_one]
      _ = 2 ^ (((n : ℝ) + 1) * p) * ∫⁻ x, maximalFunction volume f x ^ (p : ℝ) :=
          lintegral_const_mul'' _ ((measurable_maximalFunction volume f).pow_const _).aemeasurable
  have hmax := lintegral_rpow_maximalFunction_le volume hf.eNorm (p := p) (by exact_mod_cast hp)
  rw [finrank_euclideanSpace_fin] at hmax
  have hD2 : ((2 ^ n : ℝ≥0) : ℝ≥0∞) ^ 2 = 2 ^ (2 * n) := by
    push_cast
    rw [← pow_mul, mul_comm]
  calc ∫⁻ q, ‖∫ z, euclideanPoissonKernel q.2 (q.1 - z) • f z‖ₑ ^ (p : ℝ) ∂ν
      ≤ ((2 ^ n : ℝ≥0) : ℝ≥0∞) ^ 2 * ν.carlesonNorm volume *
          ∫⁻ x, (⨆ q ∈ coneAt 1 x,
            ‖∫ z, euclideanPoissonKernel q.2 (q.1 - z) • f z‖ₑ) ^ (p : ℝ) := hemb
    _ ≤ 2 ^ (2 * n) * ν.carlesonNorm volume *
          (2 ^ (((n : ℝ) + 1) * p) * (maximalFunctionConst n p * ∫⁻ x, ‖f x‖ₑ ^ (p : ℝ))) := by
        rw [hD2]
        gcongr
        exact hN.trans (by gcongr)
    _ = 2 ^ (2 * n) * 2 ^ (((n : ℝ) + 1) * p) * maximalFunctionConst n p *
          ν.carlesonNorm volume * ∫⁻ x, ‖f x‖ₑ ^ (p : ℝ) := by ring

/-- **The Poisson test.** Let `ν` be a measure on `ℝⁿ × ℝ` with `ν {q | q.2 ≤ 0} = 0`, and let
`1 < p < ∞`. Then `ν` is a Carleson measure with respect to Lebesgue measure if and only if the
Poisson integral `f ↦ ∫ P_t(y - z) f(z) dz` is bounded from `Lᵖ(ℝⁿ)` to `Lᵖ(ν)`. -/
theorem isCarlesonMeasure_iff_exists_forall_memLp_lintegral_euclideanPoissonKernel_le
    (hν : ν {q | q.2 ≤ 0} = 0) (hp : 1 < p) :
    ν.IsCarlesonMeasure volume ↔
      ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, MemLp f p volume →
        ∫⁻ q, ‖∫ z, euclideanPoissonKernel q.2 (q.1 - z) * f z‖ₑ ^ (p : ℝ) ∂ν ≤
          C * ∫⁻ z, ‖f z‖ₑ ^ (p : ℝ) := by
  refine ⟨fun hcar => ⟨2 ^ (2 * n) * 2 ^ (((n : ℝ) + 1) * p) * maximalFunctionConst n p *
    ν.carlesonNorm volume, ?_, fun f hf => ?_⟩, fun ⟨C, hC, h⟩ =>
    isCarlesonMeasure_of_forall_memLp_lintegral_euclideanPoissonKernel_le
      (zero_lt_one.trans hp).ne' hC h⟩
  · have hK : 2 ^ (2 * n) * 2 ^ (((n : ℝ) + 1) * (p : ℝ)) * maximalFunctionConst n p ≠ ∞ := by
      finiteness [maximalFunctionConst_ne_top]
    exact ENNReal.mul_ne_top hK (isCarlesonMeasure_iff.1 hcar).ne
  · simpa only [smul_eq_mul] using
      lintegral_rpow_enorm_integral_euclideanPoissonKernel_smul_le hν hp
        hf.aestronglyMeasurable

end MeasureTheory.Measure
