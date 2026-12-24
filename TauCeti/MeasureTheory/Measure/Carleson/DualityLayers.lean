/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Carleson.AreaFunctional
public import TauCeti.MeasureTheory.Measure.Carleson.Tent
public import TauCeti.MeasureTheory.Integral.MaximalFunction.Doubling.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Stopping-time layers for tent space duality
Let `Oⱼ = {A(F) > 2ʲ}` be the superlevel sets of the area functional `A(F)`, let
`Ωⱼ = {M_u(1_{Oⱼ}) > 1/2}` be their enlargements, and `T(Ωⱼ)` the tent over `Ωⱼ`.
## Main results
* `setLIntegral_enorm_sq_tent_diff_le`: bound for `‖F‖ₑ²` on `T(Ωₖ) \ T(Ωₖ₊₁)`.
* `setLIntegral_enorm_mul_tent_diff_le`: `‖F‖ₑ * ‖G‖ₑ` on `T(Ωₖ) \ T(Ωₖ₊₁)`.

## References

* R. R. Coifman, Y. Meyer, E. M. Stein, *Some new function spaces and their applications
  to harmonic analysis*, J. Funct. Anal. **62** (1985), 304–335.
-/

public section

open MeasureTheory Metric Set TauCeti
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} {D : ℝ≥0}

private theorem measure_ball_le_two_mul_measure_sdiff_of_notMem_tent
    (hfin : ∀ (x : X) (r : ℝ), μ (ball x r) ≠ ∞) {O : Set X} (hO : MeasurableSet O)
    {p : X × ℝ} (hp : p ∉ tent {x | (1 / 2 : ℝ≥0∞) <
      uncenteredMaximalFunction μ (O.indicator (fun _ => (1 : ℝ≥0∞))) x}) :
    μ (ball p.1 p.2) ≤ 2 * μ (ball p.1 p.2 \ O) := by
  rcases eq_or_ne (μ (ball p.1 p.2)) 0 with h0 | hpos
  · simp [h0]
  have hp2 : 0 < p.2 := not_le.1 fun hle => hpos (by simp [ball_eq_empty.2 hle])
  obtain ⟨x, hxball, hxnot⟩ := not_subset.1 fun hs => hp (mem_tent.2 ⟨hp2, hs⟩)
  have havg : μ (ball p.1 p.2 ∩ O) / μ (ball p.1 p.2) ≤ 1 / 2 := by
    have h1 := setLAverage_le_uncenteredMaximalFunction μ (O.indicator fun _ => (1 : ℝ≥0∞)) hxball
    rw [setLAverage_eq] at h1
    have hEq : (fun y => ‖O.indicator (fun _ => (1 : ℝ≥0∞)) y‖ₑ) = O.indicator (1 : X → ℝ≥0∞) := by
      ext y; by_cases hy : y ∈ O <;> simp [hy]
    rw [hEq, lintegral_indicator hO, Measure.restrict_restrict hO] at h1
    simp only [Pi.one_apply] at h1
    rw [setLIntegral_const, one_mul, inter_comm] at h1
    exact h1.trans (not_lt.1 hxnot)
  have hinter : 2 * μ (ball p.1 p.2 ∩ O) ≤ μ (ball p.1 p.2) :=
    calc 2 * μ (ball p.1 p.2 ∩ O)
        ≤ 2 * ((1 / 2 : ℝ≥0∞) * μ (ball p.1 p.2)) := by
          gcongr; exact (ENNReal.div_le_iff hpos (hfin _ _)).1 havg
      _ = μ (ball p.1 p.2) := by rw [← mul_assoc, ENNReal.mul_div_cancel (by norm_num) (by norm_num), one_mul]
  have hadd : μ (ball p.1 p.2) = μ (ball p.1 p.2 ∩ O) + μ (ball p.1 p.2 \ O) := by
    rw [← measure_union disjoint_sdiff_inter.symm (measurableSet_ball.diff hO), inter_union_sdiff]
  refine (ENNReal.add_le_add_iff_left (hfin p.1 p.2)).1 ?_
  calc μ (ball p.1 p.2) + μ (ball p.1 p.2) = 2 * μ (ball p.1 p.2) := (two_mul _).symm
    _ = 2 * μ (ball p.1 p.2 ∩ O) + 2 * μ (ball p.1 p.2 \ O) := by rw [hadd, mul_add]
    _ ≤ μ (ball p.1 p.2) + 2 * μ (ball p.1 p.2 \ O) := by gcongr

variable [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] {E₁ E₂ : Type*} [ENorm E₁]
  [ENorm E₂]

/-- **The `F`-part of a stopping-time layer.** Let `μ` be a locally finite doubling measure,
  positive on nonempty open sets, on a space whose open sets are measurable. If `‖F ·‖ₑ` is
  a.e. measurable for `dμ dt / t`, then on `T(Ωₖ) \ T(Ωₖ₊₁)`,
  `∫⁻ ‖F p‖ₑ² dμ dt / t ≤ 8 * (2ᵏ)² * μ Ωₖ`. -/
theorem setLIntegral_enorm_sq_tent_diff_le (hD : IsDoubling μ D) {F : X × ℝ → E₁}
    (hF : AEMeasurable (fun p => ‖F p‖ₑ) μ.upperHalfSpaceMeasure) (k : ℤ) :
    let O : ℤ → Set X := fun j => {x | (2 : ℝ≥0∞) ^ j < μ.areaFunctional F x}
    let Ω : ℤ → Set X := fun j =>
      {x | (1 / 2 : ℝ≥0∞) < uncenteredMaximalFunction μ ((O j).indicator (fun _ => (1 : ℝ≥0∞))) x}
    ∫⁻ p in tent (Ω k) \ tent (Ω (k + 1)), ‖F p‖ₑ ^ 2 ∂μ.upperHalfSpaceMeasure ≤
      8 * ((2 : ℝ≥0∞) ^ k) ^ 2 * μ (Ω k) := by
  intro O Ω
  have : SecondCountableTopology X := secondCountableTopology_of_isDoubling hD
  have : SFinite μ := inferInstance
  have hfin : ∀ (x : X) (r : ℝ), μ (ball x r) ≠ ∞ := hD.measure_ball_ne_top
  have h1 := setLIntegral_enorm_sq_le_mul_setLIntegral_areaFunctional_sq hfin hF
    ((measurableSet_tent (Ω k)).diff (measurableSet_tent (Ω (k + 1))))
    (E' := Ω k \ O (k + 1)) (c := 2) fun p hp _ => by
      rw [← inter_sdiff_assoc, inter_eq_left.2 (mem_tent.1 hp.1).2]
      exact measure_ball_le_two_mul_measure_sdiff_of_notMem_tent hfin
        (measurableSet_lt measurable_const (measurable_areaFunctional hF)) hp.2
  have h2 : ∫⁻ x in Ω k \ O (k + 1), μ.areaFunctional F x ^ 2 ∂μ ≤
      ((2 : ℝ≥0∞) ^ (k + 1)) ^ 2 * μ (Ω k) :=
    calc ∫⁻ x in Ω k \ O (k + 1), μ.areaFunctional F x ^ 2 ∂μ
        ≤ ∫⁻ x in Ω k \ O (k + 1), ((2 : ℝ≥0∞) ^ (k + 1)) ^ 2 ∂μ := by
          refine setLIntegral_mono measurable_const fun x hx => pow_le_pow_left (not_lt.1 ?_) 2
          exact fun hlt => hx.2 hlt
      _ ≤ ((2 : ℝ≥0∞) ^ (k + 1)) ^ 2 * μ (Ω k) := by
          rw [setLIntegral_const]; gcongr; exact sdiff_subset
  calc ∫⁻ p in tent (Ω k) \ tent (Ω (k + 1)), ‖F p‖ₑ ^ 2 ∂μ.upperHalfSpaceMeasure
      ≤ 2 * ∫⁻ x in Ω k \ O (k + 1), μ.areaFunctional F x ^ 2 ∂μ := h1
    _ ≤ 2 * (((2 : ℝ≥0∞) ^ (k + 1)) ^ 2 * μ (Ω k)) := by gcongr
    _ = 8 * ((2 : ℝ≥0∞) ^ k) ^ 2 * μ (Ω k) := by
      rw [ENNReal.zpow_add (by norm_num) (by norm_num) k 1, zpow_one, mul_pow]; ring

/-- **A stopping-time layer of the duality pairing.** Under the hypotheses of
  `setLIntegral_enorm_sq_tent_diff_le`, if also `‖G ·‖ₑ` is a.e. measurable for `dμ dt / t`,
  then on `T(Ωₖ) \ T(Ωₖ₊₁)`,
  `∫⁻ ‖F p‖ₑ * ‖G p‖ₑ dμ dt / t ≤ 4 * D * ‖ν_G‖_C^(1/2) * (2ᵏ * μ Ωₖ)`
  where `ν_G` is `dμ dt / t` with density `‖G ·‖ₑ²`. -/
theorem setLIntegral_enorm_mul_tent_diff_le (hD : IsDoubling μ D) {F : X × ℝ → E₁}
    {G : X × ℝ → E₂} (hF : AEMeasurable (fun p => ‖F p‖ₑ) μ.upperHalfSpaceMeasure)
    (hG : AEMeasurable (fun p => ‖G p‖ₑ) μ.upperHalfSpaceMeasure) (k : ℤ) :
    let O : ℤ → Set X := fun j => {x | (2 : ℝ≥0∞) ^ j < μ.areaFunctional F x}
    let Ω : ℤ → Set X := fun j =>
      {x | (1 / 2 : ℝ≥0∞) < uncenteredMaximalFunction μ ((O j).indicator (fun _ => (1 : ℝ≥0∞))) x}
    ∫⁻ p in tent (Ω k) \ tent (Ω (k + 1)),
      ‖F p‖ₑ * ‖G p‖ₑ ∂μ.upperHalfSpaceMeasure ≤
      4 * (D : ℝ≥0∞) *
        ((μ.upperHalfSpaceMeasure.withDensity fun p => ‖G p‖ₑ ^ 2).carlesonNorm μ)
        ^ (1 / 2 : ℝ) * ((2 : ℝ≥0∞) ^ k * μ (Ω k)) := by
  intro O Ω
  set R := tent (Ω k) \ tent (Ω (k + 1))
  set νG := μ.upperHalfSpaceMeasure.withDensity fun p => ‖G p‖ₑ ^ 2
  have hG_R : ∫⁻ p in R, ‖G p‖ₑ ^ 2 ∂μ.upperHalfSpaceMeasure ≤
      (D : ℝ≥0∞) ^ 2 * νG.carlesonNorm μ * μ (Ω k) := by
    rw [← withDensity_apply _ ((measurableSet_tent _).diff (measurableSet_tent _))]
    exact (measure_mono sdiff_subset).trans (hD.measure_tent_le_carlesonNorm_mul _ (Ω k))
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.upperHalfSpaceMeasure.restrict R)
    Real.HolderConjugate.two_two hF.restrict hG.restrict
  simp only [Pi.mul_apply, ENNReal.rpow_two] at hcs
  have hsq : ∀ a : ℝ≥0∞, (a ^ 2) ^ (1 / 2 : ℝ) = a := fun a =>
    by rw [one_div]; exact ENNReal.pow_rpow_inv_natCast two_ne_zero a
  calc ∫⁻ p in R, ‖F p‖ₑ * ‖G p‖ₑ ∂μ.upperHalfSpaceMeasure
      ≤ (∫⁻ p in R, ‖F p‖ₑ ^ 2 ∂μ.upperHalfSpaceMeasure) ^ (1 / 2 : ℝ) *
          (∫⁻ p in R, ‖G p‖ₑ ^ 2 ∂μ.upperHalfSpaceMeasure) ^ (1 / 2 : ℝ) := hcs
    _ ≤ (8 * ((2 : ℝ≥0∞) ^ k) ^ 2 * μ (Ω k)) ^ (1 / 2 : ℝ) *
          ((D : ℝ≥0∞) ^ 2 * νG.carlesonNorm μ * μ (Ω k)) ^ (1 / 2 : ℝ) := by
        exact mul_le_mul'
          (ENNReal.rpow_le_rpow (setLIntegral_enorm_sq_tent_diff_le hD hF k) (by norm_num))
          (ENNReal.rpow_le_rpow hG_R (by norm_num))
    _ = (8 : ℝ≥0∞) ^ (1 / 2 : ℝ) * (D : ℝ≥0∞) * νG.carlesonNorm μ ^ (1 / 2 : ℝ) *
          ((2 : ℝ≥0∞) ^ k * μ (Ω k)) := by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2), hsq]
        have hm : μ (Ω k) ^ (1 / 2 : ℝ) * μ (Ω k) ^ (1 / 2 : ℝ) = μ (Ω k) := by
          rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2), ← pow_two, hsq]
        refine Eq.trans (b := (8 : ℝ≥0∞) ^ (1 / 2 : ℝ) * (D : ℝ≥0∞) *
          νG.carlesonNorm μ ^ (1 / 2 : ℝ) * ((2 : ℝ≥0∞) ^ k *
          (μ (Ω k) ^ (1 / 2 : ℝ) * μ (Ω k) ^ (1 / 2 : ℝ)))) ?_ ?_
        · ring
        · rw [hm]; ring
    _ ≤ 4 * (D : ℝ≥0∞) * νG.carlesonNorm μ ^ (1 / 2 : ℝ) *
          ((2 : ℝ≥0∞) ^ k * μ (Ω k)) := by
        gcongr
        calc (8 : ℝ≥0∞) ^ (1 / 2 : ℝ)
            ≤ ((4 : ℝ≥0∞) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by gcongr; norm_num
          _ = 4 := by rw [← ENNReal.rpow_mul]; norm_num

end MeasureTheory.Measure
