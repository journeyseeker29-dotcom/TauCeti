/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Carleson.AreaFunctional
public import TauCeti.MeasureTheory.Measure.Carleson.Tent
public import TauCeti.MeasureTheory.Integral.MaximalFunction.Uncentered.Indicator
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Stopping-time layers for tent space duality

Let `A(F)` be the area functional of `F : X × ℝ → E`. For `j : ℤ`, `Oⱼ = areaFunctionalLevel μ F j`
is the superlevel set `{A(F) > 2ʲ}`, and `Ωⱼ = enlargedLevel μ F j` is its enlargement
`{M_u(1_{Oⱼ}) > 1/2}` by the uncentred maximal function `M_u` (`uncenteredMaximalFunction`).

## Main results

* `setLIntegral_enorm_sq_tent_diff_le`: on `T(Ωₖ) \ T(Ωₖ₊₁)`, the integral of `‖F p‖ₑ²` for
  `dμ dt / t` is at most `8 * (2ᵏ)² * μ Ωₖ`.
* `IsDoubling.setLIntegral_enorm_mul_tent_diff_le`: on `T(Ωₖ) \ T(Ωₖ₊₁)`, the integral of
  `‖F p‖ₑ * ‖G p‖ₑ` for `dμ dt / t` is at most `4 * D * ‖ν_G‖_C^(1/2) * (2ᵏ * μ Ωₖ)`, where
  `ν_G` is `dμ dt / t` with density `‖G ·‖ₑ²`.
Summing these bounds over `k` leads to the tent space duality estimate.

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
variable {E : Type*} [ENorm E]

/-- The superlevel set `Oⱼ = {x | 2ʲ < A(F)(x)}` of the area functional `A(F)`. -/
noncomputable def areaFunctionalLevel (μ : Measure X) (F : X × ℝ → E) (j : ℤ) : Set X :=
  {x | (2 : ℝ≥0∞) ^ j < μ.areaFunctional F x}

theorem mem_areaFunctionalLevel {F : X × ℝ → E} {j : ℤ} {x : X} :
    x ∈ μ.areaFunctionalLevel F j ↔ (2 : ℝ≥0∞) ^ j < μ.areaFunctional F x := Iff.rfl

/-- The enlargement `Ωⱼ = {x | 1/2 < M_u(1_{Oⱼ})(x)}` of the superlevel set
`Oⱼ = areaFunctionalLevel μ F j` by the uncentred maximal function `M_u`. -/
noncomputable def enlargedLevel (μ : Measure X) (F : X × ℝ → E) (j : ℤ) : Set X :=
  {x | (1 / 2 : ℝ≥0∞) < uncenteredMaximalFunction μ
    ((μ.areaFunctionalLevel F j).indicator (1 : X → ℝ)) x}

theorem mem_enlargedLevel {F : X × ℝ → E} {j : ℤ} {x : X} :
    x ∈ μ.enlargedLevel F j ↔ (1 / 2 : ℝ≥0∞) <
      uncenteredMaximalFunction μ ((μ.areaFunctionalLevel F j).indicator (1 : X → ℝ)) x :=
  Iff.rfl

variable [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] {E₁ E₂ : Type*} [ENorm E₁]
  [ENorm E₂]

/-- **The `F`-part of a stopping-time layer.** Let `μ` be locally finite and positive on nonempty
open sets, and finite on balls, on a space whose open sets are measurable. If `‖F ·‖ₑ` is a.e.
measurable for `dμ dt / t`, then on the layer `T(Ωₖ) \ T(Ωₖ₊₁)` between the tents over the
enlarged levels `Ωⱼ = enlargedLevel μ F j`,
`∫⁻ ‖F p‖ₑ² dμ dt / t ≤ 8 * (2ᵏ)² * μ Ωₖ`. -/
theorem setLIntegral_enorm_sq_tent_diff_le
    (hfin : ∀ (x : X) (r : ℝ), μ (ball x r) ≠ ∞) {F : X × ℝ → E₁}
    (hF : AEMeasurable (fun p => ‖F p‖ₑ) μ.upperHalfSpaceMeasure) (k : ℤ) :
    ∫⁻ p in tent (μ.enlargedLevel F k) \ tent (μ.enlargedLevel F (k + 1)),
        ‖F p‖ₑ ^ 2 ∂μ.upperHalfSpaceMeasure ≤
      8 * ((2 : ℝ≥0∞) ^ k) ^ 2 * μ (μ.enlargedLevel F k) := by
  have : SecondCountableTopology X := secondCountableTopology_of_measure_ball_ne_top hfin
  have h1 := setLIntegral_enorm_sq_le_mul_setLIntegral_areaFunctional_sq hfin hF
    ((measurableSet_tent (μ.enlargedLevel F k)).diff
      (measurableSet_tent (μ.enlargedLevel F (k + 1))))
    (E' := μ.enlargedLevel F k \ μ.areaFunctionalLevel F (k + 1)) (c := 2) fun p hp _ => by
      rw [← inter_sdiff_assoc, inter_eq_left.2 (mem_tent.1 hp.1).2]
      have hp2 : 0 < p.2 := (mem_tent.1 hp.1).1
      obtain ⟨x, hxball, hxnot⟩ := not_subset.1 fun hs => hp.2 (mem_tent.2 ⟨hp2, hs⟩)
      exact (measurableSet_lt measurable_const (measurable_areaFunctional hF)).nullMeasurableSet
        |>.measure_ball_le_two_mul_measure_sdiff_of_uncenteredMaximalFunction_indicator_le_half
          (G := ℝ) (y := p.1) (r := p.2) (hfin _ _) hxball (not_lt.1 hxnot)
  have h2 : ∫⁻ x in μ.enlargedLevel F k \ μ.areaFunctionalLevel F (k + 1),
      μ.areaFunctional F x ^ 2 ∂μ ≤
      ((2 : ℝ≥0∞) ^ (k + 1)) ^ 2 * μ (μ.enlargedLevel F k) :=
    (setLIntegral_mono measurable_const fun x hx =>
      pow_le_pow_left₀ zero_le (not_lt.1 hx.2) 2).trans <| by
        rw [setLIntegral_const]; gcongr; exact sdiff_subset
  calc ∫⁻ p in tent (μ.enlargedLevel F k) \ tent (μ.enlargedLevel F (k + 1)),
        ‖F p‖ₑ ^ 2 ∂μ.upperHalfSpaceMeasure
      ≤ 2 * ∫⁻ x in μ.enlargedLevel F k \ μ.areaFunctionalLevel F (k + 1),
          μ.areaFunctional F x ^ 2 ∂μ := h1
    _ ≤ 2 * (((2 : ℝ≥0∞) ^ (k + 1)) ^ 2 * μ (μ.enlargedLevel F k)) := by gcongr
    _ = 8 * ((2 : ℝ≥0∞) ^ k) ^ 2 * μ (μ.enlargedLevel F k) := by
      rw [ENNReal.zpow_add (by norm_num) (by norm_num) k 1, zpow_one, mul_pow]; ring

end MeasureTheory.Measure

namespace TauCeti.IsDoubling

open MeasureTheory Metric Set MeasureTheory.Measure
open scoped ENNReal NNReal

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} {D : ℝ≥0} [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
  {E₁ E₂ : Type*} [ENorm E₁] [ENorm E₂]

/-- **A stopping-time layer of the duality pairing.** Let `μ` be a locally finite doubling measure
with constant `D`, positive on nonempty open sets, on a space whose open sets are measurable. If
`‖F ·‖ₑ` and `‖G ·‖ₑ` are a.e. measurable for `dμ dt / t`, then on the layer
`T(Ωₖ) \ T(Ωₖ₊₁)` between the tents over the enlarged levels `Ωⱼ = enlargedLevel μ F j`,
`∫⁻ ‖F p‖ₑ * ‖G p‖ₑ dμ dt / t ≤ 4 * D * ‖ν_G‖_C^(1/2) * (2ᵏ * μ Ωₖ)`,
where `ν_G` is `dμ dt / t` with density `‖G ·‖ₑ²`. -/
theorem setLIntegral_enorm_mul_tent_diff_le (hD : IsDoubling μ D) {F : X × ℝ → E₁}
    {G : X × ℝ → E₂} (hF : AEMeasurable (fun p => ‖F p‖ₑ) μ.upperHalfSpaceMeasure)
    (hG : AEMeasurable (fun p => ‖G p‖ₑ) μ.upperHalfSpaceMeasure) (k : ℤ) :
    ∫⁻ p in tent (μ.enlargedLevel F k) \ tent (μ.enlargedLevel F (k + 1)),
        ‖F p‖ₑ * ‖G p‖ₑ ∂μ.upperHalfSpaceMeasure ≤
      4 * (D : ℝ≥0∞) *
        ((μ.upperHalfSpaceMeasure.withDensity fun p => ‖G p‖ₑ ^ 2).carlesonNorm μ)
        ^ (1 / 2 : ℝ) * ((2 : ℝ≥0∞) ^ k * μ (μ.enlargedLevel F k)) := by
  set R := tent (μ.enlargedLevel F k) \ tent (μ.enlargedLevel F (k + 1))
  set νG := μ.upperHalfSpaceMeasure.withDensity fun p => ‖G p‖ₑ ^ 2
  have hG_R : ∫⁻ p in R, ‖G p‖ₑ ^ 2 ∂μ.upperHalfSpaceMeasure ≤
      (D : ℝ≥0∞) ^ 2 * νG.carlesonNorm μ * μ (μ.enlargedLevel F k) := by
    rw [← withDensity_apply _ ((measurableSet_tent _).diff (measurableSet_tent _))]
    exact (measure_mono sdiff_subset).trans (hD.measure_tent_le_carlesonNorm_mul _ _)
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.upperHalfSpaceMeasure.restrict R)
    Real.HolderConjugate.two_two hF.restrict hG.restrict
  simp only [Pi.mul_apply, ENNReal.rpow_two] at hcs
  have hsq : ∀ a : ℝ≥0∞, (a ^ 2) ^ (1 / 2 : ℝ) = a := fun a =>
    by rw [one_div]; exact ENNReal.pow_rpow_inv_natCast two_ne_zero a
  calc ∫⁻ p in R, ‖F p‖ₑ * ‖G p‖ₑ ∂μ.upperHalfSpaceMeasure
      ≤ (∫⁻ p in R, ‖F p‖ₑ ^ 2 ∂μ.upperHalfSpaceMeasure) ^ (1 / 2 : ℝ) *
          (∫⁻ p in R, ‖G p‖ₑ ^ 2 ∂μ.upperHalfSpaceMeasure) ^ (1 / 2 : ℝ) := hcs
    _ ≤ (8 * ((2 : ℝ≥0∞) ^ k) ^ 2 * μ (μ.enlargedLevel F k)) ^ (1 / 2 : ℝ) *
          ((D : ℝ≥0∞) ^ 2 * νG.carlesonNorm μ * μ (μ.enlargedLevel F k)) ^ (1 / 2 : ℝ) := by
        gcongr
        · exact setLIntegral_enorm_sq_tent_diff_le hD.measure_ball_ne_top hF k
        · exact hG_R
    _ = (8 : ℝ≥0∞) ^ (1 / 2 : ℝ) * (D : ℝ≥0∞) * νG.carlesonNorm μ ^ (1 / 2 : ℝ) *
          ((2 : ℝ≥0∞) ^ k * μ (μ.enlargedLevel F k)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _
          (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hsq, hsq, hsq,
          ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2), ← pow_two, hsq]
        ring
    _ ≤ 4 * (D : ℝ≥0∞) * νG.carlesonNorm μ ^ (1 / 2 : ℝ) *
          ((2 : ℝ≥0∞) ^ k * μ (μ.enlargedLevel F k)) := by
        gcongr
        calc (8 : ℝ≥0∞) ^ (1 / 2 : ℝ)
            ≤ ((4 : ℝ≥0∞) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by gcongr; norm_num
          _ = 4 := by rw [← ENNReal.rpow_mul]; norm_num

end TauCeti.IsDoubling
