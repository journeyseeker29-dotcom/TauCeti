/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Carleson.AreaIntegral

/-!
# The area functional of a tent space

The **area functional** of `F : X × ℝ → E` is the square root of the integral of
`‖F p‖ₑ² / μ (B(p.1, p.2))` over the cone `Γ(x)` of aperture one
(`TauCeti.Carleson.coneAt`), with respect to `μ.upperHalfSpaceMeasure`.

## Main results

In the namespace `MeasureTheory.Measure`:

* `areaFunctional`: the area functional `A(F)`.
* `measurable_areaFunctional`: `A(F)` is measurable when `‖F ·‖ₑ` is a.e. measurable for
  `dμ dt / t`, if `X` is second countable with measurable open sets and `μ` is s-finite.

## References

* R. R. Coifman, Y. Meyer, E. M. Stein, *Some new function spaces and their applications to
  harmonic analysis*, J. Funct. Anal. **62** (1985), 304–335.
-/

public section

open MeasureTheory Metric Set TauCeti.Carleson
open scoped ENNReal

namespace MeasureTheory.Measure

variable {X E : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [ENorm E] {μ : Measure X}

/-- The **area functional** `A(F)(x)`: the square root of the integral of
`‖F p‖ₑ² / μ (B(p.1, p.2))` over the cone of aperture one with vertex `x`, with respect to
`μ.upperHalfSpaceMeasure`. -/
noncomputable def areaFunctional (μ : Measure X) (F : X × ℝ → E) (x : X) : ℝ≥0∞ :=
  (∫⁻ p in coneAt 1 x, ‖F p‖ₑ ^ 2 / μ (ball p.1 p.2) ∂μ.upperHalfSpaceMeasure) ^
    (1 / 2 : ℝ)

/-- The square of the area functional is the integral of `‖F p‖ₑ² / μ (B(p.1, p.2))` over the cone
of aperture one with vertex `x`, with respect to `μ.upperHalfSpaceMeasure`. -/
theorem areaFunctional_sq (μ : Measure X) (F : X × ℝ → E) (x : X) :
    μ.areaFunctional F x ^ 2 =
      ∫⁻ p in coneAt 1 x, ‖F p‖ₑ ^ 2 / μ (ball p.1 p.2) ∂μ.upperHalfSpaceMeasure := by
  rw [areaFunctional, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

variable [OpensMeasurableSpace X] [SecondCountableTopology X]

omit [SecondCountableTopology X] in
private theorem areaFunctional_sq_eq_lintegral_indicator
    {F : X × ℝ → E} {g : X × ℝ → ℝ≥0∞}
    (hFg : (fun p => ‖F p‖ₑ) =ᵐ[μ.upperHalfSpaceMeasure] g) (x : X) :
    μ.areaFunctional F x ^ 2 =
      ∫⁻ p, {q : X × (X × ℝ) | q.2 ∈ coneAt 1 q.1}.indicator
        (fun q => g q.2 ^ 2 / μ (ball q.2.1 q.2.2)) (x, p) ∂μ.upperHalfSpaceMeasure := by
  rw [areaFunctional_sq, ← lintegral_indicator (measurableSet_coneAt 1 x)]
  refine lintegral_congr_ae ?_
  filter_upwards [hFg] with p hp
  have hmem : (x, p) ∈ {q : X × (X × ℝ) | q.2 ∈ coneAt 1 q.1} ↔ p ∈ coneAt 1 x :=
    Iff.rfl
  by_cases hxp : p ∈ coneAt 1 x
  · rw [indicator_of_mem hxp, indicator_of_mem (hmem.2 hxp), hp]
  · rw [indicator_of_notMem hxp, indicator_of_notMem (hmem.not.2 hxp)]

/-- **Measurability of the area functional.** If `X` is second countable with measurable open sets,
`μ` is s-finite and `‖F ·‖ₑ` is a.e. measurable for `dμ dt / t`, then `A(F)` is
measurable. -/
theorem measurable_areaFunctional [SFinite μ] {F : X × ℝ → E}
    (hF : AEMeasurable (fun p => ‖F p‖ₑ) μ.upperHalfSpaceMeasure) :
    Measurable (μ.areaFunctional F) := by
  obtain ⟨g, hg, hFg⟩ := hF
  have hS : MeasurableSet {q : X × (X × ℝ) | q.2 ∈ coneAt 1 q.1} :=
    measurableSet_setOf_mem_coneAt measurable_dist 1
  have hK : Measurable ({q : X × (X × ℝ) | q.2 ∈ coneAt 1 q.1}.indicator
      (fun q => g q.2 ^ 2 / μ (ball q.2.1 q.2.2))) := by
    have hrad : (fun q : X × (X × ℝ) => g q.2 ^ 2 / μ (ball q.2.1 q.2.2)) =
        ((fun x => (g ∘ Prod.snd) x ^ 2) / (fun p => μ (ball p.1 (1 * p.2))) ∘ Prod.snd) := by
      funext q
      simp [one_mul]
    rw [hrad]
    exact (((hg.comp measurable_snd).pow_const 2).div
      ((measurable_measure_ball_mul (μ := μ) 1).comp measurable_snd)).indicator hS
  have hEq : μ.areaFunctional F = fun x =>
      (∫⁻ p, {q : X × (X × ℝ) | q.2 ∈ coneAt 1 q.1}.indicator
        (fun q => g q.2 ^ 2 / μ (ball q.2.1 q.2.2)) (x, p) ∂μ.upperHalfSpaceMeasure) ^
          (1 / 2 : ℝ) := by
    ext x
    simp only [areaFunctional]
    rw [← areaFunctional_sq_eq_lintegral_indicator hFg x, areaFunctional_sq]
  rw [hEq]
  exact hK.lintegral_prod_right'.pow_const _
end MeasureTheory.Measure
