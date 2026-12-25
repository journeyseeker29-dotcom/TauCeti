/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Carleson.Area.Functional
public import TauCeti.MeasureTheory.Measure.Carleson.Tent
import TauCeti.MeasureTheory.Function.LpSeminorm.Support

/-!
# The area functional of a function supported in a tent

Let `F` be a function on `X × ℝ` that vanishes almost everywhere outside the tent `T(O)` over a set
`O ⊆ X`, and let `α ≤ 1`. A cone `Γ_α(x)` with vertex `x ∉ O` does not meet `T(O)`, so the area
functional `A_α(F)` vanishes outside `O`. Hölder's inequality on `O` and the identity
`‖A_α(F)‖_{L²(μ)} = ‖F‖_{L²(dμ dt / t)}` then bound the `L^p` norm of `A_α(F)` for `p ≤ 2`.

## Main results

* `MeasureTheory.Measure.areaFunctional_eq_zero_of_notMem`: if `‖F ·‖ₑ` vanishes a.e. outside
  `T(O)` and `α ≤ 1`, then `A_α(F)` vanishes outside `O`.
* `MeasureTheory.Measure.eLpNorm_areaFunctional_le_mul_measure_rpow`: for `p ≤ 2`, the `L^p` norm
  of `A_α(F)` is at most `(∫ ‖F‖ₑ² dμ dt / t)^(1/2) * μ(O)^(1/p - 1/2)`.
* `MeasureTheory.Measure.lintegral_areaFunctional_le_mul_measure_rpow`: the case `p = 1`.
* `TauCeti.IsDoubling.lintegral_areaFunctional_le_of_carlesonBox`: for a doubling measure with
  constant `D`, the bound `D^(1/2) * (∫ ‖F‖ₑ² dμ dt / t)^(1/2) * μ(B(c, r))^(1/2)` for the integral
  of `A_α(F)`, if `‖F ·‖ₑ` vanishes a.e. outside the Carleson box over `B(c, r)`.

## References

* R. R. Coifman, Y. Meyer, E. M. Stein, *Some new function spaces and their applications to
  harmonic analysis*, J. Funct. Anal. **62** (1985), 304–335.
-/

public section

open MeasureTheory Metric Set TauCeti.Carleson
open scoped ENNReal NNReal

variable {X E : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [ENorm E] {μ : Measure X} {α : ℝ}
  {F : X × ℝ → E}

namespace MeasureTheory.Measure

/-- Let `α ≤ 1`, and let `‖F ·‖ₑ` vanish `μ.upperHalfSpaceMeasure`-almost everywhere outside the
tent over `O`. Then the area functional `A_α(F)` vanishes at every point outside `O`. Neither `F`
nor `O` nor the open subsets of `X` need to be measurable. -/
theorem areaFunctional_eq_zero_of_notMem (hα : α ≤ 1) {O : Set X}
    (hF : ∀ᵐ p ∂μ.upperHalfSpaceMeasure, p ∉ tent O → ‖F p‖ₑ = 0) {x : X} (hx : x ∉ O) :
    μ.areaFunctional α F x = 0 := by
  -- The cone need not be measurable, so the integrand is replaced by a measurable minorant `g`.
  obtain ⟨g, hg, hgF, hint⟩ := exists_measurable_le_lintegral_eq
    (μ.upperHalfSpaceMeasure.restrict (coneAt α x))
    fun p => ‖F p‖ₑ ^ 2 / μ (ball p.1 (α * p.2))
  have hg0 : ∀ᵐ p ∂μ.upperHalfSpaceMeasure.restrict (coneAt α x), g p = 0 := by
    refine (ae_restrict_iff (measurableSet_eq_fun hg measurable_const)).2
      (hF.mono fun p hp hpx => ?_)
    have hpO : p ∉ tent O := fun h => hx <| (mem_tent.1 h).2 <| ball_subset_ball
      (mul_le_of_le_one_left (mem_tent.1 h).1.le hα) (mem_coneAt_iff_mem_ball.1 hpx)
    exact nonpos_iff_eq_zero.1 ((hgF p).trans_eq (by simp [hp hpO]))
  rw [areaFunctional_def, hint, lintegral_eq_zero_of_ae_eq_zero hg0,
    ENNReal.zero_rpow_of_pos (by norm_num)]

variable [OpensMeasurableSpace X] [SecondCountableTopology X]

/-- **The `L^p` norm of the area functional of a function supported in a tent.** Let `X` be second
countable with measurable open sets, let `μ` be finite on balls, and let `α ≤ 1`. If `‖F ·‖ₑ`
vanishes `μ.upperHalfSpaceMeasure`-almost everywhere outside the tent over `O`, then for `p ≤ 2` the
`L^p` norm of `A_α(F)` is at most `(∫ ‖F‖ₑ²)^(1/2) * μ(O)^(1/p - 1/2)`, where the integral is with
respect to `μ.upperHalfSpaceMeasure`. Neither `F` nor `O` needs to be measurable. -/
theorem eLpNorm_areaFunctional_le_mul_measure_rpow (hfin : ∀ (x : X) (r : ℝ), μ (ball x r) ≠ ∞)
    (hα : α ≤ 1) {O : Set X}
    (hF : ∀ᵐ p ∂μ.upperHalfSpaceMeasure, p ∉ tent O → ‖F p‖ₑ = 0) {p : ℝ≥0∞} (hp : p ≤ 2) :
    eLpNorm (μ.areaFunctional α F) p μ ≤
      (∫⁻ q, ‖F q‖ₑ ^ 2 ∂μ.upperHalfSpaceMeasure) ^ (1 / 2 : ℝ) *
        μ O ^ (1 / p.toReal - 1 / 2) := by
  rcases le_or_gt α 0 with hα0 | hα0
  · simp [areaFunctional_of_nonpos μ hα0 F]
  have : IsLocallyFiniteMeasure μ :=
    isLocallyFiniteMeasure_of_forall_measure_ball_ne_top one_pos fun x => hfin x 1
  have hA : AEStronglyMeasurable (μ.areaFunctional α F) μ :=
    (measurable_areaFunctional measurable_dist α F).aestronglyMeasurable
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_of_ae_compl_eq_zero hp hA
    (ae_of_all _ fun _ hx => areaFunctional_eq_zero_of_notMem hα hF hx)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hA] at h
  simpa only [eNorm_eq_self, ENNReal.toReal_ofNat, ENNReal.rpow_two,
    lintegral_areaFunctional_sq hfin hα0 F] using h

/-- **The integral of the area functional of a function supported in a tent.** Let `X` be second
countable with measurable open sets, let `μ` be finite on balls, and let `α ≤ 1`. If `‖F ·‖ₑ`
vanishes `μ.upperHalfSpaceMeasure`-almost everywhere outside the tent over `O`, then the integral of
`A_α(F)` is at most `(∫ ‖F‖ₑ²)^(1/2) * μ(O)^(1/2)`, where the integral of `‖F ·‖ₑ²` is with respect
to `μ.upperHalfSpaceMeasure`. Neither `F` nor `O` needs to be measurable. -/
theorem lintegral_areaFunctional_le_mul_measure_rpow (hfin : ∀ (x : X) (r : ℝ), μ (ball x r) ≠ ∞)
    (hα : α ≤ 1) {O : Set X}
    (hF : ∀ᵐ p ∂μ.upperHalfSpaceMeasure, p ∉ tent O → ‖F p‖ₑ = 0) :
    ∫⁻ x, μ.areaFunctional α F x ∂μ ≤
      (∫⁻ p, ‖F p‖ₑ ^ 2 ∂μ.upperHalfSpaceMeasure) ^ (1 / 2 : ℝ) * μ O ^ (1 / 2 : ℝ) := by
  have : IsLocallyFiniteMeasure μ :=
    isLocallyFiniteMeasure_of_forall_measure_ball_ne_top one_pos fun x => hfin x 1
  have h := eLpNorm_areaFunctional_le_mul_measure_rpow hfin hα hF one_le_two
  have hexp : 1 / (1 : ℝ≥0∞).toReal - 1 / 2 = 1 / 2 := by norm_num
  rw [eLpNorm_one_eq_lintegral_eNorm
    (measurable_areaFunctional measurable_dist α F).aestronglyMeasurable, hexp] at h
  simpa only [eNorm_eq_self] using h

end MeasureTheory.Measure

/-- **The integral of the area functional of a function supported in a Carleson box.** Let `X` be
second countable with measurable open sets, let `μ` be a locally finite doubling measure with
constant `D`, and let `α ≤ 1`. If `‖F ·‖ₑ` vanishes `μ.upperHalfSpaceMeasure`-almost everywhere
outside the Carleson box over `B(c, r)`, then the integral of `A_α(F)` is at most
`D^(1/2) * ((∫ ‖F‖ₑ²)^(1/2) * μ(B(c, r))^(1/2))`, where the integral of `‖F ·‖ₑ²` is with respect to
`μ.upperHalfSpaceMeasure`. The function `F` need not be measurable. -/
theorem TauCeti.IsDoubling.lintegral_areaFunctional_le_of_carlesonBox [OpensMeasurableSpace X]
    [SecondCountableTopology X] [IsLocallyFiniteMeasure μ] {D : ℝ≥0} (hD : IsDoubling μ D)
    (hα : α ≤ 1) {c : X} {r : ℝ}
    (hF : ∀ᵐ p ∂μ.upperHalfSpaceMeasure, p ∉ carlesonBox c r → ‖F p‖ₑ = 0) :
    ∫⁻ x, μ.areaFunctional α F x ∂μ ≤ (D : ℝ≥0∞) ^ (1 / 2 : ℝ) *
      ((∫⁻ p, ‖F p‖ₑ ^ 2 ∂μ.upperHalfSpaceMeasure) ^ (1 / 2 : ℝ) * μ (ball c r) ^ (1 / 2 : ℝ)) := by
  refine (Measure.lintegral_areaFunctional_le_mul_measure_rpow hD.measure_ball_ne_top hα
    (hF.mono fun p hp hpT => hp fun h => hpT (carlesonBox_subset_tent_ball c r h))).trans ?_
  rw [mul_left_comm, ← ENNReal.mul_rpow_of_nonneg (D : ℝ≥0∞) _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  gcongr
  exact hD.measure_ball_two_mul_le c r
