/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Carleson.Basic
public import TauCeti.MeasureTheory.Measure.Haar.MultHaar.UpperHalfSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Topology.Semicontinuity.Basic

/-!
# The Carleson functional of a tent space

For `F : X × ℝ → E` and a measure `μ` on the pseudometric space `X`, the **Carleson functional**
is the supremum, over the balls `B` containing `x`, of
`((μ.squareFunctionMeasure F) (S(B)) / μ B) ^ (1 / 2)`: the square root of the average of `‖F‖ₑ²`
over the Carleson box `S(B)` for the measure `dμ dt / t`.

## Main results

In the namespace `MeasureTheory.Measure`:

* `lowerSemicontinuous_carlesonFunctional`, `measurable_carlesonFunctional`: `C(F)` is lower
  semicontinuous, hence measurable.
* `iSup_carlesonFunctional_eq_carlesonNorm_rpow`: `⨆ x, C(F)(x)` is the square root of the
  Carleson norm of `μ.squareFunctionMeasure F`.

## References

* R. R. Coifman, Y. Meyer, E. M. Stein, *Some new function spaces and their applications to
  harmonic analysis*, J. Funct. Anal. **62** (1985), 304–335.
-/

public section

open MeasureTheory Metric Set TauCeti.Carleson
open scoped ENNReal

namespace MeasureTheory.Measure

variable {X E : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [ENorm E]

/-- The **Carleson functional** of `F : X × ℝ → E` at `x ∈ X`:
the supremum of `((μ.squareFunctionMeasure F) (S(B(c, r))) / μ (B(c, r))) ^ (1 / 2)` over the
balls `B(c, r)` containing `x`. -/
noncomputable def carlesonFunctional (μ : Measure X) (F : X × ℝ → E) (x : X) : ℝ≥0∞ :=
  ⨆ (c : X) (r : ℝ) (_ : x ∈ ball c r),
    (μ.squareFunctionMeasure F (carlesonBox c r) / μ (ball c r)) ^ (1 / 2 : ℝ)

/-- The square root of the ratio of a ball `B(c, r)` containing `x` is at most `C(F)(x)`. -/
theorem rpow_squareFunctionMeasure_carlesonBox_div_le_carlesonFunctional (μ : Measure X)
    (F : X × ℝ → E) {c x : X} {r : ℝ} (hx : x ∈ ball c r) :
    (μ.squareFunctionMeasure F (carlesonBox c r) / μ (ball c r)) ^ (1 / 2 : ℝ) ≤
      μ.carlesonFunctional F x :=
  le_iSup_of_le c <| le_iSup₂_of_le r hx le_rfl

/-- The Carleson functional of the zero function is zero. -/
@[simp]
theorem carlesonFunctional_zero {E' : Type*} [TopologicalSpace E'] [ESeminormedAddMonoid E']
    (μ : Measure X) (x : X) : μ.carlesonFunctional (0 : X × ℝ → E') x = 0 := by
  simp [carlesonFunctional]

/-- The Carleson functional is monotone under pointwise bounds of the extended norms. -/
theorem carlesonFunctional_mono {E' : Type*} [ENorm E'] (μ : Measure X) {F : X × ℝ → E}
    {G : X × ℝ → E'} (h : ∀ p, ‖F p‖ₑ ≤ ‖G p‖ₑ) (x : X) :
    μ.carlesonFunctional F x ≤ μ.carlesonFunctional G x := by
  refine iSup_mono fun c => iSup_mono fun r => iSup_mono fun _ => ?_
  gcongr
  exact squareFunctionMeasure_mono μ (ae_of_all _ h)

/-- The Carleson functional is lower semicontinuous for every `F`. -/
theorem lowerSemicontinuous_carlesonFunctional (μ : Measure X) (F : X × ℝ → E) :
    LowerSemicontinuous (μ.carlesonFunctional F) := by
  have hEq : μ.carlesonFunctional F = fun x => ⨆ (c : X) (r : ℝ),
      (ball c r).indicator (fun _ =>
        (μ.squareFunctionMeasure F (carlesonBox c r) / μ (ball c r)) ^ (1 / 2 : ℝ)) x := by
    funext x
    simp only [carlesonFunctional]
    refine iSup_congr fun c => iSup_congr fun r => ?_
    by_cases hx : x ∈ ball c r
    · rw [indicator_of_mem hx]
      exact le_antisymm (iSup_le fun _ => le_rfl) (le_iSup_of_le hx le_rfl)
    · rw [indicator_of_notMem hx]
      exact le_antisymm (iSup_le fun h => (hx h).elim) zero_le
  rw [hEq]
  exact lowerSemicontinuous_iSup fun c => lowerSemicontinuous_iSup fun r =>
    isOpen_ball.lowerSemicontinuous_indicator zero_le

/-- The Carleson functional is Borel measurable for every `F`. -/
theorem measurable_carlesonFunctional [OpensMeasurableSpace X] (μ : Measure X) (F : X × ℝ → E) :
    Measurable (μ.carlesonFunctional F) :=
  (lowerSemicontinuous_carlesonFunctional μ F).measurable

/-- **The supremum of the Carleson functional** is the square root of the Carleson norm of the
square-function measure `‖F‖ₑ² dμ dt / t`. -/
theorem iSup_carlesonFunctional_eq_carlesonNorm_rpow (μ : Measure X) (F : X × ℝ → E) :
    (⨆ x : X, μ.carlesonFunctional F x) =
      ((μ.squareFunctionMeasure F).carlesonNorm μ) ^ (1 / 2 : ℝ) := by
  refine le_antisymm (iSup_le fun x => ?_) ?_
  · refine iSup_le fun c => iSup_le fun r => iSup_le fun _ => ?_
    exact ENNReal.rpow_le_rpow
      (measure_carlesonBox_div_le_carlesonNorm (μ.squareFunctionMeasure F) μ c r) (by norm_num)
  · have hsq : (μ.squareFunctionMeasure F).carlesonNorm μ ≤
        (⨆ x : X, μ.carlesonFunctional F x) ^ (2 : ℝ) := by
      refine carlesonNorm_le_iff.2 fun c r => ?_
      rcases le_or_gt r 0 with hr | hr
      · simp [carlesonBox_eq_empty_of_nonpos hr]
      · have hle := (rpow_squareFunctionMeasure_carlesonBox_div_le_carlesonFunctional μ F
          (mem_ball_self hr : c ∈ ball c r)).trans
          (le_iSup (fun x => μ.carlesonFunctional F x) c)
        have hpow := ENNReal.rpow_le_rpow hle (by norm_num : (0 : ℝ) ≤ 2)
        rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
          ENNReal.rpow_one] at hpow
        simpa only [ENNReal.rpow_two, ENNReal.rpow_natCast] using hpow
    have hhalf := ENNReal.rpow_le_rpow hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rwa [← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one] at hhalf

/-- Membership in the tent space `T^∞₂`: `‖F ·‖ₑ` is a.e. measurable for `dμ dt / t` and
`‖F‖ₑ² dμ dt / t` is a Carleson measure with respect to `μ`. -/
def MemTentInfty (μ : Measure X) (F : X × ℝ → E) : Prop :=
  AEMeasurable (fun p => ‖F p‖ₑ) μ.upperHalfSpaceMeasure ∧
    (μ.squareFunctionMeasure F).IsCarlesonMeasure μ

/-- `F` belongs to `T^∞₂` exactly when `‖F ·‖ₑ` is a.e. measurable for `dμ dt / t` and the
Carleson functional `C(F)` is bounded. -/
theorem memTentInfty_iff_iSup_carlesonFunctional_lt_top {μ : Measure X} {F : X × ℝ → E} :
    μ.MemTentInfty F ↔ AEMeasurable (fun p => ‖F p‖ₑ) μ.upperHalfSpaceMeasure ∧
      (⨆ x, μ.carlesonFunctional F x) < ∞ := by
  rw [MemTentInfty, isCarlesonMeasure_iff, iSup_carlesonFunctional_eq_carlesonNorm_rpow]
  exact and_congr_right fun _ =>
    ⟨fun h => ENNReal.rpow_lt_top_of_nonneg (by norm_num) h.ne,
      fun h => (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).1 h⟩

end MeasureTheory.Measure
