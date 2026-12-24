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
import TauCeti.MeasureTheory.Function.EssSup.Basic
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# The Carleson functional and the tent space `T^∞₂`

For `F : X × ℝ → E` and a measure `μ` on the pseudometric space `X`, the **Carleson functional**
`C(F)(x)` is the supremum, over the balls `B` containing `x`, of
`((μ.squareFunctionMeasure F) (S(B)) / μ B) ^ (1 / 2)`: the square root of the integral of `‖F‖ₑ²`
over the Carleson box `S(B)` against `dμ dt / t`, normalized by `μ B`. The tent space `T^∞₂`
consists of the `F` for which `‖F ·‖ₑ` is a.e. measurable for `dμ dt / t` and `‖F‖ₑ² dμ dt / t` is a
Carleson measure with respect to `μ`; it is the dual of `T¹₂` (Coifman–Meyer–Stein). Membership is
stated through the pointwise supremum `⨆ x, C(F)(x)`, which agrees with `C(F) ∈ L^∞(μ)` when
nonempty
open sets have positive measure, since `C(F)` is lower semicontinuous. Division is in `ℝ≥0∞`: a ball
with `μ B = 0` under a box with mass gives `∞`, and heights `t ≤ 0` are ignored.

## Main results
* `lowerSemicontinuous_carlesonFunctional`, `measurable_carlesonFunctional`: `C(F)` is lower
  semicontinuous, hence measurable.
* `iSup_carlesonFunctional_eq_carlesonNorm_rpow`: `⨆ x, C(F)(x)` is the square root of the
  Carleson norm of `μ.squareFunctionMeasure F`.
* `memTentInfty_iff_iSup_carlesonFunctional_lt_top`: `F` belongs to `T^∞₂` exactly when `‖F ·‖ₑ`
  is a.e. measurable for `dμ dt / t` and `C(F)` is bounded.

## References
* R. R. Coifman, Y. Meyer, E. M. Stein, *Some new function spaces and their applications to
  harmonic analysis*, J. Funct. Anal. **62** (1985), 304–335.
* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton University Press, 1993, Chapter II, §2.5.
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
/-- Unfolding lemma for `MeasureTheory.Measure.carlesonFunctional`. -/
theorem carlesonFunctional_def (μ : Measure X) (F : X × ℝ → E) (x : X) :
    μ.carlesonFunctional F x = ⨆ (c : X) (r : ℝ) (_ : x ∈ ball c r),
      (μ.squareFunctionMeasure F (carlesonBox c r) / μ (ball c r)) ^ (1 / 2 : ℝ) :=
  (rfl)
/-- Characterization of upper bounds for the Carleson functional. -/
theorem carlesonFunctional_le_iff {μ : Measure X} {F : X × ℝ → E} {x : X} {a : ℝ≥0∞} :
    μ.carlesonFunctional F x ≤ a ↔ ∀ (c : X) (r : ℝ), x ∈ ball c r →
      (μ.squareFunctionMeasure F (carlesonBox c r) / μ (ball c r)) ^ (1 / 2 : ℝ) ≤ a := by
  simp [carlesonFunctional_def]
/-- The square root of the ratio of a ball `B(c, r)` containing `x` is at most `C(F)(x)`. -/
theorem squareFunctionMeasure_carlesonBox_div_rpow_le_carlesonFunctional (μ : Measure X)
    (F : X × ℝ → E) {c x : X} {r : ℝ} (hx : x ∈ ball c r) :
    (μ.squareFunctionMeasure F (carlesonBox c r) / μ (ball c r)) ^ (1 / 2 : ℝ) ≤
      μ.carlesonFunctional F x :=
  le_iSup_of_le c <| le_iSup₂_of_le r hx le_rfl
/-- The Carleson functional of the zero function is zero. -/
@[simp]
theorem carlesonFunctional_zero {E' : Type*} [TopologicalSpace E'] [ESeminormedAddMonoid E']
    (μ : Measure X) (x : X) : μ.carlesonFunctional (0 : X × ℝ → E') x = 0 := by
  simp [carlesonFunctional]
/-- The Carleson functional is monotone under a.e. bounds of the extended norms. -/
theorem carlesonFunctional_mono {E' : Type*} [ENorm E'] (μ : Measure X) {F : X × ℝ → E}
    {G : X × ℝ → E'} (h : (fun p => ‖F p‖ₑ) ≤ᵐ[μ.upperHalfSpaceMeasure] fun p => ‖G p‖ₑ)
    (x : X) : μ.carlesonFunctional F x ≤ μ.carlesonFunctional G x := by
  refine iSup_mono fun c => iSup_mono fun r => iSup_mono fun _ => ?_
  gcongr
  exact squareFunctionMeasure_mono μ h
/-- The Carleson functional is lower semicontinuous for every `F`. -/
theorem lowerSemicontinuous_carlesonFunctional (μ : Measure X) (F : X × ℝ → E) :
    LowerSemicontinuous (μ.carlesonFunctional F) := by
  have hEq : μ.carlesonFunctional F = fun x => ⨆ (c : X) (r : ℝ),
      (ball c r).indicator (fun _ =>
        (μ.squareFunctionMeasure F (carlesonBox c r) / μ (ball c r)) ^ (1 / 2 : ℝ)) x := by
    classical
    funext x; simp only [carlesonFunctional, iSup_eq_if, Set.indicator_apply, bot_eq_zero]
  rw [hEq]
  exact lowerSemicontinuous_iSup fun c => lowerSemicontinuous_iSup fun r =>
    isOpen_ball.lowerSemicontinuous_indicator zero_le
/-- The Carleson functional is Borel measurable for every `F`. -/
@[fun_prop]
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
  · rw [one_div, ENNReal.rpow_inv_le_iff two_pos]
    refine carlesonNorm_le_iff.2 fun c r => ?_
    rcases le_or_gt r 0 with hr | hr
    · simp [carlesonBox_eq_empty_of_nonpos hr]
    · have hle := (squareFunctionMeasure_carlesonBox_div_rpow_le_carlesonFunctional μ F
        (mem_ball_self hr : c ∈ ball c r)).trans (le_iSup (fun x => μ.carlesonFunctional F x) c)
      rw [one_div] at hle
      exact (ENNReal.rpow_inv_le_iff two_pos).1 hle
/-- Membership in the tent space `T^∞₂`: `‖F ·‖ₑ` is a.e. measurable for `dμ dt / t` and
`‖F‖ₑ² dμ dt / t` is a Carleson measure with respect to `μ`. -/
def MemTentInfty (μ : Measure X) (F : X × ℝ → E) : Prop :=
  AEMeasurable (fun p => ‖F p‖ₑ) μ.upperHalfSpaceMeasure ∧
    (μ.squareFunctionMeasure F).IsCarlesonMeasure μ
/-- The zero function belongs to `T^∞₂`. -/
@[simp]
theorem memTentInfty_zero {E' : Type*} [TopologicalSpace E'] [ESeminormedAddMonoid E']
    (μ : Measure X) : μ.MemTentInfty (0 : X × ℝ → E') :=
  ⟨by simp, by rw [squareFunctionMeasure_zero]; exact isCarlesonMeasure_zero μ⟩
/-- `T^∞₂` is closed under a.e. domination of extended norms, given a.e. measurability. -/
theorem MemTentInfty.mono {E' : Type*} [ENorm E'] {μ : Measure X} {F : X × ℝ → E} {G : X × ℝ → E'}
    (hG : μ.MemTentInfty G) (hF : AEMeasurable (fun p => ‖F p‖ₑ) μ.upperHalfSpaceMeasure)
    (h : (fun p => ‖F p‖ₑ) ≤ᵐ[μ.upperHalfSpaceMeasure] fun p => ‖G p‖ₑ) : μ.MemTentInfty F :=
  ⟨hF, hG.2.mono (squareFunctionMeasure_mono μ h)⟩
/-- Unfolding lemma for `MeasureTheory.Measure.MemTentInfty`. -/
theorem memTentInfty_iff {μ : Measure X} {F : X × ℝ → E} :
    μ.MemTentInfty F ↔ AEMeasurable (fun p => ‖F p‖ₑ) μ.upperHalfSpaceMeasure ∧
      (μ.squareFunctionMeasure F).IsCarlesonMeasure μ := Iff.rfl
/-- `F` belongs to `T^∞₂` exactly when `‖F ·‖ₑ` is a.e. measurable for `dμ dt / t` and the
Carleson functional `C(F)` is bounded. -/
theorem memTentInfty_iff_iSup_carlesonFunctional_lt_top {μ : Measure X} {F : X × ℝ → E} :
    μ.MemTentInfty F ↔ AEMeasurable (fun p => ‖F p‖ₑ) μ.upperHalfSpaceMeasure ∧
      (⨆ x, μ.carlesonFunctional F x) < ∞ := by
  rw [memTentInfty_iff, isCarlesonMeasure_iff, iSup_carlesonFunctional_eq_carlesonNorm_rpow]
  exact and_congr_right fun _ => (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).symm
/-- When nonempty open sets have positive measure, the essential supremum of `C(F)` is its
pointwise supremum. -/
theorem essSup_carlesonFunctional_eq_iSup (μ : Measure X) [μ.IsOpenPosMeasure]
    (F : X × ℝ → E) :
    essSup (μ.carlesonFunctional F) μ = ⨆ x, μ.carlesonFunctional F x := by
  rw [TauCeti.essSup_eq_iSup_support _ (lowerSemicontinuous_carlesonFunctional μ F)
    (by rw [Measure.support_eq_univ]; exact Filter.univ_mem), support_eq_univ, iSup_univ]
/-- When nonempty open sets have positive measure, `F` belongs to `T^∞₂` exactly when `‖F ·‖ₑ` is
a.e. measurable for `dμ dt / t` and `C(F)` is essentially bounded. -/
theorem memTentInfty_iff_eLpNormEssSup_carlesonFunctional_lt_top (μ : Measure X)
    [μ.IsOpenPosMeasure] {F : X × ℝ → E} : μ.MemTentInfty F ↔
      AEMeasurable (fun p => ‖F p‖ₑ) μ.upperHalfSpaceMeasure ∧
        eLpNormEssSup (μ.carlesonFunctional F) μ < ∞ := by
  rw [memTentInfty_iff_iSup_carlesonFunctional_lt_top, eLpNormEssSup_eq_essSup_eNorm,
    ← essSup_carlesonFunctional_eq_iSup]
  simp only [eNorm_eq_self]
end MeasureTheory.Measure
