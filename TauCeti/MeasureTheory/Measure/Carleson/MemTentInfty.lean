/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Carleson.CarlesonFunctional

/-!
# The tent space `T^∞₂`

Membership in the tent space `T^∞₂`, `MeasureTheory.Measure.MemTentInfty`, its characterizations
through the Carleson functional, and its basic API.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory.Measure

variable {X E : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [ENorm E]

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

/-- Unfolding lemma for `MeasureTheory.Measure.MemTentInfty`. -/
theorem memTentInfty_iff {μ : Measure X} {F : X × ℝ → E} :
    μ.MemTentInfty F ↔ AEMeasurable (fun p => ‖F p‖ₑ) μ.upperHalfSpaceMeasure ∧
      (μ.squareFunctionMeasure F).IsCarlesonMeasure μ := Iff.rfl

/-- A member of `T^∞₂` has a.e. measurable extended norm for `dμ dt / t`. -/
theorem MemTentInfty.aemeasurable_eNorm {μ : Measure X} {F : X × ℝ → E} (h : μ.MemTentInfty F) :
    AEMeasurable (fun p => ‖F p‖ₑ) μ.upperHalfSpaceMeasure :=
  (memTentInfty_iff.1 h).1

/-- For a member of `T^∞₂`, the square-function measure `‖F‖ₑ² dμ dt / t` is a Carleson measure
with respect to `μ`. -/
theorem MemTentInfty.isCarlesonMeasure {μ : Measure X} {F : X × ℝ → E} (h : μ.MemTentInfty F) :
    (μ.squareFunctionMeasure F).IsCarlesonMeasure μ :=
  (memTentInfty_iff.1 h).2

/-- `F` belongs to `T^∞₂` exactly when `‖F ·‖ₑ` is a.e. measurable for `dμ dt / t` and the
Carleson functional `C(F)` is bounded. -/
theorem memTentInfty_iff_iSup_carlesonFunctional_lt_top {μ : Measure X} {F : X × ℝ → E} :
    μ.MemTentInfty F ↔ AEMeasurable (fun p => ‖F p‖ₑ) μ.upperHalfSpaceMeasure ∧
      (⨆ x, μ.carlesonFunctional F x) < ∞ := by
  rw [memTentInfty_iff, isCarlesonMeasure_iff, iSup_carlesonFunctional_eq_carlesonNorm_rpow]
  exact and_congr_right fun _ => (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).symm

/-- A member of `T^∞₂` has bounded Carleson functional. -/
theorem MemTentInfty.iSup_carlesonFunctional_lt_top {μ : Measure X} {F : X × ℝ → E}
    (h : μ.MemTentInfty F) : (⨆ x, μ.carlesonFunctional F x) < ∞ :=
  ((memTentInfty_iff_iSup_carlesonFunctional_lt_top).1 h).2

/-- `T^∞₂` is closed under a.e. domination of extended norms, given a.e. measurability. -/
theorem MemTentInfty.mono {E' : Type*} [ENorm E'] {μ : Measure X} {F : X × ℝ → E} {G : X × ℝ → E'}
    (hG : μ.MemTentInfty G) (hF : AEMeasurable (fun p => ‖F p‖ₑ) μ.upperHalfSpaceMeasure)
    (h : (fun p => ‖F p‖ₑ) ≤ᵐ[μ.upperHalfSpaceMeasure] fun p => ‖G p‖ₑ) : μ.MemTentInfty F :=
  memTentInfty_iff.2 ⟨hF, hG.isCarlesonMeasure.mono (squareFunctionMeasure_mono μ h)⟩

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
