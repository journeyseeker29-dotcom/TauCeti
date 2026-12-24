/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Carleson.CarlesonFunctional

/-!
# Elimination lemmas for the tent space `T^∞₂`

Named projections of `MeasureTheory.Measure.MemTentInfty`: a member of `T^∞₂` has a.e. measurable
extended norm, its square-function measure is a Carleson measure, and its Carleson functional is
bounded.
-/

public section

open MeasureTheory

namespace MeasureTheory.Measure

variable {X E : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [ENorm E]

/-- A member of `T^∞₂` has a.e. measurable extended norm for `dμ dt / t`. -/
theorem MemTentInfty.aemeasurable {μ : Measure X} {F : X × ℝ → E} (h : μ.MemTentInfty F) :
    AEMeasurable (fun p => ‖F p‖ₑ) μ.upperHalfSpaceMeasure :=
  (memTentInfty_iff.1 h).1

/-- For a member of `T^∞₂`, the square-function measure `‖F‖ₑ² dμ dt / t` is a Carleson measure
with respect to `μ`. -/
theorem MemTentInfty.isCarlesonMeasure {μ : Measure X} {F : X × ℝ → E} (h : μ.MemTentInfty F) :
    (μ.squareFunctionMeasure F).IsCarlesonMeasure μ :=
  (memTentInfty_iff.1 h).2

/-- A member of `T^∞₂` has bounded Carleson functional. -/
theorem MemTentInfty.iSup_carlesonFunctional_lt_top {μ : Measure X} {F : X × ℝ → E}
    (h : μ.MemTentInfty F) : (⨆ x, μ.carlesonFunctional F x) < ∞ :=
  ((memTentInfty_iff_iSup_carlesonFunctional_lt_top).1 h).2

/-- `T^∞₂` is closed under a.e. domination of extended norms, given a.e. measurability. -/
theorem MemTentInfty.mono {E' : Type*} [ENorm E'] {μ : Measure X} {F : X × ℝ → E} {G : X × ℝ → E'}
    (hG : μ.MemTentInfty G) (hF : AEMeasurable (fun p => ‖F p‖ₑ) μ.upperHalfSpaceMeasure)
    (h : (fun p => ‖F p‖ₑ) ≤ᵐ[μ.upperHalfSpaceMeasure] fun p => ‖G p‖ₑ) : μ.MemTentInfty F :=
  ⟨hF, hG.isCarlesonMeasure.mono (squareFunctionMeasure_mono μ h)⟩

end MeasureTheory.Measure
