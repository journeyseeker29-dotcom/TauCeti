/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.MaximalFunction.Smooth.LowerSemicontinuous
public import TauCeti.Analysis.Convolution.Convergence
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-! # Use test (throwaway) -/

public section

open MeasureTheory Filter
open scoped ENNReal Topology SchwartzMap

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- The roadmap step for a Schwartz kernel and a sequence in `L¹`. -/
theorem useTest_schwartz (φ : 𝓢(E, ℂ)) {f : ℕ → E → ℂ} {g : E → ℂ} (hf : ∀ k, Integrable (f k))
    (hg : Integrable g) (hfg : Tendsto (fun k ↦ ∫⁻ y, ‖f k y - g y‖ₑ) atTop (𝓝 0)) :
    ∫⁻ x, smoothMaximalFunction volume φ g x ≤
      liminf (fun k ↦ ∫⁻ x, smoothMaximalFunction volume φ (f k) x) atTop :=
  (φ.memLp_top _).lintegral_smoothMaximalFunction_le_liminf
    (.of_forall fun k ↦ (hf k).aestronglyMeasurable) hg hfg

/-- Balls `{f | ‖M_φ f‖₁ ≤ C}` are closed under `L¹` limits. -/
theorem useTest_closed (φ : 𝓢(E, ℂ)) {f : ℕ → E → ℂ} {g : E → ℂ} (hf : ∀ k, Integrable (f k))
    (hg : Integrable g) (hfg : Tendsto (fun k ↦ ∫⁻ y, ‖f k y - g y‖ₑ) atTop (𝓝 0)) {C : ℝ≥0∞}
    (hC : ∀ k, ∫⁻ x, smoothMaximalFunction volume φ (f k) x ≤ C) :
    ∫⁻ x, smoothMaximalFunction volume φ g x ≤ C :=
  (useTest_schwartz φ hf hg hfg).trans
    ((liminf_le_liminf (.of_forall hC)).trans_eq (liminf_const C))

/-- Measurability, the form the atomic decomposition needs. -/
theorem useTest_measurable (φ : 𝓢(E, ℂ)) {f : E → ℂ} (hf : Integrable f) (a : ℝ≥0∞) :
    IsOpen {x | a < smoothMaximalFunction volume φ f x} ∧
      Measurable (smoothMaximalFunction volume φ f) := by
  have h := (φ.memLp_top (volume : Measure E)).lowerSemicontinuous_smoothMaximalFunction hf
  exact ⟨h.isOpen_preimage a, h.measurable⟩

/-- The general continuity lemma on the line, for the indicator of a measurable set. -/
theorem useTest_continuous {s : Set ℝ} (hs : MeasurableSet s) {f : ℝ → ℂ} (hf : Integrable f) :
    Continuous fun x ↦ ∫ t, s.indicator (fun _ ↦ (1 : ℝ)) t • f (x - t) :=
  continuous_convolution_right_of_integrable (M := 1) (ContinuousLinearMap.lsmul ℝ ℝ)
    (stronglyMeasurable_const.indicator hs).aestronglyMeasurable
    (.of_forall fun t ↦ by by_cases h : t ∈ s <;> simp [h]) hf

end TauCeti
