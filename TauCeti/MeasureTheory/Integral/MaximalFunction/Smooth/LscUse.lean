/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.MaximalFunction.Smooth.LowerSemicontinuous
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
  lintegral_smoothMaximalFunction_le_liminf (M := SchwartzMap.seminorm ℝ 0 0 φ)
    φ.continuous.aestronglyMeasurable
    (.of_forall fun y ↦ by simpa using SchwartzMap.norm_le_seminorm ℝ φ y)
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
  have h := lowerSemicontinuous_smoothMaximalFunction (μ := (volume : Measure E))
    (M := SchwartzMap.seminorm ℝ 0 0 φ) φ.continuous.aestronglyMeasurable
    (.of_forall fun y ↦ by simpa using SchwartzMap.norm_le_seminorm ℝ φ y) hf
  exact ⟨h.isOpen_preimage a, h.measurable⟩

end TauCeti
