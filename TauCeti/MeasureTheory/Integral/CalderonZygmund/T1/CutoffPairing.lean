/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.CalderonZygmund.T1.Basic

/-! Stub: the statement of t1-para-functional. -/

public section

open MeasureTheory Metric SchwartzMap
open scoped NNReal

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [SecondCountableTopology V]
  [MeasurableSpace V] [OpensMeasurableSpace V] {B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ}
  {K : V → V → ℂ} {μ : Measure V} {n δ r : ℝ} {C A : ℝ≥0} {x₀ : V} {η : 𝓢(V, ℂ)}

/-- Stub: proved in t1-para-functional. -/
theorem IsStandardKernel.exists_clm_apply_eq_pairingOne_of_support_subset
    (hK : IsStandardKernel K n C δ) (hB : Continuous (B η))
    (hμ : ∀ ρ, 0 < ρ → μ (closedBall x₀ ρ) ≤ A * ENNReal.ofReal (ρ ^ n))
    (hη : ∀ y ∈ ball x₀ (2 * r), η y = 1) :
    ∃ u : 𝓢(V, ℂ) →L[ℂ] ℂ,
      ∀ g : 𝓢(V, ℂ), Function.support g ⊆ ball x₀ r → u g = pairingOne B K μ x₀ η g := by
  sorry

end TauCeti
