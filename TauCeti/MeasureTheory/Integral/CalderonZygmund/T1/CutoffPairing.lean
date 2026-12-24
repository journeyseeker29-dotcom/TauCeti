/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.CalderonZygmund.T1.Basic

/-! Foundation stub. -/

set_option warningAsError false

public section

open Function (support support_subset_iff')
open MeasureTheory Metric SchwartzMap Set
open scoped NNReal

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [SecondCountableTopology V]
  [MeasurableSpace V] [OpensMeasurableSpace V] {B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ}
  {K : V → V → ℂ} {μ : Measure V} {n δ r : ℝ} {C A : ℝ≥0} {x₀ : V} {η : 𝓢(V, ℂ)}

/-- **The pairing with `T1` is continuous on functions that vanish outside a ball.** Let `K` be a
standard kernel on a second countable real normed space with measurable open sets, let `B η` be
continuous on the Schwartz space, let `μ (closedBall x₀ ρ) ≤ A ρⁿ` for all `ρ > 0`, and let `η` be
`1` on `ball x₀ (2 * r)`. Then there is a continuous linear functional on the Schwartz space that
is equal to `pairingOne B K μ x₀ η g` at every `g` with `support g ⊆ ball x₀ r`. -/
theorem IsStandardKernel.exists_clm_apply_eq_pairingOne_of_support_subset
    (hK : IsStandardKernel K n C δ) (hB : Continuous (B η))
    (hμ : ∀ ρ, 0 < ρ → μ (closedBall x₀ ρ) ≤ A * ENNReal.ofReal (ρ ^ n))
    (hη : ∀ y ∈ ball x₀ (2 * r), η y = 1) :
    ∃ u : 𝓢(V, ℂ) →L[ℂ] ℂ,
      ∀ g : 𝓢(V, ℂ), support g ⊆ ball x₀ r → u g = pairingOne B K μ x₀ η g := by
  sorry

end TauCeti
