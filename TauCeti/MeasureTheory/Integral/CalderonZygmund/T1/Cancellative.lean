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

open ContinuousLinearMap Filter MeasureTheory Metric Module SchwartzMap
open scoped NNReal Topology

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ}

/-- **The `T(1)` theorem for `T1 = T*1 = 0`.** Let `V` be a real inner product space of dimension
`n ≥ 1`. There is `D`, depending on `V`, `δ` and `N`, with the following property. Let the bilinear
form `B` be continuous in each variable, have the off-diagonal kernel `K`, a standard kernel with
constant `C_K` and exponent `δ`, and be weakly bounded of order `N` with constant `C_W`. Suppose
that `⟨T1, g⟩ = 0` and `⟨T*1, g⟩ = 0` for all `g` of integral zero with compact support. Then
`‖B f g‖ ≤ D (C_K + C_W) ‖f‖₂ ‖g‖₂` for all Schwartz functions `f` and `g`. -/
theorem exists_norm_apply_le_mul_eLpNorm_two [Nontrivial V] (δ : ℝ) (N : ℕ) :
    ∃ D : ℝ≥0, ∀ {B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ} {K : V → V → ℂ} {C_K : ℝ≥0} {C_W : ℝ},
      (∀ g, Continuous fun f ↦ B f g) → (∀ f, Continuous (B f)) →
      HasOffDiagKernel B K volume → IsStandardKernel K (finrank ℝ V) C_K δ →
      HasWeakBoundedness B N C_W →
      (∀ {x r} {η g : 𝓢(V, ℂ)}, HasCompactSupport η → (∀ u ∈ ball x (2 * r), η u = 1) →
        tsupport g ⊆ ball x r → ∫ u, g u = 0 → pairingOne B K volume x η g = 0) →
      (∀ {x r} {η g : 𝓢(V, ℂ)}, HasCompactSupport η → (∀ u ∈ ball x (2 * r), η u = 1) →
        tsupport g ⊆ ball x r → ∫ u, g u = 0 →
          pairingOne B.flip (fun u v ↦ K v u) volume x η g = 0) →
      ∀ f g : 𝓢(V, ℂ),
        ‖B f g‖ ≤ D * (C_K + C_W) * (eLpNorm f 2).toReal * (eLpNorm g 2).toReal := by
  sorry

end TauCeti
