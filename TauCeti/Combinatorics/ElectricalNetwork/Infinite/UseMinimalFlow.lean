/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.Infinite.Current

/-!
# Use test
-/

public section

open scoped ENNReal

namespace TauCeti.ElectricalNetwork

variable {V : Type*}

#check @flowEnergyToInfty_add_add_flowEnergyToInfty_sub
#check @IsUnitFlowToInfty.eq_of_flowEnergyToInfty_le
#print axioms IsUnitFlowToInfty.eq_of_flowEnergyToInfty_le

/-- The uniqueness clause of `exists_currentToInfty`, in the form of the roadmap. -/
theorem use_clause {N : ElectricalNetwork V} (hlf : N.IsLocallyFiniteNetwork) {a : V}
    (hR : N.resistanceToInfty a ≠ ∞) {i : V → V → ℝ} (hi : N.IsUnitFlowToInfty a i)
    (hE : N.flowEnergyToInfty i = N.resistanceToInfty a) :
    ∀ θ, N.IsUnitFlowToInfty a θ → N.flowEnergyToInfty θ ≤ N.resistanceToInfty a → θ = i :=
  fun _ hθ hle => hθ.eq_of_flowEnergyToInfty_le hlf hR hi hle hE.le

/-- Every other unit flow has strictly larger energy. -/
theorem use_strict {N : ElectricalNetwork V} (hlf : N.IsLocallyFiniteNetwork) {a : V}
    (hR : N.resistanceToInfty a ≠ ∞) {i θ : V → V → ℝ} (hi : N.IsUnitFlowToInfty a i)
    (hE : N.flowEnergyToInfty i = N.resistanceToInfty a) (hθ : N.IsUnitFlowToInfty a θ)
    (hne : θ ≠ i) : N.resistanceToInfty a < N.flowEnergyToInfty θ :=
  not_le.1 fun h => hne (use_clause hlf hR hi hE θ hθ h)

/-- The midpoint form (Lyons–Peres (2.16)) from the parallelogram law. -/
theorem use_double (N : ElectricalNetwork V) (θ : V → V → ℝ) :
    N.flowEnergyToInfty (θ + θ) = 4 * N.flowEnergyToInfty θ := by
  have h := N.flowEnergyToInfty_add_add_flowEnergyToInfty_sub θ θ
  rw [sub_self, flowEnergyToInfty_zero, add_zero] at h
  rw [h]; ring

end TauCeti.ElectricalNetwork
