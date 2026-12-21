/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Weak-type `(1, 1)` operators vanish on null functions

This file starts the abstract extension step of Coifman and Weiss (1977) from atoms to
`H¹_q(X)`. Its first ingredient is that a map `T : (X → E) → (X → F)` satisfying a
weak-type `(1, 1)` bound `t * μ {x | t < ‖T f x‖ₑ} ≤ C₁ * ∫⁻ x, ‖f x‖ₑ ∂μ` for all
integrable `f` sends every `f =ᵐ[μ] 0` to a function that is `0` almost everywhere.

## Main declarations

* `TauCeti.ae_eq_zero_of_weakType`: a weak-type `(1, 1)` bound forces `T f =ᵐ[μ] 0` whenever
  `f =ᵐ[μ] 0`.

## References

* R. R. Coifman and G. Weiss, *Extensions of Hardy spaces and their use in analysis*, Bull. Amer.
  Math. Soc. **83** (1977), 569–645.
-/

public section

open Set MeasureTheory
open scoped ENNReal

namespace TauCeti

section WeakTypeZero

variable {X E F : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedAddCommGroup F]
  {μ : Measure X}

/-- A weak-type `(1, 1)` bound forces `T f =ᵐ[μ] 0` whenever `f =ᵐ[μ] 0`. -/
theorem ae_eq_zero_of_weakType
    {T : (X → E) → (X → F)} {C₁ : ℝ≥0∞}
    (hweak : ∀ f, Integrable f μ → ∀ t : ℝ≥0∞,
      t * μ {x | t < ‖T f x‖ₑ} ≤ C₁ * ∫⁻ x, ‖f x‖ₑ ∂μ)
    {f : X → E} (hfae : f =ᵐ[μ] 0) : T f =ᵐ[μ] 0 := by
  have hsub : ∀ n : ℕ, μ {x | (n : ℝ≥0∞)⁻¹ < ‖T f x‖ₑ} = 0 := fun n ↦ by
    have ht_pos : (0 : ℝ≥0∞) < (n : ℝ≥0∞)⁻¹ := ENNReal.inv_pos.2 (ENNReal.natCast_ne_top _)
    have hw := hweak f ((integrable_zero _ _ _).congr hfae.symm) (n : ℝ≥0∞)⁻¹
    have hzero : ∫⁻ x, ‖f x‖ₑ ∂μ = 0 := by
      have h0e : (fun x ↦ ‖f x‖ₑ) =ᵐ[μ] fun _ ↦ 0 :=
        hfae.mono fun x hx ↦ by dsimp only; rw [hx, Pi.zero_apply, eNorm_zero]
      rw [lintegral_congr_ae h0e, lintegral_zero]
    rw [hzero, mul_zero] at hw
    exact (mul_eq_zero.1 (le_antisymm hw bot_le)).resolve_left ht_pos.ne'
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_iUnion_null hsub)] with x hx
  by_contra hne
  obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (eNorm_ne_zero.2 hne)
  exact hx (mem_iUnion.2 ⟨n, hn⟩)

end WeakTypeZero

end TauCeti
