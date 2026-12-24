/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Termwise integration of a geometric series

`MeasureTheory.Integrable.hasSum_integral_pow_smul`: for an integrable `g` with values in a normed
space and an almost everywhere strongly measurable `q` with values in a normed division ring that
acts boundedly on that space, such that `‖q‖ ≤ r < 1` almost everywhere, `∫ (1 - q)⁻¹ • g` is the
sum over `k` of `∫ q ^ k • g`.
For a scalar-valued integrable factor and a general series of functions, see
`TauCeti.MeasureTheory.hasSum_integral_smul_of_tsum_norm_le`.
-/

public section

open MeasureTheory

/-- **Termwise integration of a geometric series.** Let `g` be integrable, and let `q` be almost
everywhere strongly measurable with values in a normed division ring that acts boundedly on the
values of `g`. If `‖q‖ ≤ r < 1` almost everywhere, then `∫ (1 - q)⁻¹ • g` is the sum over `k` of
`∫ q ^ k • g`. -/
theorem MeasureTheory.Integrable.hasSum_integral_pow_smul {α 𝕜 E : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedDivisionRing 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E] [Module 𝕜 E]
    [IsBoundedSMul 𝕜 E] {g : α → E} (hg : Integrable g μ) {q : α → 𝕜}
    (hq : AEStronglyMeasurable q μ) {r : ℝ} (hr : r < 1) (hqr : ∀ᵐ a ∂μ, ‖q a‖ ≤ r) :
    HasSum (fun k : ℕ ↦ ∫ a, q a ^ k • g a ∂μ) (∫ a, (1 - q a)⁻¹ • g a ∂μ) := by
  -- The ratio of the dominating series is `max r 0`, since `r` may be negative if `μ = 0`.
  refine hasSum_integral_of_dominated_convergence (fun k a ↦ max r 0 ^ k * ‖g a‖)
    (fun k ↦ (hq.pow k).smul hg.aestronglyMeasurable) (fun k ↦ ?_)
    (.of_forall fun a ↦ (summable_geometric_of_lt_one (le_max_right r 0)
      (max_lt hr zero_lt_one)).mul_right _) ?_ ?_
  · filter_upwards [hqr] with a ha
    refine (norm_smul_le _ _).trans ?_
    rw [norm_pow]
    gcongr
    exact ha.trans (le_max_left r 0)
  · simp only [tsum_mul_right]
    exact hg.norm.const_mul _
  · filter_upwards [hqr] with a ha
    exact (hasSum_geometric_of_norm_lt_one (ha.trans_lt hr)).smul_const (g a)
