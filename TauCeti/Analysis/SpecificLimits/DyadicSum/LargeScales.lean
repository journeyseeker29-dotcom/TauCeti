/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecificLimits.DyadicSum

/-!
# Dyadic sums over the large scales

Let `s > 0`, `d > 0` and `ρ ≥ 0`. A family `f`, indexed by `j ∈ ℤ`, whose `j`-th term is of size at
most `B * (2 ^ j) ^ s` and vanishes when `ρ ≤ 2 ^ j * d`, lives on the scales with `2 ^ j * d < ρ`.
There the bounds form a geometric series dominated by its largest terms, so the sum is at most a
constant times `B * (ρ / d) ^ s`. This is how the values at distance `d` of kernels that at the
scale `2 ^ (-j)` have range `ρ * 2 ^ (-j)` are summed over all scales.

## Main results

* `TauCeti.summable_and_norm_tsum_le_of_norm_le_two_zpow_rpow`: the family is summable, with sum of
  norm at most `2 * (1 - 2 ^ (-s))⁻¹ * B * (ρ / d) ^ s`.
-/

public section

open Finset

namespace TauCeti

/-- **Sums over the large scales.** Let `s > 0`, `d > 0` and `ρ ≥ 0`, and let the family `f`,
indexed by `j ∈ ℤ`, with values in a complete seminormed group, satisfy `‖f j‖ ≤ B * (2 ^ j) ^ s`
and `f j = 0` whenever `ρ ≤ 2 ^ j * d`. Then `f` is summable, with sum of norm at most
`2 * (1 - 2 ^ (-s))⁻¹ * B * (ρ / d) ^ s`. -/
theorem summable_and_norm_tsum_le_of_norm_le_two_zpow_rpow {G : Type*} [SeminormedAddCommGroup G]
    [CompleteSpace G] {f : ℤ → G} {s d ρ B : ℝ} (hs : 0 < s) (hd : 0 < d) (hρ : 0 ≤ ρ)
    (hf0 : ∀ j, ρ ≤ (2 : ℝ) ^ j * d → f j = 0) (hf : ∀ j, ‖f j‖ ≤ B * ((2 : ℝ) ^ j) ^ s) :
    Summable f ∧ ‖∑' j, f j‖ ≤ 2 * (1 - (2 : ℝ) ^ (-s))⁻¹ * B * (ρ / d) ^ s := by
  have hB : 0 ≤ B := by simpa using (norm_nonneg _).trans (hf 0)
  -- The `j`-th term is `B (ρ / d) ^ s min x x⁻¹` at most, where `x = (2 ^ j d / ρ) ^ s`.
  have hle (j : ℤ) : ‖f j‖ ≤ B * (ρ / d) ^ s *
      min (((2 : ℝ) ^ s) ^ j * (d / ρ) ^ s) ((((2 : ℝ) ^ s) ^ j * (d / ρ) ^ s) ^ (-1 : ℝ)) := by
    obtain h | h := le_or_gt ρ ((2 : ℝ) ^ j * d)
    · rw [hf0 j h, norm_zero]
      positivity
    have hρ0 : 0 < ρ := lt_trans (by positivity) h
    have hx : ((2 : ℝ) ^ s) ^ j * (d / ρ) ^ s = (2 ^ j * d / ρ) ^ s := by
      rw [Real.rpow_zpow_comm zero_le_two, ← Real.mul_rpow (by positivity) (by positivity),
        mul_div_assoc]
    have hx1 : (2 ^ j * d / ρ) ^ s ≤ 1 :=
      Real.rpow_le_one (by positivity) ((div_le_one hρ0).2 h.le) hs.le
    rw [hx, Real.rpow_neg_one, min_eq_left (hx1.trans ((one_le_inv₀ (by positivity)).2 hx1)),
      mul_assoc, ← Real.mul_rpow (by positivity) (by positivity)]
    refine (hf j).trans_eq ?_
    congr 2
    field_simp
  have hsum (t : Finset ℤ) : ∑ j ∈ t, ‖f j‖ ≤ 2 * (1 - (2 : ℝ) ^ (-s))⁻¹ * B * (ρ / d) ^ s := by
    refine (sum_le_sum fun j _ ↦ hle j).trans ?_
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (sum_min_zpow_mul_rpow_neg_le
      (Real.one_lt_rpow one_lt_two hs) one_pos _ t) (by positivity)).trans_eq ?_
    rw [Real.rpow_neg_one, Real.rpow_neg zero_le_two]
    ring
  have hsummable := summable_of_sum_le (fun _ ↦ norm_nonneg _) hsum
  exact ⟨hsummable.of_norm, (norm_tsum_le_tsum_norm hsummable).trans
    (Real.tsum_le_of_sum_le (fun _ ↦ norm_nonneg _) hsum)⟩

end TauCeti
