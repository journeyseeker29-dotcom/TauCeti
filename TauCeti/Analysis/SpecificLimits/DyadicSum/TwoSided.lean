/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecificLimits.DyadicSum

/-!
# Two-sided dyadic sums with polynomial decay

For `0 < s < t` the sum of `(2 ^ j) ^ s * (1 + 2 ^ j * r) ^ (-t)` over all `j ∈ ℤ` is at most
`C * r ^ (-s)`, uniformly in `r > 0`. These are the sums of the pieces of a kernel that have the
size `(2 ^ j) ^ s` at the scale `2 ^ (-j)` and polynomial decay beyond it, evaluated at distance
`r`, when all scales occur. The sum over `j ∈ ℕ` is
`TauCeti.exists_tsum_rpow_mul_one_add_rpow_neg_le`; replacing `r` by `2 ^ m * r` moves the first
scale from `0` to `m`, and the bound does not depend on `m`.

## Main results

* `TauCeti.exists_tsum_zpow_rpow_mul_one_add_rpow_neg_le`: for `0 < s < t`, the series over `ℤ`
  converges, with sum at most `C * r ^ (-s)` for every `r > 0`.
-/

public section

open Finset

namespace TauCeti

/-- **Two-sided dyadic sums with polynomial decay.** For `0 < s < t` there is `C ≥ 0` such that for
every `r > 0` the series `∑ⱼ (2^j)^s (1 + 2^j r)^(-t)` over `j ∈ ℤ` converges, with sum at most
`C r^(-s)`. -/
theorem exists_tsum_zpow_rpow_mul_one_add_rpow_neg_le {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r →
      Summable (fun j : ℤ ↦ ((2 : ℝ) ^ j) ^ s * (1 + 2 ^ j * r) ^ (-t)) ∧
        ∑' j : ℤ, ((2 : ℝ) ^ j) ^ s * (1 + 2 ^ j * r) ^ (-t) ≤ C * r ^ (-s) := by
  obtain ⟨C, hC, h⟩ := exists_tsum_rpow_mul_one_add_rpow_neg_le hs hst
  refine ⟨C, hC, fun r hr ↦ ?_⟩
  set f : ℤ → ℝ := fun j ↦ ((2 : ℝ) ^ j) ^ s * (1 + 2 ^ j * r) ^ (-t) with hf
  have hf0 (j : ℤ) : 0 ≤ f j := by
    simp only [hf]
    positivity
  have hsum (T : Finset ℤ) : ∑ j ∈ T, f j ≤ C * r ^ (-s) := by
    -- With `m` below `T`, the sum over `T` is part of the sum over `j = m + i`, `i ∈ ℕ`.
    obtain ⟨m, hm⟩ := T.bddBelow
    have he (j : ℤ) (hj : j ∈ T) : m + ((j - m).toNat : ℤ) = j := by
      have : m ≤ j := hm (mem_coe.2 hj)
      omega
    have hinj : Set.InjOn (fun j : ℤ ↦ (j - m).toNat) (T : Set ℤ) := fun j hj j' hj' hjj' ↦ by
      rw [← he j (mem_coe.1 hj), ← he j' (mem_coe.1 hj')]
      exact congrArg (fun i : ℕ ↦ m + (i : ℤ)) hjj'
    have hterm (i : ℕ) : f (m + i) =
        ((2 : ℝ) ^ m) ^ s * (((2 : ℝ) ^ i) ^ s * (1 + 2 ^ i * (2 ^ m * r)) ^ (-t)) := by
      have hi : (2 : ℝ) ^ (m + (i : ℤ)) = 2 ^ m * 2 ^ i := by
        rw [zpow_add₀ two_ne_zero, zpow_natCast]
      have hir : (2 : ℝ) ^ m * 2 ^ i * r = 2 ^ i * (2 ^ m * r) := by ring
      simp only [hf]
      rw [hi, hir, Real.mul_rpow (by positivity) (by positivity), mul_assoc]
    obtain ⟨hs', hle⟩ := h (2 ^ m * r) (by positivity)
    have hc : ((2 : ℝ) ^ m) ^ s * ((2 : ℝ) ^ m) ^ (-s) = 1 := by
      rw [← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero]
    calc ∑ j ∈ T, f j = ∑ j ∈ T, f (m + ((j - m).toNat : ℤ)) :=
          sum_congr rfl fun j hj ↦ by rw [he j hj]
      _ = ∑ i ∈ T.image (fun j ↦ (j - m).toNat), f (m + (i : ℤ)) := by
          rw [sum_image hinj]
      _ = ((2 : ℝ) ^ m) ^ s * ∑ i ∈ T.image (fun j ↦ (j - m).toNat),
            ((2 : ℝ) ^ i) ^ s * (1 + 2 ^ i * (2 ^ m * r)) ^ (-t) := by
          rw [mul_sum]
          exact sum_congr rfl fun i _ ↦ hterm i
      _ ≤ ((2 : ℝ) ^ m) ^ s * (C * (2 ^ m * r) ^ (-s)) :=
          mul_le_mul_of_nonneg_left ((hs'.sum_le_tsum _ fun i _ ↦ by positivity).trans hle)
            (by positivity)
      _ = C * r ^ (-s) := by
          rw [Real.mul_rpow (by positivity) hr.le]
          linear_combination (C * r ^ (-s)) * hc
  exact ⟨summable_of_sum_le (fun j ↦ hf0 j) hsum, Real.tsum_le_of_sum_le (fun j ↦ hf0 j) hsum⟩

end TauCeti
