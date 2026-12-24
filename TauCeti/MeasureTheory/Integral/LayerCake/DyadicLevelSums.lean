/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Dyadic level sums

For an a.e. measurable `f : α → ℝ≥0∞` on a measure space `(α, μ)`, the dyadic levels of `f` satisfy
`∑_{k ∈ ℤ} 2 ^ k * μ {x | 2 ^ k < f x} ≤ 2 * ∫⁻ x, f x ∂μ`. The bound compares the sum with the
integral pointwise: for `a` in `[0, ∞]`, the sum of `2 ^ k` over the integers `k` with `2 ^ k < a`
is a geometric series bounded by `2 * a`
(`ENNReal.tsum_two_zpow_mul_ite_lt_le`).

## Main results

* `TauCeti.tsum_two_zpow_mul_measure_two_zpow_lt_le`: the dyadic level sum bound.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- **Dyadic level sums.** For an a.e. measurable `f : α → ℝ≥0∞`,
`∑_{k ∈ ℤ} 2 ^ k * μ {x | 2 ^ k < f x} ≤ 2 * ∫⁻ x, f x ∂μ`. -/
theorem tsum_two_zpow_mul_measure_two_zpow_lt_le {f : α → ℝ≥0∞} (hf : AEMeasurable f μ) :
    ∑' k : ℤ, (2 : ℝ≥0∞) ^ k * μ {x | (2 : ℝ≥0∞) ^ k < f x} ≤ 2 * ∫⁻ x, f x ∂μ := by
  have hmeas (k : ℤ) : NullMeasurableSet {x | (2 : ℝ≥0∞) ^ k < f x} μ :=
    nullMeasurableSet_lt aemeasurable_const hf
  have h1 (k : ℤ) : (2 : ℝ≥0∞) ^ k * μ {x | (2 : ℝ≥0∞) ^ k < f x} =
      ∫⁻ x, (if (2 : ℝ≥0∞) ^ k < f x then (2 : ℝ≥0∞) ^ k else 0) ∂μ := by
    rw [← lintegral_indicator_const₀ (hmeas k)]
    congr 1
    funext x
    by_cases hx : (2 : ℝ≥0∞) ^ k < f x
    · rw [Set.indicator_of_mem (show x ∈ {x | (2 : ℝ≥0∞) ^ k < f x} from hx), ite_eq_left hx]
    · rw [Set.indicator_of_notMem (show x ∉ {x | (2 : ℝ≥0∞) ^ k < f x} from hx), ite_eq_right hx]
  simp_rw [h1]
  have hswap : ∫⁻ x, ∑' k : ℤ, (if (2 : ℝ≥0∞) ^ k < f x then (2 : ℝ≥0∞) ^ k else 0) ∂μ =
      ∑' k : ℤ, ∫⁻ x, (if (2 : ℝ≥0∞) ^ k < f x then (2 : ℝ≥0∞) ^ k else 0) ∂μ :=
    lintegral_tsum fun k => by
      have heq : (fun x => if (2 : ℝ≥0∞) ^ k < f x then (2 : ℝ≥0∞) ^ k else 0) =
          {x | (2 : ℝ≥0∞) ^ k < f x}.indicator fun _ => (2 : ℝ≥0∞) ^ k := by
        funext x
        by_cases hx : (2 : ℝ≥0∞) ^ k < f x
        · rw [ite_eq_left hx, Set.indicator_of_mem (show x ∈ {x | (2 : ℝ≥0∞) ^ k < f x} from hx)]
        · rw [ite_eq_right hx, Set.indicator_of_notMem (show x ∉ {x | (2 : ℝ≥0∞) ^ k < f x} from hx)]
      rw [heq]
      exact aemeasurable_const.indicator₀ (hmeas k)
  rw [← hswap]
  calc ∫⁻ x, ∑' k : ℤ, (if (2 : ℝ≥0∞) ^ k < f x then (2 : ℝ≥0∞) ^ k else 0) ∂μ
      ≤ ∫⁻ x, 2 * f x ∂μ := lintegral_mono fun x => ENNReal.tsum_two_zpow_mul_ite_lt_le (f x)
    _ = 2 * ∫⁻ x, f x ∂μ := lintegral_const_mul'' 2 hf

end TauCeti
