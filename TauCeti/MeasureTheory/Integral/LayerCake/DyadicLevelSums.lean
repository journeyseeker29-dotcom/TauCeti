/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Two-sided dyadic level sums

For a countable family of levels `c` and weights `w`, the weighted sum of the measures of the
superlevel sets `S ∩ {c k < f}` equals the set integral over `S` of the sum of the
corresponding indicators (`TauCeti.tsum_mul_measure_inter_eq_setLIntegral_of_countable`).
Specialising to the two-sided geometric levels `N ^ k` (`k : ℤ`, `N > 1`, `p > 0`) and
applying `ENNReal.tsum_zpow_indicator_le_mul_rpow` yields the two-sided dyadic level-sum bound
`∑_{k ∈ ℤ} (N ^ p) ^ k * μ (S ∩ {N ^ k < f}) ≤ (1 - (N ^ p)⁻¹)⁻¹ * ∫⁻ x in S, f x ^ p ∂μ`.

Together with the pointwise lower bound `ENNReal.rpow_le_one_add_mul_tsum_indicator`, this makes
`∫⁻ x in S, f x ^ p ∂μ` comparable to its geometric level sums. Unlike the `ℕ`-indexed version
in `TauCeti.MeasureTheory.Integral.LayerCake`, summing over all `k : ℤ` captures arbitrarily
small positive values without a `μ S` error term, as needed for atomic decompositions on
infinite-measure spaces (e.g. `H¹(ℝⁿ)` and the tent space `T¹₂`).

## Main results

* `TauCeti.tsum_mul_measure_inter_eq_setLIntegral_of_countable`: countable-index sum/integral
  interchange for superlevel sets.
* `TauCeti.tsum_zpow_mul_measure_inter_le_setLIntegral_rpow`: two-sided `ℤ`-indexed dyadic
  level-sum bound.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- For a countable family of levels `c` and weights `w`, the weighted sum of the measures of
`S ∩ {c k < f}` equals the set integral over `S` of the sum of indicator functions. -/
theorem tsum_mul_measure_inter_eq_setLIntegral_of_countable {ι : Type*} [Countable ι]
    {S : Set α} {f : α → ℝ≥0∞} (hf : AEMeasurable f (μ.restrict S)) (c w : ι → ℝ≥0∞) :
    ∑' k : ι, w k * μ (S ∩ {x | c k < f x}) =
      ∫⁻ x in S, ∑' k : ι, {s : ℝ≥0∞ | c k < s}.indicator (fun _ => w k) (f x) ∂μ := by
  have hmeas : ∀ k : ι, NullMeasurableSet {x | c k < f x} (μ.restrict S) := fun k =>
    hf.nullMeasurableSet_preimage measurableSet_Ioi
  have hind : ∀ k : ι, (fun x => {s : ℝ≥0∞ | c k < s}.indicator (fun _ => w k) (f x)) =
      {x | c k < f x}.indicator fun _ => w k := fun k =>
    funext fun _ => (indicator_comp_right (s := {s : ℝ≥0∞ | c k < s}) f).symm
  rw [lintegral_tsum fun k => (hind k).symm ▸ aemeasurable_const.indicator₀ (hmeas k)]
  refine tsum_congr fun k => ?_
  rw [hind, lintegral_indicator_const₀ (hmeas k), Measure.restrict_apply₀ (hmeas k), inter_comm]

/-- **Two-sided dyadic level-sum bound.** For `N > 1`, `p > 0`, a set `S`, and an a.e.
measurable `f : α → ℝ≥0∞` on `μ.restrict S`,
`∑_{k ∈ ℤ} (N ^ p) ^ k * μ (S ∩ {N ^ k < f}) ≤ (1 - (N ^ p)⁻¹)⁻¹ * ∫⁻ x in S, f x ^ p ∂μ`. -/
theorem tsum_zpow_mul_measure_inter_le_setLIntegral_rpow {S : Set α} {N : ℝ≥0∞} {p : ℝ}
    {f : α → ℝ≥0∞} (hf : AEMeasurable f (μ.restrict S)) (hp : 0 < p) (hN : 1 < N) :
    ∑' k : ℤ, (N ^ p) ^ k * μ (S ∩ {x | N ^ k < f x}) ≤
      (1 - (N ^ p)⁻¹)⁻¹ * ∫⁻ x in S, f x ^ p ∂μ := by
  have hK : (1 - (N ^ p)⁻¹)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (tsub_pos_of_lt
    (ENNReal.inv_lt_one.2 (ENNReal.one_lt_rpow hN hp))).ne'
  rw [tsum_mul_measure_inter_eq_setLIntegral_of_countable hf, ← lintegral_const_mul' _ _ hK]
  exact lintegral_mono fun x => ENNReal.tsum_zpow_indicator_le_mul_rpow hp hN (f x)

end TauCeti
