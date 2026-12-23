/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.TentSpace.Basic
public import TauCeti.MeasureTheory.Integral.UncenteredMaximalFunction

/-!
# Ball density outside enlarged tents

This file proves the ball density estimate outside an enlarged tent used in Coifman–Meyer–Stein
`T¹₂`–`T^∞₂` tent-space duality on a pseudometric measure space `(X, d, μ)`:

* `TauCeti.Carleson.measure_ball_le_two_mul_diff_of_notMem_tent`: if `p ∉ tent {M_u(1_O) > 1/2}`
  and `μ (ball p.1 p.2) ≠ ∞`, then `μ (ball p.1 p.2) ≤ 2 * μ (ball p.1 p.2 \ O)` (no doubling
  assumption needed).

## References

* R. R. Coifman, Y. Meyer, E. M. Stein, *J. Funct. Anal.* 62 (1985), 304–335.
* E. Russ, *Proc. Centre Math. Appl. Austral. Nat. Univ.* **42** (2007), 125–135.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace TauCeti.Carleson

/-- Density property outside the enlarged tent: if `p ∉ tent {M_u(1_O) > 1/2}`
and `μ (ball p.1 p.2) ≠ ∞`, then `μ (ball p.1 p.2) ≤ 2 * μ (ball p.1 p.2 \ O)`. -/
theorem measure_ball_le_two_mul_diff_of_notMem_tent
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} {O : Set X} (hO : MeasurableSet O) {p : X × ℝ}
    (hfin : μ (ball p.1 p.2) ≠ ∞)
    (hnot : p ∉ tent {x : X | (1 / 2 : ℝ≥0∞) <
      uncenteredMaximalFunction μ (O.indicator (fun _ => (1 : ℝ≥0∞))) x}) :
    μ (ball p.1 p.2) ≤ 2 * μ (ball p.1 p.2 \ O) := by
  rcases eq_or_ne (μ (ball p.1 p.2)) 0 with h0 | hpos
  · simp [h0]
  have hp : 0 < p.2 := by
    by_contra hle
    exact hpos (by simp [ball_eq_empty.2 (not_lt.1 hle)])
  obtain ⟨x, hxball, hxnot⟩ := not_subset.1 fun hs => hnot (mem_tent.2 ⟨hp, hs⟩)
  have havg : μ (ball p.1 p.2 ∩ O) / μ (ball p.1 p.2) ≤ 1 / 2 := by
    have h1 := setLAverage_le_uncenteredMaximalFunction μ (O.indicator (fun _ => (1 : ℝ≥0∞))) hxball
    have h2 : ⨍⁻ y in ball p.1 p.2, ‖O.indicator (fun _ => (1 : ℝ≥0∞)) y‖ₑ ∂μ =
        μ (ball p.1 p.2 ∩ O) / μ (ball p.1 p.2) := by
      rw [setLAverage_eq]; congr 1
      have hEq : (fun y => ‖O.indicator (fun _ => (1 : ℝ≥0∞)) y‖ₑ) =
          O.indicator (fun _ => (1 : ℝ≥0∞)) := by ext y; by_cases hy : y ∈ O <;> simp [hy]
      rw [hEq, lintegral_indicator hO, Measure.restrict_restrict hO, setLIntegral_const,
        one_mul, inter_comm]
    exact h2 ▸ h1.trans (not_lt.1 hxnot)
  have hinter : 2 * μ (ball p.1 p.2 ∩ O) ≤ μ (ball p.1 p.2) :=
    calc 2 * μ (ball p.1 p.2 ∩ O) ≤ 2 * ((1 / 2 : ℝ≥0∞) * μ (ball p.1 p.2)) := by
          gcongr; exact (ENNReal.div_le_iff hpos hfin).1 havg
      _ = μ (ball p.1 p.2) := by
          rw [← mul_assoc, one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  have hadd : μ (ball p.1 p.2) = μ (ball p.1 p.2 ∩ O) + μ (ball p.1 p.2 \ O) := by
    rw [← measure_union disjoint_sdiff_inter.symm (measurableSet_ball.diff hO), inter_union_sdiff]
  refine (ENNReal.add_le_add_iff_left hfin).1 ?_
  calc μ (ball p.1 p.2) + μ (ball p.1 p.2) = 2 * μ (ball p.1 p.2) := (two_mul _).symm
    _ = 2 * μ (ball p.1 p.2 ∩ O) + 2 * μ (ball p.1 p.2 \ O) := by rw [hadd, mul_add]
    _ ≤ μ (ball p.1 p.2) + 2 * μ (ball p.1 p.2 \ O) := by gcongr

end TauCeti.Carleson
