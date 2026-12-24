/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Dyadic level sums

For a measurable `f : α → ℝ≥0∞` on a measure space `(α, μ)`, the dyadic levels of `f` satisfy
`∑_{k ∈ ℤ} 2 ^ k * μ {x | 2 ^ k < f x} ≤ 2 * ∫⁻ x, f x ∂μ`. The bound compares the sum with the
integral pointwise: for `a` in `[0, ∞]`, the sum of `2 ^ k` over the integers `k` with `2 ^ k < a`
is a geometric series bounded by `2 * a`.

## Main results

* `MeasureTheory.tsum_two_zpow_mul_measure_two_zpow_lt_le`: the dyadic level sum bound.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- For `a` in `[0, ∞]`, the sum of `2 ^ k` over the integers `k` with `2 ^ k < a` is at most
`2 * a`. -/
private theorem tsum_two_zpow_mul_indicator_lt_le (a : ℝ≥0∞) :
    ∑' k : ℤ, (2 : ℝ≥0∞) ^ k * (if (2 : ℝ≥0∞) ^ k < a then 1 else 0) ≤ 2 * a := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  rcases eq_or_ne a ∞ with rfl | hatop
  · simp
  obtain ⟨m, hm1, hm2⟩ := ENNReal.exists_mem_Ioc_zpow ha0 hatop (by norm_num : (1 : ℝ≥0∞) < 2)
  have hle : ∑' k : ℤ, (2 : ℝ≥0∞) ^ k * (if (2 : ℝ≥0∞) ^ k < a then 1 else 0) ≤
      ∑' n : ℕ, (2 : ℝ≥0∞) ^ (m - n) := by
    have hsplit : ∑' k : ℤ, (2 : ℝ≥0∞) ^ k * (if (2 : ℝ≥0∞) ^ k < a then 1 else 0) ≤
        ∑' k : ℤ, if k ≤ m then (2 : ℝ≥0∞) ^ k else 0 := by
      refine tsum_le_tsum fun k => ?_
      by_cases hk : k ≤ m
      · rw [ite_eq_left hk]
        split_ifs <;> simp
      · have hnot : ¬(2 : ℝ≥0∞) ^ k < a :=
          not_lt.2 (hm2.trans (ENNReal.zpow_le_of_le one_le_two (by omega)))
        rw [ite_eq_right hk, ite_eq_right hnot, mul_zero]
    refine hsplit.trans_eq ?_
    have heq : (fun n : ℕ => (2 : ℝ≥0∞) ^ (m - n)) =
        (fun k : ℤ => if k ≤ m then (2 : ℝ≥0∞) ^ k else 0) ∘ (fun n : ℕ => m - (n : ℤ)) := by
      ext n; simp
    rw [heq]
    refine (Function.Injective.tsum_eq (g := fun n : ℕ => m - (n : ℤ))
      (f := fun k : ℤ => if k ≤ m then (2 : ℝ≥0∞) ^ k else 0)
      (fun a b (hab : m - (a : ℤ) = m - (b : ℤ)) => by omega) fun k hk => ?_).symm
    by_cases hkm : k ≤ m
    · exact ⟨(m - k).toNat, by simp only; omega⟩
    · simp [hkm] at hk
  refine hle.trans ?_
  have hgeom : ∑' n : ℕ, (2 : ℝ≥0∞) ^ (m - n) = 2 ^ m * 2 := by
    have hfac (n : ℕ) : (2 : ℝ≥0∞) ^ (m - n) = 2 ^ m * ((2 : ℝ≥0∞)⁻¹) ^ n := by
      rw [ENNReal.zpow_sub two_ne_zero ENNReal.ofNat_ne_top, zpow_natCast, ENNReal.inv_pow]
    simp_rw [hfac]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
      show (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ from
        ENNReal.sub_eq_of_eq_add (by simp) ENNReal.inv_two_add_inv_two.symm, inv_inv]
  rw [hgeom]
  calc (2 : ℝ≥0∞) ^ m * 2 = 2 * 2 ^ m := mul_comm _ _
    _ ≤ 2 * a := by gcongr; exact hm1.le

/-- **Dyadic level sums.** For a measurable `f : α → ℝ≥0∞`,
`∑_{k ∈ ℤ} 2 ^ k * μ {x | 2 ^ k < f x} ≤ 2 * ∫⁻ x, f x ∂μ`. -/
theorem tsum_two_zpow_mul_measure_two_zpow_lt_le {f : α → ℝ≥0∞} (hf : Measurable f) :
    ∑' k : ℤ, (2 : ℝ≥0∞) ^ k * μ {x | (2 : ℝ≥0∞) ^ k < f x} ≤ 2 * ∫⁻ x, f x ∂μ := by
  have hmeas (k : ℤ) : MeasurableSet {x | (2 : ℝ≥0∞) ^ k < f x} :=
    measurableSet_lt measurable_const hf
  have h1 (k : ℤ) : (2 : ℝ≥0∞) ^ k * μ {x | (2 : ℝ≥0∞) ^ k < f x} =
      ∫⁻ x, (2 : ℝ≥0∞) ^ k * {x | (2 : ℝ≥0∞) ^ k < f x}.indicator 1 x ∂μ := by
    rw [lintegral_const_mul _ (measurable_one.indicator (hmeas k)),
      lintegral_indicator_one (hmeas k)]
  simp_rw [h1]
  rw [← lintegral_tsum (f := fun k x => (2 : ℝ≥0∞) ^ k * {x | (2 : ℝ≥0∞) ^ k < f x}.indicator 1 x)
    fun k => (measurable_const.mul (measurable_one.indicator (hmeas k))).aemeasurable]
  calc ∫⁻ x, ∑' k : ℤ, (2 : ℝ≥0∞) ^ k * {x | (2 : ℝ≥0∞) ^ k < f x}.indicator 1 x ∂μ
      ≤ ∫⁻ x, 2 * f x ∂μ := lintegral_mono fun x => by
        simpa [indicator_apply] using tsum_two_zpow_mul_indicator_lt_le (f x)
    _ = 2 * ∫⁻ x, f x ∂μ := lintegral_const_mul 2 hf

end MeasureTheory
