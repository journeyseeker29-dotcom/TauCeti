/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MeanInequalities

/-!
# The Cauchy–Schwarz inequality for sums with bounded square sums

The case `p = q = 2` of Hölder's inequality `ENNReal.inner_le_Lp_mul_Lq_tsum` for unconditional
sums in `ℝ≥0∞`, in the form in which it is used when the two sums of squares are only known to be
bounded by `B * F ^ 2` and `D * G ^ 2`.

## Main results

* `ENNReal.tsum_mul_le_sqrt_mul_of_tsum_sq_le`: `∑' i, x i * y i ≤ √(B * D) * F * G` if
  `∑' i, x i ^ 2 ≤ B * F ^ 2` and `∑' i, y i ^ 2 ≤ D * G ^ 2`.
-/

public section

namespace ENNReal

open scoped ENNReal

/-- **The Cauchy–Schwarz inequality** for unconditional sums in `ℝ≥0∞`, with bounds of the two sums
of squares: if `∑' i, x i ^ 2 ≤ B * F ^ 2` and `∑' i, y i ^ 2 ≤ D * G ^ 2`, then
`∑' i, x i * y i ≤ √(B * D) * F * G`. -/
theorem tsum_mul_le_sqrt_mul_of_tsum_sq_le {ι : Type*} {x y : ι → ℝ≥0∞} {B D : NNReal} {F G : ℝ≥0∞}
    (hx : ∑' i, x i ^ 2 ≤ B * F ^ 2) (hy : ∑' i, y i ^ 2 ≤ D * G ^ 2) :
    ∑' i, x i * y i ≤ NNReal.sqrt (B * D) * F * G := by
  calc ∑' i, x i * y i
      ≤ (∑' i, x i ^ 2) ^ (1 / 2 : ℝ) * (∑' i, y i ^ 2) ^ (1 / 2 : ℝ) := by
        simpa only [rpow_two] using
          inner_le_Lp_mul_Lq_tsum x y Real.HolderConjugate.two_two
    _ ≤ (B * F ^ 2) ^ (1 / 2 : ℝ) * (D * G ^ 2) ^ (1 / 2 : ℝ) := by gcongr
    _ = ((NNReal.sqrt (B * D) * F * G) ^ 2) ^ (1 / 2 : ℝ) := by
        rw [← mul_rpow_of_nonneg _ _ (by positivity), _root_.mul_pow, _root_.mul_pow, ← coe_pow,
          NNReal.sq_sqrt, coe_mul]
        congr 1
        ring
    _ = NNReal.sqrt (B * D) * F * G := by
        rw [one_div, ← rpow_two, rpow_rpow_inv two_ne_zero]

end ENNReal
