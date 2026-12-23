/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Splitting and approximating real powers in `ℝ≥0∞`

Two elementary identities for real powers of extended nonnegative reals, used to manipulate
`A_p` weight averages:

* `ENNReal.rpow_eq_mul_rpow_sub_one`: `a ^ p = a * a ^ (p - 1)` for `1 < p`.
* `ENNReal.rpow_eq_iSup_lt`: `a ^ p = ⨆ t < a, t ^ p` for `0 < p`, which reduces a bound on
  `a ^ p` to bounds on `t ^ p` for every `t < a`.
-/

public section

open scoped ENNReal

namespace ENNReal

/-- For `1 < p`, `a ^ p = a * a ^ (p - 1)` in `ℝ≥0∞`. -/
theorem rpow_eq_mul_rpow_sub_one (a : ℝ≥0∞) {p : ℝ} (hp : 1 < p) :
    a ^ p = a * a ^ (p - 1) := by
  have hp1 : 0 ≤ p - 1 := (sub_pos.2 hp).le
  have h1 : p = 1 + (p - 1) := by ring
  conv_lhs => rw [h1, rpow_add_of_nonneg (x := a) (y := 1) (z := p - 1) zero_le_one hp1, rpow_one]

/-- For `0 < p`, `a ^ p = ⨆ t < a, t ^ p` in `ℝ≥0∞`. -/
theorem rpow_eq_iSup_lt (a : ℝ≥0∞) {p : ℝ} (hp0 : 0 < p) :
    a ^ p = ⨆ (t : ℝ≥0∞) (_ : t < a), t ^ p := by
  refine le_antisymm ?_ (iSup₂_le fun t ht ↦ rpow_le_rpow ht.le hp0.le)
  refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_
  have hlt : b ^ p⁻¹ < a := by
    have := rpow_lt_rpow hb (inv_pos.2 hp0)
    rwa [← rpow_mul, mul_inv_cancel₀ hp0.ne', rpow_one] at this
  have heq : (b ^ p⁻¹) ^ p = b := by
    rw [← rpow_mul, inv_mul_cancel₀ hp0.ne', rpow_one]
  exact heq.ge.trans (le_iSup₂ (f := fun t (_ : t < a) ↦ t ^ p) (b ^ p⁻¹) hlt)

end ENNReal
