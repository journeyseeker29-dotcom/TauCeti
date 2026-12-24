/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

/-!
# Exercise 2: sums of an arithmetic progression of integers

This file is a made-up exercise that tests the writing tools. It is not a contribution to the
library and is never filed.

## Main results

* `Int.sum_range_add_mul_succ_mul_two`: twice the sum of the terms `n + c (i + 1)` over `i < m` is
  `2 m n + c m (m + 1)`, for integers `n` and `c`.
* `Int.sum_Ico_add_mul_succ_mul_two`: twice the sum of the same terms over `a ≤ i < b` is
  `(b - a) (2 n + c (a + b + 1))`.
* `Int.sum_range_two_mul_ite_add_mul_succ`: the sum of the terms with an even index `i < 2 m` is
  `m n + c m ^ 2`.
-/

public section

namespace Int

/-- Twice the sum of the arithmetic progression `n + c (i + 1)` over `i < m` is
`2 m n + c m (m + 1)`, for integers `n` and `c`. -/
theorem sum_range_add_mul_succ_mul_two (n c : ℤ) (m : ℕ) :
    (∑ i ∈ Finset.range m, (n + c * ((i : ℤ) + 1))) * 2 = 2 * m * n + c * m * (m + 1) := by
  sorry

/-- Twice the sum of the arithmetic progression `n + c (i + 1)` over `a ≤ i < b` is 
`(b - a) (2 n + c (a + b + 1))`, for integers `n` and `c` and natural numbers `a ≤ b`. -/
theorem sum_Ico_add_mul_succ_mul_two (n c : ℤ) {a b : ℕ} (h : a ≤ b) :
    (∑ i ∈ Finset.Ico a b, (n + c * ((i : ℤ) + 1))) * 2 =
      ((b : ℤ) - a) * (2 * n + c * (a + b + 1)) := by
  sorry

/-- The sum of the terms `n + c (i + 1)` of the arithmetic progression with an even index
`i < 2 m` is `m n + c m ^ 2`, for integers `n` and `c`. -/
theorem sum_range_two_mul_ite_add_mul_succ (n c : ℤ) (m : ℕ) :
    ∑ i ∈ Finset.range (2 * m), (if i % 2 = 0 then n + c * ((i : ℤ) + 1) else 0) =
      m * n + c * m ^ 2 := by
  sorry

end Int
