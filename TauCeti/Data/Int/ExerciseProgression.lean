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
  `(b - a) (2 n + c (a + b + 1))`, for natural numbers `a ≤ b`.
* `Int.sum_range_two_mul_ite_add_mul_succ`: the sum of the same terms with an even index
  `i < 2 m` is `m n + c m ^ 2`.
-/

public section

namespace Int

/-- Twice the sum of the arithmetic progression `n + c (i + 1)` over `i < m` is
`2 m n + c m (m + 1)`, for integers `n` and `c`. -/
theorem sum_range_add_mul_succ_mul_two (n c : ℤ) (m : ℕ) :
    (∑ i ∈ Finset.range m, (n + c * ((i : ℤ) + 1))) * 2 = 2 * m * n + c * m * (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    push_cast
    ring

/-- Twice the sum of the arithmetic progression `n + c (i + 1)` over `a ≤ i < b` is
`(b - a) (2 n + c (a + b + 1))`, for integers `n` and `c` and natural numbers `a ≤ b`. -/
theorem sum_Ico_add_mul_succ_mul_two (n c : ℤ) {a b : ℕ} (h : a ≤ b) :
    (∑ i ∈ Finset.Ico a b, (n + c * ((i : ℤ) + 1))) * 2 =
      ((b : ℤ) - a) * (2 * n + c * (a + b + 1)) := by
  rw [Finset.sum_Ico_eq_sub _ h, sub_mul, sum_range_add_mul_succ_mul_two,
    sum_range_add_mul_succ_mul_two]
  ring

/-- The sum of the terms `n + c (i + 1)` over the even indices `i < 2 m` is `m n + c m ^ 2`, for
integers `n` and `c`. -/
theorem sum_range_two_mul_ite_add_mul_succ (n c : ℤ) (m : ℕ) :
    ∑ i ∈ Finset.range (2 * m), (if i % 2 = 0 then n + c * ((i : ℤ) + 1) else 0) =
      m * n + c * m ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      ite_eq_left (Nat.mul_mod_right 2 m), ite_eq_right (by omega : ¬(2 * m + 1) % 2 = 0)]
    push_cast
    ring

end Int
