/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-!
# Exercise 1: a sum in closed form

This file is a made-up exercise that tests the writing tools. It is not a contribution to the
library and is never filed.

## Main results

* `Nat.sum_range_six_mul_add_five`: the sum of `6 i + 5` over `i < n` is `n (3 n + 2)`.
-/

public section

namespace Nat

/-- The sum of the numbers `6 i + 5` over `i < n` is `n (3 n + 2)`. -/
theorem sum_range_six_mul_add_five (n : ℕ) :
    ∑ i ∈ Finset.range n, (6 * i + 5) = n * (3 * n + 2) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

end Nat
