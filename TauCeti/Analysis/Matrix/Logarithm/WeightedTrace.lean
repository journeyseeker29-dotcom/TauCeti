/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Logarithm
public import Mathlib.Analysis.RCLike.Basic
import TauCeti.Analysis.Normed.Algebra.Logarithm.Remainder

/-!
# The weighted trace of a matrix logarithm near the identity

The trace of `D * log (1 + M)` differs from `tr (D * M)` by a term quadratic in the
Frobenius norm of `M`. The weight `D` need not be diagonal or commute with `M`.

## Main results

* `TauCeti.norm_trace_mul_log_one_add_sub_self_le`: a quadratic bound when the Frobenius norm of
  `M` is at most `1 / 2`.
-/

public section

open Matrix
open scoped Matrix.Norms.Frobenius

namespace TauCeti

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- If `‖M‖ ≤ 1 / 2`, the scalar norm of `tr (D * (log (1 + M) - M))` is at most `‖D‖ * ‖M‖²`,
where the norms of `D` and `M` are Frobenius norms. -/
theorem norm_trace_mul_log_one_add_sub_self_le (D : Matrix n n 𝕜) {M : Matrix n n 𝕜}
    (hM : ‖M‖ ≤ 2⁻¹) : ‖(D * (NormedSpace.log (1 + M) - M)).trace‖ ≤ ‖D‖ * ‖M‖ ^ 2 := by
  letI : NormedAlgebra ℚ (Matrix n n 𝕜) := .restrictScalars ℚ 𝕜 _
  -- The Frobenius topology used in the normed algebra estimate is definitionally entrywise.
  have hnorm : ‖NormedSpace.log (1 + M) - M‖ ≤ ‖M‖ ^ 2 :=
    NormedSpace.norm_log_one_add_sub_self_le hM
  exact (norm_trace_mul_le_frobenius_norm _ _).trans
    (mul_le_mul_of_nonneg_left hnorm (norm_nonneg D))

end TauCeti
