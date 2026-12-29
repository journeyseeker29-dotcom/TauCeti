/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Logarithm
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Normed.Algebra.Logarithm.Basic

/-!
# The weighted trace of a matrix logarithm near the identity

The trace of `D * log (1 + M)` differs from `tr (D * M)` by a term quadratic in the
Frobenius norm of `M`. The weight `D` need not be diagonal or commute with `M`.

## Main results

* `TauCeti.norm_trace_mul_log_one_add_sub_le`: a quadratic bound with coefficient `3 / 2` when
  the Frobenius norm of `M` is at most `1 / 2`.
-/

public section

open Matrix
open scoped Matrix.Norms.Frobenius

namespace TauCeti

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- If `‖M‖ ≤ 1 / 2`, then `tr (D * (log (1 + M) - M))` has norm at most
`(3 / 2) * ‖D‖ * ‖M‖²`, in the Frobenius norm. -/
theorem norm_trace_mul_log_one_add_sub_le (D : Matrix n n 𝕜) {M : Matrix n n 𝕜}
    (hM : ‖M‖ ≤ 2⁻¹) :
    ‖(D * (NormedSpace.log (1 + M) - M)).trace‖ ≤ (3 / 2) * ‖D‖ * ‖M‖ ^ 2 := by
  obtain ⟨R, hlog, hR⟩ := NormedSpace.exists_log_one_add_eq_add_mul (𝕂 := 𝕜) hM
  replace hlog : NormedSpace.log (1 + M) = M - (2⁻¹ : 𝕜) • (M * M) + M * R := hlog
  have hremainder : NormedSpace.log (1 + M) - M = -((2⁻¹ : 𝕜) • (M * M)) + M * R := by
    rw [hlog]
    abel
  have hnorm : ‖NormedSpace.log (1 + M) - M‖ ≤ (3 / 2) * ‖M‖ ^ 2 := by
    rw [hremainder]
    calc
      _ ≤ ‖-((2⁻¹ : 𝕜) • (M * M))‖ + ‖M * R‖ := norm_add_le _ _
      _ ≤ (2 : ℝ)⁻¹ * (‖M‖ * ‖M‖) + ‖M‖ * (2 * ‖M‖ ^ 2) := by
        rw [norm_neg, norm_smul, norm_inv, RCLike.norm_two]
        exact add_le_add (mul_le_mul_of_nonneg_left (norm_mul_le M M) (by positivity))
          ((norm_mul_le M R).trans (mul_le_mul_of_nonneg_left hR (norm_nonneg M)))
      _ ≤ (3 / 2) * ‖M‖ ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_right hM (sq_nonneg ‖M‖)]
  calc
    _ ≤ ‖D‖ * ‖NormedSpace.log (1 + M) - M‖ := norm_trace_mul_le_frobenius_norm _ _
    _ ≤ ‖D‖ * ((3 / 2) * ‖M‖ ^ 2) := mul_le_mul_of_nonneg_left hnorm (norm_nonneg D)
    _ = _ := by ring

end TauCeti
