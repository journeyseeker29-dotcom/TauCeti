/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.LinearAlgebra.LinearPMap
import TauCeti.Analysis.InnerProductSpace.Coercive

/-!
# Shifts of a partial linear map on an inner-product space

For a partial linear map `A` on an inner-product space over `ℝ` or `ℂ` and a scalar `z`, a lower
bound for the quadratic form of `A` at a vector gives a lower bound for the norm of the shift
`z • x - A x`.

## Main results

* `LinearPMap.sub_re_mul_norm_le_norm_smul_sub`: if `γ ‖x‖ ^ 2 ≤ re ⟪A x, x⟫` at a vector `x` of
  the domain of `A`, then `(γ - re z) ‖x‖ ≤ ‖z • x - A x‖` for every scalar `z`.
-/

public section

open scoped InnerProductSpace

namespace LinearPMap

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- **A lower bound for a scalar shift.** If `γ ‖x‖ ^ 2 ≤ re ⟪A x, x⟫` at a vector `x` of the
domain of `A`, then `(γ - re z) ‖x‖ ≤ ‖z • x - A x‖` for every scalar `z`. -/
theorem sub_re_mul_norm_le_norm_smul_sub {A : E →ₗ.[𝕜] E} {γ : ℝ} {x : A.domain}
    (hx : γ * ‖(x : E)‖ ^ 2 ≤ RCLike.re ⟪A x, (x : E)⟫_𝕜) (z : 𝕜) :
    (γ - RCLike.re z) * ‖(x : E)‖ ≤ ‖z • (x : E) - A x‖ := by
  rw [norm_sub_rev (z • (x : E))]
  refine TauCeti.mul_norm_le_norm_of_mul_norm_sq_le_re_inner (𝕜 := 𝕜) ?_
  simp only [inner_sub_left, _root_.map_sub, inner_smul_left, RCLike.mul_re, RCLike.conj_re,
    inner_self_eq_norm_sq, inner_self_im, mul_zero, sub_zero]
  linarith

end LinearPMap
