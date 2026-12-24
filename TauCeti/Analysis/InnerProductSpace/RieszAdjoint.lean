/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The adjoint of the Fréchet--Riesz operator of a sesquilinear form

On a Hilbert space `E` over `𝕜 = ℝ` or `ℂ`, a bounded sesquilinear form `B` is represented by its
Fréchet--Riesz operator `InnerProductSpace.continuousLinearMapOfBilin B`. The adjoint of this
operator represents the adjoint form `(u, v) ↦ star (B v u)`.

## Main results

* `InnerProductSpace.adjoint_continuousLinearMapOfBilin_of_eq_star`: on a Hilbert space, if
  `B' u v = star (B v u)` for all `u v`, the adjoint of the Fréchet--Riesz operator of `B` is that
  of `B'`.

The case `𝕜 = ℝ`, `B' = B.flip` is `InnerProductSpace.adjoint_continuousLinearMapOfBilin` in
`TauCeti.Analysis.InnerProductSpace.Dual`, whose proof is the model of the one here.
-/

public section

namespace InnerProductSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

/-- **The Fréchet--Riesz operator of the adjoint form.** On a Hilbert space `E`, if
`B' u v = star (B v u)` for all `u v`, the adjoint of the Fréchet--Riesz operator of `B` is that of
`B'`. For `𝕜 = ℝ` and `B' = B.flip` this is
`InnerProductSpace.adjoint_continuousLinearMapOfBilin`. -/
theorem adjoint_continuousLinearMapOfBilin_of_eq_star (B B' : E →L⋆[𝕜] E →L[𝕜] 𝕜)
    (hB : ∀ u v, B' u v = star (B v u)) :
    (continuousLinearMapOfBilin B).adjoint = continuousLinearMapOfBilin B' := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun u v => ?_).symm
  rw [continuousLinearMapOfBilin_apply, ← inner_conj_symm u, continuousLinearMapOfBilin_apply, hB,
    RCLike.star_def]

end InnerProductSpace
