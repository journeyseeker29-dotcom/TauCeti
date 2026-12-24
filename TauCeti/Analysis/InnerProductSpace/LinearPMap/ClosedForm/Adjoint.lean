/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ClosedForm.Basic

/-!
# The adjoint of the operator of a form with Gårding's inequality

Let `j : V →L[𝕜] H` be an injective continuous linear map with dense range between Hilbert spaces
and `q` a bounded sesquilinear form on `V`, not assumed Hermitian, with **Gårding's inequality**
`c * ‖u‖ ^ 2 ≤ re (q u u) + ω * ‖j u‖ ^ 2`, `0 < c`.

## Main result

* `ContinuousLinearMap.adjoint_closedFormOperator_of_garding`: the adjoint of the operator
  represented by `q` is the operator represented by the adjoint form `(u, v) ↦ star (q v u)`.

## References

* T. Kato, *Perturbation Theory for Linear Operators*, Springer (1995), Chapter VI, Theorem 2.5.
-/

public section

namespace ContinuousLinearMap

variable {𝕜 V H : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Let `V` and `H` be Hilbert spaces, `j` injective with dense range, and let `q` satisfy Gårding's
inequality `c * ‖u‖ ^ 2 ≤ re (q u u) + ω * ‖j u‖ ^ 2` with `0 < c`. If `q' u v = star (q v u)` for
all `u v`, then the adjoint of the operator represented by `q` is the operator represented by
`q'`. -/
theorem adjoint_closedFormOperator_of_garding (j : V →L[𝕜] H) (hj : Function.Injective j)
    (hdense : DenseRange j) (q q' : V →L⋆[𝕜] V →L[𝕜] 𝕜) {ω c : ℝ} (hc : 0 < c)
    (hcoercive : ∀ u, c * ‖u‖ ^ 2 ≤ RCLike.re (q u u) + ω * ‖j u‖ ^ 2)
    (hq : ∀ u v, q' u v = star (q v u)) :
    (closedFormOperator j hj hdense q).adjoint = closedFormOperator j hj hdense q' :=
  adjoint_closedFormOperator j hj hdense q q' hq (z := ω) <| by
    rw [scalarShiftedForm_ofReal]
    exact isUnit_continuousLinearMapOfBilin_shiftedForm j hc le_rfl hcoercive

end ContinuousLinearMap
