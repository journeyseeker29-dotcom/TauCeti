/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ClosedForm.Basic
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# The maximal accretive operator of an accretive form

Let `j : V →L[𝕜] H` be an injective continuous linear map with dense range from a Hilbert space `V`
into an inner-product space `H`, and `q` a bounded sesquilinear form on `V`, not assumed Hermitian,
with **Gårding's inequality** `c * ‖u‖ ^ 2 ≤ re (q u u) + ω * ‖j u‖ ^ 2`, `0 < c`.

If `q` is **accretive**, `0 ≤ re (q u u)`, Kato's first representation theorem says that exactly one
maximal accretive operator `A` in `H` is represented by `q`. Here `A` is maximal accretive if
`0 ≤ re ⟪A x, x⟫_𝕜` on its domain and `A + 1` maps its domain onto `H`, and `A` is represented by
`q` if every `x` in its domain is `j u` for some `u : V` with `q u v = ⟪A x, j v⟫_𝕜` for all
`v : V`. This `A` is `ContinuousLinearMap.closedFormOperator`. The Hermitian case, with a
self-adjoint `A`, is `ContinuousLinearMap.existsUnique_selfAdjoint_of_closed_form`, the model of the
proof below.

## Main result

* `ContinuousLinearMap.existsUnique_maximalAccretive_of_closed_form`: Kato's first representation
  theorem. If `V` is a Hilbert space, `j` is injective with dense range and `q` is accretive and
  satisfies Gårding's inequality, exactly one maximal accretive operator is represented by `q`. The
  space `H` need not be complete.

## References

* T. Kato, *Perturbation Theory for Linear Operators*, Springer (1995), Chapter VI, §2.1,
  Theorem 2.1.
-/

public section

namespace ContinuousLinearMap

open scoped InnerProductSpace

variable {𝕜 V H : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- **Kato's first representation theorem for accretive forms.** Let `j : V →L[𝕜] H` be injective
with dense range from a Hilbert space `V` into an inner-product space `H`, and let `q` be a bounded
sesquilinear form on `V` that is accretive, `0 ≤ re (q u u)`, and satisfies Gårding's inequality
`c * ‖u‖ ^ 2 ≤ re (q u u) + ω * ‖j u‖ ^ 2` with `0 < c`. Then exactly one partial linear operator
`A` in `H` is maximal accretive (`0 ≤ re ⟪A x, x⟫_𝕜` on its domain, and `x ↦ A x + x` maps the
domain onto `H`) and represented by `q` (every `x` in the domain is `j u` for some `u` with
`q u v = ⟪A x, j v⟫_𝕜` for all `v`). It is `closedFormOperator`. -/
theorem existsUnique_maximalAccretive_of_closed_form (j : V →L[𝕜] H)
    (hj : Function.Injective j) (hdense : DenseRange j)
    (q : V →L⋆[𝕜] V →L[𝕜] 𝕜) (hq : ∀ u, 0 ≤ RCLike.re (q u u)) {ω c : ℝ} (hc : 0 < c)
    (hcoercive : ∀ u, c * ‖u‖ ^ 2 ≤ RCLike.re (q u u) + ω * ‖j u‖ ^ 2) :
    ∃! A : H →ₗ.[𝕜] H, (∀ x : A.domain, 0 ≤ RCLike.re ⟪A x, (x : H)⟫_𝕜) ∧
      (Function.Surjective fun x : A.domain => A x + (x : H)) ∧
        ∀ x : A.domain, ∃ u : V, j u = (x : H) ∧ ∀ v : V, q u v = ⟪A x, j v⟫_𝕜 := by
  have hres := isResolventAt_closedFormOperator_neg j hj hdense q (z := 1)
    (isUnit_continuousLinearMapOfBilin_scalarShiftedForm_of_neg_lt_re j hc hcoercive (γ := 0)
      (by simpa using hq) (by simp))
  refine ⟨closedFormOperator j hj hdense q,
    ⟨re_inner_closedFormOperator_nonneg j hj hdense q hq, ?_,
      (le_closedFormOperator_iff j hj hdense q).1 le_rfl⟩, ?_⟩
  · simpa only [one_smul] using
      (LinearPMap.surjective_neg_smul_sub_iff_surjective_add_smul _ _).1 hres.smul_sub_surjective
  · rintro A ⟨-, hsurj, hrep⟩
    -- `A` restricts the represented operator `B`; `A + 1` is onto and `B + 1` is injective.
    exact LinearPMap.eq_of_le_of_smul_sub_surjective_of_injective
      ((le_closedFormOperator_iff j hj hdense q).2 hrep)
      ((A.surjective_neg_smul_sub_iff_surjective_add_smul (1 : 𝕜)).2
        (by simpa only [one_smul] using hsurj))
      hres.smul_sub_injective

end ContinuousLinearMap
