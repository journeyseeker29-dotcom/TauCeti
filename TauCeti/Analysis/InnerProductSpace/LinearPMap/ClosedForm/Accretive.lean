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

## Main results

* `ContinuousLinearMap.isUnit_continuousLinearMapOfBilin_scalarShiftedForm_of_neg_lt_re`: under
  Gårding's inequality on a Hilbert space `V`, if `γ * ‖j u‖ ^ 2 ≤ re (q u u)`, the shifted form
  `scalarShiftedForm j q z` has invertible Fréchet--Riesz operator for every `z` with `-γ < re z`.
* `ContinuousLinearMap.existsUnique_accretive_of_closed_form`: Kato's first representation theorem.
  If `V` is a Hilbert space, `j` is injective with dense range and `q` is accretive and satisfies
  Gårding's inequality, exactly one maximal accretive operator is represented by `q`. The space `H`
  need not be complete.

## References

* T. Kato, *Perturbation Theory for Linear Operators*, Springer (1995), Chapter VI, §2.1,
  Theorem 2.1.
-/

public section

namespace ContinuousLinearMap

open scoped InnerProductSpace

variable {𝕜 V H : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [CompleteSpace V]

/-- **Invertibility on a half-plane.** Let `V` be a Hilbert space and let `q` satisfy Gårding's
inequality `c * ‖u‖ ^ 2 ≤ re (q u u) + ω * ‖j u‖ ^ 2` with `0 < c`. If
`γ * ‖j u‖ ^ 2 ≤ re (q u u)` for all `u`, then for every `z` with `-γ < re z`, also when
`re z < ω`, the Fréchet--Riesz operator of `scalarShiftedForm j q z` is a unit. -/
theorem isUnit_continuousLinearMapOfBilin_scalarShiftedForm_of_neg_lt_re
    [SeminormedAddCommGroup H] [InnerProductSpace 𝕜 H] (j : V →L[𝕜] H)
    {q : V →L⋆[𝕜] V →L[𝕜] 𝕜} {z : 𝕜} {ω γ c : ℝ} (hc : 0 < c)
    (hcoercive : ∀ u, c * ‖u‖ ^ 2 ≤ RCLike.re (q u u) + ω * ‖j u‖ ^ 2)
    (hγ : ∀ u, γ * ‖j u‖ ^ 2 ≤ RCLike.re (q u u)) (hz : -γ < RCLike.re z) :
    IsUnit (InnerProductSpace.continuousLinearMapOfBilin (scalarShiftedForm j q z)) := by
  -- With `K` as below, the shifted form is coercive with constant `c / K`.
  have hδ : 0 < RCLike.re z + γ := by linarith
  set K : ℝ := max 1 ((ω + γ) / (RCLike.re z + γ))
  have hK : 0 < K := lt_max_of_lt_left one_pos
  have hKδ : ω + γ ≤ K * (RCLike.re z + γ) := (div_le_iff₀ hδ).1 (le_max_right _ _)
  refine InnerProductSpace.isUnit_continuousLinearMapOfBilin_of_coercive _ (div_pos hc hK)
    fun u => ?_
  have hnonneg : 0 ≤ RCLike.re (q u u) - γ * ‖j u‖ ^ 2 := sub_nonneg.2 (hγ u)
  rw [re_scalarShiftedForm_self, div_mul_eq_mul_div, div_le_iff₀ hK]
  calc c * ‖u‖ ^ 2 ≤ RCLike.re (q u u) + ω * ‖j u‖ ^ 2 := hcoercive u
    _ = 1 * (RCLike.re (q u u) - γ * ‖j u‖ ^ 2) + (ω + γ) * ‖j u‖ ^ 2 := by ring
    _ ≤ K * (RCLike.re (q u u) - γ * ‖j u‖ ^ 2) + K * (RCLike.re z + γ) * ‖j u‖ ^ 2 := by
      gcongr
      exact le_max_left _ _
    _ = (RCLike.re (q u u) + RCLike.re z * ‖j u‖ ^ 2) * K := by ring

/-- **Kato's first representation theorem for accretive forms.** Let `j : V →L[𝕜] H` be injective
with dense range from a Hilbert space `V` into an inner-product space `H`, and let `q` be a bounded
sesquilinear form on `V` that is accretive, `0 ≤ re (q u u)`, and satisfies Gårding's inequality
`c * ‖u‖ ^ 2 ≤ re (q u u) + ω * ‖j u‖ ^ 2` with `0 < c`. Then exactly one partial linear operator
`A` in `H` is maximal accretive (`0 ≤ re ⟪A x, x⟫_𝕜` on its domain, and `x ↦ A x + x` maps the
domain onto `H`) and represented by `q` (every `x` in the domain is `j u` for some `u` with
`q u v = ⟪A x, j v⟫_𝕜` for all `v`). It is `closedFormOperator`. -/
theorem existsUnique_accretive_of_closed_form [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (j : V →L[𝕜] H) (hj : Function.Injective j) (hdense : DenseRange j)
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
    -- `A` is a restriction of the represented operator `B`, and `A + 1` is onto while `B + 1` is
    -- injective.
    exact LinearPMap.eq_of_le_of_smul_sub_surjective_of_injective
      ((le_closedFormOperator_iff j hj hdense q).2 hrep)
      ((A.surjective_neg_smul_sub_iff_surjective_add_smul (1 : 𝕜)).2
        (by simpa only [one_smul] using hsurj))
      hres.smul_sub_injective

end ContinuousLinearMap
