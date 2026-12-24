/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication
import TauCeti.MeasureTheory.Function.L2Space.Integral

/-!
# Pointwise bounds for multiplication by an operator-valued function

Let `A` be an essentially bounded operator-valued function. Bounds on the operators `A x` that hold
for almost every `x` pass to the multiplication operator `MeasureTheory.Lp.operatorMultiplication`.

## Main results

* `MeasureTheory.Lp.norm_operatorMultiplication_apply_le_of_ae_norm_le`: if `‖A x‖ ≤ C` for almost
  every `x`, then `‖A f‖ ≤ C ‖f‖` in `Lᵖ`.
* `MeasureTheory.Lp.mul_norm_sq_le_re_inner_operatorMultiplication_of_ae`: if
  `c ‖ξ‖² ≤ Re ⟪A x ξ, ξ⟫` for almost every `x` and all `ξ`, then `c ‖f‖² ≤ Re ⟪A f, f⟫` in `L²`.
-/

public section

open scoped ENNReal InnerProductSpace

namespace MeasureTheory.Lp

variable {α 𝕜 E F : Type*} [MeasurableSpace α] {μ : Measure α}

/-- If `‖A x‖ ≤ C` for almost every `x`, then multiplication by `A` increases the `Lᵖ` norm at most
by the factor `C`. -/
theorem norm_operatorMultiplication_apply_le_of_ae_norm_le [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {A : Lp (E →L[𝕜] F) ∞ μ} {C : ℝ} (hA : ∀ᵐ x ∂μ, ‖A x‖ ≤ C)
    (f : Lp E p μ) : ‖operatorMultiplication p A f‖ ≤ C * ‖f‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [operatorMultiplication_ae A f, hA] with x hx hAx
  rw [hx]
  exact ContinuousLinearMap.le_of_opNorm_le _ hAx _

/-- If `c ‖ξ‖² ≤ Re ⟪A x ξ, ξ⟫` for almost every `x` and all `ξ`, then multiplication by `A` on `L²`
satisfies `c ‖f‖² ≤ Re ⟪A f, f⟫`. The real number `c` may have any sign. -/
theorem mul_norm_sq_le_re_inner_operatorMultiplication_of_ae [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {A : Lp (E →L[𝕜] E) ∞ μ} {c : ℝ}
    (hA : ∀ᵐ x ∂μ, ∀ ξ : E, c * ‖ξ‖ ^ 2 ≤ RCLike.re ⟪A x ξ, ξ⟫_𝕜) (f : Lp E 2 μ) :
    c * ‖f‖ ^ 2 ≤ RCLike.re ⟪operatorMultiplication 2 A f, f⟫_𝕜 := by
  refine L2.mul_norm_sq_le_re_inner_of_ae ?_
  filter_upwards [operatorMultiplication_ae A f, hA] with x hx hAx
  rw [hx]
  exact hAx _

end MeasureTheory.Lp
