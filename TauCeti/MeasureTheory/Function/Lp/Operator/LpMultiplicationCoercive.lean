/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Coercivity of operator-valued multiplication operators on `L²`

Let `T` be an essentially bounded field of bounded operators on an inner product space `E`. If the
operators `T x` satisfy the lower bound `c ‖v‖² ≤ Re ⟪T x v, v⟫` for almost every `x` and all `v`,
then the multiplication operator `f ↦ T f` on `L²(μ; E)`
(`MeasureTheory.Lp.operatorMultiplication`) satisfies the same bound with the same constant.
Neither the sign of `c` nor completeness of `E` plays a role.

## Main declarations

* `MeasureTheory.Lp.mul_norm_sq_le_re_inner_operatorMultiplication`: the bound
  `c ‖f‖² ≤ Re ⟪T f, f⟫` on `L²`.
-/

public section

open scoped ENNReal InnerProductSpace

namespace MeasureTheory.Lp

variable {α 𝕜 E : Type*} [MeasurableSpace α] {μ : Measure α}
  [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- If `c ‖v‖² ≤ Re ⟪T x v, v⟫` for almost every `x` and all `v`, then multiplication by `T`
satisfies `c ‖f‖² ≤ Re ⟪T f, f⟫` for every `f` in `L²`. -/
theorem mul_norm_sq_le_re_inner_operatorMultiplication {T : Lp (E →L[𝕜] E) ∞ μ} {c : ℝ}
    (hT : ∀ᵐ x ∂μ, ∀ v, c * ‖v‖ ^ 2 ≤ RCLike.re ⟪T x v, v⟫_𝕜) (f : Lp E 2 μ) :
    c * ‖f‖ ^ 2 ≤ RCLike.re ⟪operatorMultiplication 2 T f, f⟫_𝕜 := by
  have hint := L2.integrable_inner (𝕜 := 𝕜) (operatorMultiplication 2 T f) f
  -- Write both sides as integrals.
  rw [← integral_norm_sq_eq_norm_sq, ← integral_const_mul, L2.inner_def, ← integral_re hint]
  -- Compare the integrands by the pointwise lower bound.
  refine integral_mono_ae (((Lp.memLp f).integrable_norm_pow two_ne_zero).const_mul c) hint.re ?_
  filter_upwards [hT, operatorMultiplication_ae T f] with x hx hf
  rw [hf]
  exact hx (f x)

end MeasureTheory.Lp
