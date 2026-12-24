/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.InnerProductSpace.Completion
import TauCeti.Algebra.Algebra.NatCast
import TauCeti.Algebra.Polynomial.Homogenize.Substitution
import TauCeti.Analysis.InnerProductSpace.Coercive
import TauCeti.Analysis.InnerProductSpace.Contraction.Cayley
import TauCeti.Analysis.InnerProductSpace.Contraction.DiscAlgebra
import TauCeti.Analysis.Normed.Operator.Completion

/-!
# Von Neumann's inequality for rational functions

If a bounded operator `A` on a complex inner product space satisfies `re ⟪A x, x⟫ ≤ 0` for all `x`,
and `|p / q| ≤ c` on the open left half-plane, then `‖p(A) q(A)⁻¹‖ ≤ c` (J. von Neumann, Math.
Nachr. **4** (1951), 258–281). This is proved on the completion of the space, with the disc-algebra
calculus of the Cayley transform `(1 + A)(1 - A)⁻¹`.

## Main statements

* `ContinuousLinearMap.norm_aeval_mul_ringInverse_le_of_re_inner_nonpos`: this inequality.
-/

public section

namespace ContinuousLinearMap

open Complex InnerProductSpace Metric Polynomial TauCeti UniformSpace

/-- If `‖ζ‖ < 1`, then `(ζ - 1) / (ζ + 1)` lies in the open left half-plane. -/
private theorem re_sub_one_div_add_one_neg {ζ : ℂ} (hζ : ‖ζ‖ < 1) :
    ((ζ - 1) / (ζ + 1)).re < 0 := by
  sorry

/-- On a complex Hilbert space, if `re ⟪A x, x⟫ ≤ 0` for all `x`, `q ≠ 0` and `|p / q| ≤ c` on the
open left half-plane, then `p(A) = F * q(A)` for an operator `F` with `‖F‖ ≤ c`. -/
private theorem exists_norm_le_mul_aeval_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →L[ℂ] H}
    (hA : ∀ x : H, (⟪A x, x⟫_ℂ).re ≤ 0) {p q : ℂ[X]} (hq : q ≠ 0) {c : ℝ}
    (hc : ∀ z : ℂ, z.re < 0 → ‖p.eval z / q.eval z‖ ≤ c) :
    ∃ F : H →L[ℂ] H, ‖F‖ ≤ c ∧ F * aeval A q = aeval A p := by
  sorry

/-- **Von Neumann's inequality for rational functions.** If `re ⟪A x, x⟫ ≤ 0` for all `x` and
`‖p.eval z / q.eval z‖ ≤ c` whenever `z.re < 0`, then `‖p(A) * Ring.inverse q(A)‖ ≤ c`. The space
need not be complete; if `q(A)` is not invertible, the left side is `0`. -/
theorem norm_aeval_mul_ringInverse_le_of_re_inner_nonpos {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℂ H] {A : H →L[ℂ] H} (hA : ∀ x : H, (⟪A x, x⟫_ℂ).re ≤ 0) (p q : ℂ[X])
    {c : ℝ} (hc : ∀ z : ℂ, z.re < 0 → ‖p.eval z / q.eval z‖ ≤ c) :
    ‖aeval A p * Ring.inverse (aeval A q)‖ ≤ c := by
  sorry

end ContinuousLinearMap
