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
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
import TauCeti.Analysis.InnerProductSpace.Coercive
import TauCeti.Analysis.InnerProductSpace.Contraction.Cayley
import TauCeti.Analysis.InnerProductSpace.Contraction.DiscAlgebra
import TauCeti.Analysis.Normed.Operator.Completion

/-!
# Von Neumann's inequality for rational functions of operators with nonpositive numerical range

Let `A` be a bounded operator on a complex inner product space, not necessarily complete, with
`re ⟪A x, x⟫ ≤ 0` for all `x`, and let `p`, `q` be complex polynomials with `|p / q| ≤ c` on the
open left half-plane. Then `‖p(A) q(A)⁻¹‖ ≤ c`.

On a Hilbert space the Cayley transform `V = (1 + A)(1 - A)⁻¹` is a contraction, and `p / q`
composed with `ζ ↦ (ζ - 1) / (ζ + 1)` is a bounded rational function on the unit disc, so it lies in
the disc algebra and von Neumann's inequality applies to `V`. An incomplete space is first replaced by its
completion, as in `ContinuousLinearMap.norm_aeval_le_of_forall_norm_eq_one`.

## Main statements

* `ContinuousLinearMap.norm_aeval_apply_le_mul_norm_aeval_apply_of_re_inner_nonpos`: if `q ≠ 0`,
  then `‖p(A) x‖ ≤ c * ‖q(A) x‖` for every `x`, also when `q(A)` is not invertible.
* `ContinuousLinearMap.norm_aeval_mul_ringInverse_le_of_re_inner_nonpos`: **von Neumann's inequality
  for rational functions**, `‖p(A) * Ring.inverse q(A)‖ ≤ c`.

## References

* J. von Neumann, *Eine Spektraltheorie für allgemeine Operatoren eines unitären Raumes*,
  Math. Nachr. **4** (1951), 258–281.
-/

public section

namespace ContinuousLinearMap

open Complex Metric Polynomial TauCeti UniformSpace
open scoped InnerProductSpace

/-- On a complex Hilbert space, if `re ⟪A x, x⟫ ≤ 0` for all `x`, `q ≠ 0` and `|p / q| ≤ c` on the
open left half-plane, then `p(A) = F * q(A)` for an operator `F` with `‖F‖ ≤ c`. -/
private theorem exists_norm_le_mul_aeval_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →L[ℂ] H}
    (hA : ∀ x : H, (⟪A x, x⟫_ℂ).re ≤ 0) {p q : ℂ[X]} (hq : q ≠ 0) {c : ℝ}
    (hc : ∀ z : ℂ, z.re < 0 → ‖p.eval z / q.eval z‖ ≤ c) :
    ∃ F : H →L[ℂ] H, ‖F‖ ≤ c ∧ F * aeval A q = aeval A p := by
  set V : H →L[ℂ] H := cayleyCoord 1 (-A)
  have hV : ‖V‖ ≤ 1 := norm_cayleyCoord_one_neg_le_one_of_re_inner_nonpos hA
  have hu : IsUnit (1 + -A) := by
    simpa [← sub_eq_add_neg] using
      A.isUnit_smul_one_sub_of_re_inner_le (a := 0) (by simpa using hA) (z := 1) (by simp)
  have hVu : IsUnit (V + 1) := by
    rw [add_comm]
    exact isUnit_one_add_cayleyCoord_one (.ofNat_of_algebra (K := ℂ) two_ne_zero.isUnit) (-A)
  have hVA : V - 1 = (V + 1) * A := by
    have h : V * (1 + -A) = 1 - -A := cayleyCoord_mul_add hu
    rw [mul_add, mul_one, mul_neg, sub_neg_eq_add] at h
    rw [add_mul, one_mul, sub_eq_iff_eq_add, add_assoc, add_comm A, ← h]
    abel
  -- Substitute `(ζ - 1) / (ζ + 1)` and clear denominators.
  set n := max p.natDegree q.natDegree
  have haeval {r : ℂ[X]} (hr : r.natDegree ≤ n) :
      aeval V (r.homogSubst n !![1, -1; 1, 1]) = (V + 1) ^ n * aeval A r := by
    simpa using aeval_homogSubst_of_eq_mul hr !![1, -1; 1, 1] (x := V) (y := A)
      (by simpa [← sub_eq_add_neg] using hVA)
  have hbound : ∀ ζ ∈ ball (0 : ℂ) 1, ‖(p.homogSubst n !![1, -1; 1, 1]).eval ζ /
      (q.homogSubst n !![1, -1; 1, 1]).eval ζ‖ ≤ c := fun ζ hζ => by
    rw [mem_ball_zero_iff] at hζ
    have hζ1 : ζ + 1 ≠ 0 := add_comm 1 ζ ▸ slitPlane_ne_zero (mem_slitPlane_of_norm_lt_one hζ)
    have heval {r : ℂ[X]} (hr : r.natDegree ≤ n) : (r.homogSubst n !![1, -1; 1, 1]).eval ζ =
        (ζ + 1) ^ n * r.eval ((ζ - 1) / (ζ + 1)) := by
      simpa [← sub_eq_add_neg] using
        eval_homogSubst hr !![1, -1; 1, 1] (x := ζ) (by simpa using hζ1)
    rw [heval (le_max_left _ _), heval (le_max_right _ _),
      mul_div_mul_left _ _ (pow_ne_zero n hζ1)]
    refine hc _ ?_
    rw [← I_mul_im, show I * ((ζ - 1) / (ζ + 1)) = -(I * (1 - ζ) / (1 + ζ)) by ring, neg_im,
      im_I_mul_sub_div_add, neg_lt_zero]
    refine div_pos ?_ (normSq_pos.2 (by rwa [add_comm]))
    rw [normSq_one, normSq_eq_norm_sq, sub_pos]
    exact pow_lt_one₀ (norm_nonneg ζ) hζ two_ne_zero
  obtain ⟨f, hf, hfq⟩ := DiscAlgebra.exists_mul_aeval_coord_eq one_pos
    ((homogSubst_eq_zero_iff (le_max_right _ _) (by norm_num [Matrix.det_fin_two_of])).not.2 hq)
    hbound
  refine ⟨discAlgebraCalculus V hV f, (norm_discAlgebraCalculus_le hV f).trans hf,
    (hVu.pow n).mul_left_cancel ?_⟩
  -- `f(V)` commutes with `(V + 1) ^ n`, since both are values of the calculus.
  have hcomm : Commute (discAlgebraCalculus V hV f) ((V + 1) ^ n) := by
    simpa using (Commute.all f ((DiscAlgebra.coord 0 1 + 1) ^ n)).map (discAlgebraCalculus V hV)
  rw [← mul_assoc, ← hcomm.eq, mul_assoc, ← haeval (le_max_left _ _), ← haeval (le_max_right _ _)]
  simpa using congr(discAlgebraCalculus V hV $hfq)

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H] {A : H →L[ℂ] H}

/-- Let `A` be a bounded operator on a complex inner product space with `re ⟪A x, x⟫ ≤ 0` for all
`x`. If `q ≠ 0` and `‖p.eval z / q.eval z‖ ≤ c` whenever `z.re < 0`, then
`‖p(A) x‖ ≤ c * ‖q(A) x‖` for every `x`. Neither `q(A)` nor the values of `q` need be invertible. -/
theorem norm_aeval_apply_le_mul_norm_aeval_apply_of_re_inner_nonpos
    (hA : ∀ x : H, (⟪A x, x⟫_ℂ).re ≤ 0) {p q : ℂ[X]} (hq : q ≠ 0) {c : ℝ}
    (hc : ∀ z : ℂ, z.re < 0 → ‖p.eval z / q.eval z‖ ≤ c) (x : H) :
    ‖aeval A p x‖ ≤ c * ‖aeval A q x‖ := by
  have hA' : ∀ y : Completion H, (⟪A.completion y, y⟫_ℂ).re ≤ 0 := fun y => by
    induction y using Completion.induction_on with
    | hp => exact isClosed_le (by fun_prop) (by fun_prop)
    | ih y => simpa using hA y
  obtain ⟨F, hF, hFq⟩ := exists_norm_le_mul_aeval_eq hA' hq hc
  rw [← Completion.norm_coe, ← Completion.norm_coe (aeval A q x), ← aeval_completion_apply_coe,
    ← aeval_completion_apply_coe, ← hFq]
  exact F.le_of_opNorm_le hF _

/-- **Von Neumann's inequality for rational functions of operators with nonpositive numerical
range.** Let `A` be a bounded operator on a complex inner product space with `re ⟪A x, x⟫ ≤ 0` for
all `x`. If `‖p.eval z / q.eval z‖ ≤ c` whenever `z.re < 0`, then
`‖p(A) * Ring.inverse q(A)‖ ≤ c`. If `q(A)` is not invertible, the left side is `0`. -/
theorem norm_aeval_mul_ringInverse_le_of_re_inner_nonpos
    (hA : ∀ x : H, (⟪A x, x⟫_ℂ).re ≤ 0) (p q : ℂ[X]) {c : ℝ}
    (hc : ∀ z : ℂ, z.re < 0 → ‖p.eval z / q.eval z‖ ≤ c) :
    ‖aeval A p * Ring.inverse (aeval A q)‖ ≤ c := by
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (hc (-1) (by simp))
  rcases eq_or_ne q 0 with rfl | hq
  · simpa using hc0
  by_cases hu : IsUnit (aeval A q)
  · refine opNorm_le_bound _ hc0 fun y => ?_
    have h := norm_aeval_apply_le_mul_norm_aeval_apply_of_re_inner_nonpos hA hq hc
      (Ring.inverse (aeval A q) y)
    rwa [apply_ringInverse_apply hu] at h
  · rwa [Ring.inverse_non_unit _ hu, mul_zero, norm_zero]

-- the agreed statement: closed half-plane, no zeros of `q`, Hilbert space
example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : H →L[ℂ] H} (hA : ∀ x : H, (⟪A x, x⟫_ℂ).re ≤ 0) (p q : ℂ[X]) {c : ℝ}
    (_hq : ∀ z : ℂ, z.re ≤ 0 → q.eval z ≠ 0)
    (hc : ∀ z : ℂ, z.re ≤ 0 → ‖p.eval z / q.eval z‖ ≤ c) :
    ‖aeval A p * Ring.inverse (aeval A q)‖ ≤ c :=
  norm_aeval_mul_ringInverse_le_of_re_inner_nonpos hA p q fun z hz => hc z hz.le

-- the resolvent bound `‖(A - 1)⁻¹‖ ≤ 1`
example (hA : ∀ x : H, (⟪A x, x⟫_ℂ).re ≤ 0) : ‖Ring.inverse (A - 1)‖ ≤ 1 := by
  have h := norm_aeval_mul_ringInverse_le_of_re_inner_nonpos hA 1 (X - C 1) (c := 1) fun z hz => by
    have h1 : 1 ≤ ‖z - 1‖ := by
      have := (abs_le.1 (abs_re_le_norm (z - 1))).1
      simp only [sub_re, one_re] at this
      linarith
    simpa using inv_le_one_of_one_le₀ h1
  simpa using h

-- a cancelled zero on the boundary: `X / X` with `A = 0`
example (x : H) : ‖aeval (0 : H →L[ℂ] H) X x‖ ≤ 1 * ‖aeval (0 : H →L[ℂ] H) X x‖ :=
  norm_aeval_apply_le_mul_norm_aeval_apply_of_re_inner_nonpos (by simp) (p := X) (q := X) X_ne_zero
    (fun z hz => by rw [div_self (by rw [eval_X]; rintro rfl; simp at hz)]; simp) x

#check @DiscAlgebra.exists_mul_aeval_coord_eq
#check @norm_aeval_apply_le_mul_norm_aeval_apply_of_re_inner_nonpos
#check @norm_aeval_mul_ringInverse_le_of_re_inner_nonpos

end ContinuousLinearMap
