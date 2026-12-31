/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Approximation.Rational.Braess.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.NumberTheory.ZetaValues
import TauCeti.Analysis.Approximation.Rational.AbsLowerBound

/-!
# Braess's upper bound for the rational approximation of `|x|`

For `n ≥ 3`, the absolute value on `[-1, 1]` is approximated by a rational function of type
`(n + 1, n)` within `6 n exp (-π √n + 7)`.

## Main statements

* `TauCeti.abs_mul_braessAuxPoly_neg_div_le`: the estimate for Braess's auxiliary product.
* `TauCeti.infDist_abs_rationalSet_le`: Braess's upper bound.

## References

* D. Braess, *Nonlinear Approximation Theory*, Springer, 1986, Chapter V, §5E, (5.52), (5.68),
  pp. 153–157.
-/

public section

noncomputable section

open Finset Polynomial Real Set Filter Topology MeasureTheory

namespace TauCeti

/-! ### The logarithmic kernel -/

/-- The negative logarithm of the ratio associated with a logarithmic distance `y > 0`. -/
private def bLog (y : ℝ) : ℝ := log (1 + exp (-y)) - log (1 - exp (-y))

private lemma bLog_eq {y : ℝ} (hy : 0 < y) :
    bLog y = log ((1 + exp (-y)) / (1 - exp (-y))) := by
  have h1 : exp (-y) < 1 := exp_lt_one_iff.2 (neg_neg_of_pos hy)
  rw [bLog, log_div (by positivity) (by linarith)]

private lemma bLog_nonneg {y : ℝ} (hy : 0 < y) : 0 ≤ bLog y := by
  have h1 : exp (-y) < 1 := exp_lt_one_iff.2 (neg_neg_of_pos hy)
  rw [bLog, sub_nonneg]
  exact log_le_log (by linarith) (by linarith [exp_pos (-y)])

private lemma bLog_antitone {y z : ℝ} (hy : 0 < y) (hyz : y ≤ z) : bLog z ≤ bLog y := by
  have hz : 0 < z := hy.trans_le hyz
  have he : exp (-z) ≤ exp (-y) := exp_le_exp.2 (neg_le_neg hyz)
  have h1 : exp (-y) < 1 := exp_lt_one_iff.2 (neg_neg_of_pos hy)
  unfold bLog
  have := log_le_log (show 0 < 1 + exp (-z) by positivity)
    (show 1 + exp (-z) ≤ 1 + exp (-y) by linarith)
  have := log_le_log (show 0 < 1 - exp (-y) by linarith)
    (show 1 - exp (-y) ≤ 1 - exp (-z) by linarith)
  linarith

/-- Comparison of `y` with the hyperbolic tangent of `y / 2`, written in exponentials. -/
private lemma bLog_lower {y : ℝ} (hy : 0 < y) : log 2 - log y ≤ bLog y := by
  -- The function `x cosh x - sinh x` is nonnegative for `x ≥ 0`.
  let F : ℝ → ℝ := fun x ↦ x * (exp x + exp (-x)) - (exp x - exp (-x))
  have hF (x : ℝ) : HasDerivAt F (x * (exp x - exp (-x))) x := by
    have h1 := (hasDerivAt_id x).mul ((hasDerivAt_exp x).add ((hasDerivAt_neg x).exp))
    have h2 := (hasDerivAt_exp x).sub ((hasDerivAt_neg x).exp)
    convert h1.sub h2 using 1 <;> first | rfl | (simp only [id, Pi.add_apply]; ring)
  have hmono : MonotoneOn F (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_iff_continuousAt.2 fun x ↦ (hF x).continuousAt).continuousOn
    · exact fun x _ ↦ (hF x).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx0 : 0 ≤ x := interior_subset hx
      rw [(hF x).deriv]
      exact mul_nonneg hx0 (sub_nonneg.2 (exp_le_exp.2 (by linarith)))
  have hx : 0 ≤ y / 2 := by linarith
  have h := hmono (show (0 : ℝ) ∈ Ici 0 from le_rfl) hx hx
  simp only [F, zero_mul, exp_zero, sub_self, sub_zero] at h
  -- Multiply the inequality by `exp (-y / 2)`.
  have he1 : exp (y / 2) * exp (-(y / 2)) = 1 := by rw [← exp_add]; simp
  have he2 : exp (-(y / 2)) * exp (-(y / 2)) = exp (-y) := by
    rw [← exp_add]; congr 1; ring
  have hm := mul_le_mul_of_nonneg_right h (exp_pos (-(y / 2))).le
  have hineq : 1 - exp (-y) ≤ y / 2 * (1 + exp (-y)) := by
    nlinarith [he1, he2, hm]
  have h1 : exp (-y) < 1 := exp_lt_one_iff.2 (neg_neg_of_pos hy)
  rw [bLog_eq hy, ← log_div (by norm_num) hy.ne']
  apply log_le_log (by positivity)
  rw [div_le_div_iff₀ hy (by linarith)]
  linarith

private lemma bLog_le_log {y : ℝ} (hy : 0 < y) : bLog y ≤ log (1 + 2 / y) := by
  let F : ℝ → ℝ := fun x ↦ (x + 1) * (exp x - exp (-x)) - x * (exp x + exp (-x))
  have hF (x : ℝ) : HasDerivAt F ((exp x - exp (-x)) + 2 * x * exp (-x)) x := by
    have hn : HasDerivAt (fun x : ℝ ↦ exp (-x)) (-exp (-x)) x := by
      simpa using (hasDerivAt_neg x).exp
    have h1 := ((hasDerivAt_id x).add_const 1).mul ((hasDerivAt_exp x).sub hn)
    have h2 := (hasDerivAt_id x).mul ((hasDerivAt_exp x).add hn)
    convert h1.sub h2 using 1 <;> first | rfl | (simp only [id, Pi.add_apply, Pi.sub_apply]; ring)
  have hmono : MonotoneOn F (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_iff_continuousAt.2 fun x ↦ (hF x).continuousAt).continuousOn
    · exact fun x _ ↦ (hF x).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx0 : 0 ≤ x := interior_subset hx
      rw [(hF x).deriv]
      have hx' : 0 ≤ exp x - exp (-x) := sub_nonneg.2 (exp_le_exp.2 (by linarith))
      positivity
  have hx : 0 ≤ y / 2 := by linarith
  have h := hmono (show (0 : ℝ) ∈ Ici 0 from le_rfl) hx hx
  simp only [F, exp_zero, sub_self, mul_zero, add_zero, zero_mul, sub_zero] at h
  have hm := mul_le_mul_of_nonneg_right h (exp_pos (-(y / 2))).le
  have he1 : exp (y / 2) * exp (-(y / 2)) = 1 := by rw [← exp_add]; simp
  have he2 : exp (-(y / 2)) * exp (-(y / 2)) = exp (-y) := by
    rw [← exp_add]; congr 1; ring
  have hineq : y / 2 * (1 + exp (-y)) ≤ (y / 2 + 1) * (1 - exp (-y)) := by
    nlinarith [he1, he2, hm]
  have h1 : exp (-y) < 1 := exp_lt_one_iff.2 (neg_neg_of_pos hy)
  rw [bLog_eq hy, show 1 + 2 / y = (y + 2) / y by field_simp]
  rw [div_le_div_iff₀ (by linarith) hy]
  linarith

/-- On ` (0, π] `, removing the logarithmic singularity leaves a quantity between `log 2` and
`log 2 + 1`. -/
private lemma bLog_upper {y : ℝ} (hy : 0 < y) (hyπ : y ≤ π) :
    bLog y ≤ log 2 + 1 - log y := by
  have h := bLog_le_log hy
  have hπ := pi_lt_d2
  have he := exp_one_gt_d9
  have hbound : y + 2 ≤ 2 * exp 1 := by linarith
  have h2 : log (1 + 2 / y) = log (y + 2) - log y := by
    rw [show 1 + 2 / y = (y + 2) / y by field_simp, log_div (by positivity) hy.ne']
  have h3 : log (y + 2) ≤ log (2 * exp 1) := log_le_log (by positivity) hbound
  rw [log_mul (by norm_num) (exp_pos 1).ne', log_exp] at h3
  linarith

private lemma bLog_pi_le : bLog π ≤ 1 / 2 := by
  have he : 2 < exp 1 := exp_one_gt_two
  have h3 : 8 < exp 3 := by
    have : exp 3 = exp 1 * exp 1 * exp 1 := by
      rw [← exp_add, ← exp_add]; norm_num
    rw [this]
    nlinarith [mul_pos (exp_pos 1) (exp_pos 1)]
  have hπ : 8 < exp π := h3.trans (exp_lt_exp.2 pi_gt_three)
  have hneg : exp (-π) < 1 / 8 := by
    rw [exp_neg, inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) hπ
  rw [bLog_eq pi_pos]
  have hratio : (1 + exp (-π)) / (1 - exp (-π)) ≤ 9 / 7 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hlog := log_le_sub_one_of_pos (show (0 : ℝ) < 9 / 7 by norm_num)
  have := log_le_log (show 0 < (1 + exp (-π)) / (1 - exp (-π)) by
    apply div_pos <;> linarith [exp_pos (-π)]) hratio
  linarith

/-! ### The nodes -/

private def bRho (n : ℕ) (z : ℝ) : ℝ := 1 - z / (2 * n)

private def bQ (n : ℕ) (z : ℝ) : ℝ := z - z ^ 2 / (4 * n)

private lemma bQ_braessZ {n : ℕ} (hn : 0 < n) {k : ℕ} (hk : k ≤ n) :
    bQ n (braessZ n k) = k := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hk0 : (0 : ℝ) ≤ (n : ℝ) - k := sub_nonneg.2 (Nat.cast_le.2 hk)
  have hs : √((n : ℝ) * ((n : ℝ) - k)) ^ 2 = (n : ℝ) * ((n : ℝ) - k) :=
    sq_sqrt (mul_nonneg hn0.le hk0)
  unfold bQ braessZ
  field_simp
  nlinarith [hs]

private lemma braessZ_zero (n : ℕ) : braessZ n 0 = 0 := by
  simp [braessZ, sqrt_mul, sqrt_sq_eq_abs]

private lemma braessZ_self (n : ℕ) : braessZ n n = 2 * n := by
  simp [braessZ]

private lemma braessZ_lt_succ {n k : ℕ} (hn : 0 < n) (hk : k < n) :
    braessZ n k < braessZ n (k + 1) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hlt : (n : ℝ) * ((n : ℝ) - (k + 1 : ℕ)) < (n : ℝ) * ((n : ℝ) - k) := by
    push_cast
    nlinarith
  have hnon : 0 ≤ (n : ℝ) * ((n : ℝ) - (k + 1 : ℕ)) := by
    apply mul_nonneg hn0.le
    have : ((k + 1 : ℕ) : ℝ) ≤ n := Nat.cast_le.2 hk
    linarith
  have := sqrt_lt_sqrt hnon hlt
  unfold braessZ
  linarith

private lemma braessZ_mono {n i j : ℕ} (hi : i ≤ j) (hj : j ≤ n) :
    braessZ n i ≤ braessZ n j := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : (i : ℝ) ≤ j := Nat.cast_le.2 hi
  have h2 : (0 : ℝ) ≤ (n : ℝ) - j := sub_nonneg.2 (Nat.cast_le.2 hj)
  have : √((n : ℝ) * ((n : ℝ) - j)) ≤ √((n : ℝ) * ((n : ℝ) - i)) :=
    sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith) hn0)
  unfold braessZ
  linarith

/-- Every interval between consecutive nodes has length at most `2 √n`. -/
private lemma braessZ_succ_sub_le {n k : ℕ} (hn : 0 < n) (hk : k < n) :
    braessZ n (k + 1) - braessZ n k ≤ 2 * √n := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hk1 : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
  set A := √((n : ℝ) * ((n : ℝ) - k))
  set B := √((n : ℝ) * ((n : ℝ) - (k + 1 : ℕ)))
  have hA : A ^ 2 = (n : ℝ) * ((n : ℝ) - k) := sq_sqrt (by nlinarith)
  have hB : B ^ 2 = (n : ℝ) * ((n : ℝ) - (k + 1 : ℕ)) := by
    apply sq_sqrt
    push_cast
    nlinarith
  have hB0 : 0 ≤ B := sqrt_nonneg _
  have hA0 : 0 ≤ A := sqrt_nonneg _
  have hsn : √(n : ℝ) ^ 2 = n := sq_sqrt hn0.le
  have hsn0 : 0 ≤ √(n : ℝ) := sqrt_nonneg _
  -- If `A > B + √n`, then `A² > B² + n`, contradicting `A² = B² + n`.
  by_contra! hcon
  have hd : B + √(n : ℝ) < A := by
    unfold braessZ at hcon
    change 2 * n - 2 * B - (2 * n - 2 * A) > 2 * √(n : ℝ) at hcon
    linarith
  have hsq : (B + √(n : ℝ)) ^ 2 < A ^ 2 := by
    nlinarith [add_nonneg hB0 hsn0]
  push_cast at hB
  nlinarith [mul_nonneg hB0 hsn0]

private lemma integral_normalize (f : ℝ → ℝ) {l r : ℝ} (hlr : l < r) :
    (∫ z in l..r, f z) = (r - l) * ∫ t in (0 : ℝ)..1, f (l + (r - l) * t) := by
  have hc : r - l ≠ 0 := sub_ne_zero.2 hlr.ne'
  have h := intervalIntegral.smul_integral_comp_add_mul (a := (0 : ℝ)) (b := 1)
    (f := f) (r - l) l
  simp only [smul_eq_mul, mul_zero, add_zero, mul_one, add_sub_cancel] at h
  exact h.symm

/-- The normalized density of a cell is `1 + c (1 - 2 t)`, with `0 ≤ c ≤ 1`. -/
private lemma cell_density {n k : ℕ} (hn : 0 < n) (hk : k < n) (t : ℝ) :
    (braessZ n (k + 1) - braessZ n k) *
        bRho n (braessZ n k + (braessZ n (k + 1) - braessZ n k) * t) =
      1 + (braessZ n (k + 1) - braessZ n k) ^ 2 / (4 * n) * (1 - 2 * t) := by
  let l := braessZ n k
  let r := braessZ n (k + 1)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have h1 := bQ_braessZ hn hk.le
  have h2 := bQ_braessZ hn (show k + 1 ≤ n from hk)
  change bQ n l = k at h1
  change bQ n r = ((k + 1 : ℕ) : ℝ) at h2
  push_cast at h2
  change (r - l) * bRho n (l + (r - l) * t) = 1 + (r - l) ^ 2 / (4 * n) * (1 - 2 * t)
  unfold bQ at h1 h2
  unfold bRho
  field_simp at h1 h2 ⊢
  nlinarith [h1, h2]

private lemma cell_curvature_le_one {n k : ℕ} (hn : 0 < n) (hk : k < n) :
    (braessZ n (k + 1) - braessZ n k) ^ 2 / (4 * n) ≤ 1 := by
  have h := cell_density hn hk 1
  have hr : braessZ n (k + 1) ≤ 2 * n := by
    rw [← braessZ_self n]
    exact braessZ_mono (show k + 1 ≤ n from hk) le_rfl
  have hl := braessZ_lt_succ hn hk
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hρ : 0 ≤ bRho n (braessZ n (k + 1)) := by
    unfold bRho
    rw [sub_nonneg, div_le_one (by positivity)]
    exact hr
  have hmul := mul_nonneg (sub_nonneg.2 hl.le) hρ
  simp only [mul_one, add_sub_cancel] at h
  linarith

/-! ### Trapezoidal inequalities for exponential kernels -/

private def bKernel (b v z : ℝ) : ℝ := exp (-(b * |z - v|)) + exp (-(b * (z + v)))

private lemma integral_exp_linear {s : ℝ} (hs : s ≠ 0) (A B : ℝ) :
    (∫ t in (0 : ℝ)..1, (A + B * t) * exp (-s * t)) =
      -(A + B) * exp (-s) / s - B * exp (-s) / s ^ 2 + A / s + B / s ^ 2 := by
  let F : ℝ → ℝ := fun t ↦ -((A + B * t) / s + B / s ^ 2) * exp (-s * t)
  have hF (t : ℝ) : HasDerivAt F ((A + B * t) * exp (-s * t)) t := by
    have h1 : HasDerivAt (fun t : ℝ ↦ -((A + B * t) / s + B / s ^ 2)) (-(B / s)) t := by
      simpa using ((((hasDerivAt_id t).const_mul B).const_add A).div_const s).add_const
        (B / s ^ 2) |>.neg
    have h2 : HasDerivAt (fun t : ℝ ↦ exp (-s * t)) (exp (-s * t) * (-s)) t := by
      simpa using ((hasDerivAt_id t).const_mul (-s)).exp
    convert h1.mul h2 using 1
    field_simp
    ring
  have hint : IntervalIntegrable (fun t : ℝ ↦ (A + B * t) * exp (-s * t)) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦ (A + B * t) * exp (-s * t)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF t) hint]
  simp only [F, mul_one, mul_zero, add_zero, exp_zero, mul_one]
  ring

private lemma integral_linear_weight (c A B : ℝ) :
    (∫ t in (0 : ℝ)..1, (1 + c * (1 - 2 * t)) * (A + B * t)) =
      A + B * (1 / 2 - c / 6) := by
  let F : ℝ → ℝ := fun t ↦
    (1 + c) * A * t + ((1 + c) * B - 2 * c * A) * t ^ 2 / 2 - 2 * c * B * t ^ 3 / 3
  have hF (t : ℝ) : HasDerivAt F ((1 + c * (1 - 2 * t)) * (A + B * t)) t := by
    have h1 := (hasDerivAt_id t).const_mul ((1 + c) * A)
    have h2 := (((hasDerivAt_id t).pow 2).const_mul ((1 + c) * B - 2 * c * A)).div_const 2
    have h3 := (((hasDerivAt_id t).pow 2).mul (hasDerivAt_id t))
    dsimp [F]
    convert ((h1.add h2).sub ((((hasDerivAt_pow 3 t).const_mul (2 * c * B))).div_const 3)) using 1
    simp only [id]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF t)
    ((by fun_prop : Continuous fun t : ℝ ↦ (1 + c * (1 - 2 * t)) * (A + B * t)).intervalIntegrable _ _)]
  simp only [F]
  ring

private lemma weighted_integral_right {s c : ℝ} (hs : 0 < s) (hc0 : 0 ≤ c) (hcs : c ≤ s / 2) :
    (∫ t in (0 : ℝ)..1, (1 + c * (1 - 2 * t)) * exp (-s * t)) ≤
      (1 + exp (-s)) / 2 := by
  -- The difference between the trapezoid and the integral is a nonnegative multiple of
  -- `∫ t (1 - t) exp (-s t) dt`.
  let V := ∫ t in (0 : ℝ)..1, (1 - 2 * t) * exp (-s * t)
  have hV : 0 ≤ V := by
    let F : ℝ → ℝ := fun t ↦ (t - t ^ 2) * exp (-s * t)
    have hF (t : ℝ) : HasDerivAt F
        ((1 - 2 * t) * exp (-s * t) - s * ((t - t ^ 2) * exp (-s * t))) t := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t - t ^ 2) (1 - 2 * t) t := by
        simpa using (hasDerivAt_id t).sub (hasDerivAt_pow 2 t)
      have h2 : HasDerivAt (fun t : ℝ ↦ exp (-s * t)) (exp (-s * t) * (-s)) t := by
        simpa using ((hasDerivAt_id t).const_mul (-s)).exp
      convert h1.mul h2 using 1
      ring
    have hi1 : IntervalIntegrable (fun t : ℝ ↦ (1 - 2 * t) * exp (-s * t)) volume 0 1 :=
      (by fun_prop : Continuous fun t : ℝ ↦ (1 - 2 * t) * exp (-s * t)).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun t : ℝ ↦ s * ((t - t ^ 2) * exp (-s * t))) volume 0 1 :=
      (by fun_prop : Continuous fun t : ℝ ↦ s * ((t - t ^ 2) * exp (-s * t))).intervalIntegrable _ _
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF t) (hi1.sub hi2)
    rw [intervalIntegral.integral_sub hi1 hi2] at heq
    simp only [F] at heq
    have hpos : 0 ≤ ∫ t in (0 : ℝ)..1, s * ((t - t ^ 2) * exp (-s * t)) := by
      apply intervalIntegral.integral_nonneg (by norm_num)
      intro t ht
      have : 0 ≤ t - t ^ 2 := by nlinarith [ht.1, ht.2]
      positivity
    simp only [zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, sub_self, zero_mul,
      one_pow] at heq
    dsimp [V]
    linarith
  -- Express both integrals through the elementary antiderivative.
  have hU := integral_exp_linear hs.ne' 1 0
  have hV' := integral_exp_linear hs.ne' 1 (-2)
  have hW := integral_exp_linear hs.ne' (1 + c) (-2 * c)
  have hW' : (∫ t in (0 : ℝ)..1, (1 + c * (1 - 2 * t)) * exp (-s * t)) =
      ∫ t in (0 : ℝ)..1, ((1 + c) + (-2 * c) * t) * exp (-s * t) := by
    apply intervalIntegral.integral_congr
    intro t _
    ring
  rw [hW', hW]
  dsimp [V] at hV
  have hVeq : (∫ t in (0 : ℝ)..1, (1 - 2 * t) * exp (-s * t)) =
      ∫ t in (0 : ℝ)..1, (1 + (-2) * t) * exp (-s * t) := by
    apply intervalIntegral.integral_congr
    intro t _
    ring
  rw [hVeq, hV'] at hV
  -- Both identities below are linear in the weight and follow by clearing denominators.
  set E := exp (-s)
  set V0 := -(1 + -2) * E / s - -2 * E / s ^ 2 + 1 / s + -2 / s ^ 2
  have hident1 : (1 + E) / 2 - (-(1 + 0) * E / s - 0 * E / s ^ 2 + 1 / s + 0 / s ^ 2)
      = s / 2 * V0 := by
    dsimp [V0]
    field_simp
    ring
  have hident2 : (-(1 + c + -2 * c) * E / s - -2 * c * E / s ^ 2 + (1 + c) / s +
      -2 * c / s ^ 2) =
      (-(1 + 0) * E / s - 0 * E / s ^ 2 + 1 / s + 0 / s ^ 2) + c * V0 := by
    dsimp [V0]
    ring
  rw [hident2]
  have : c * V0 ≤ s / 2 * V0 := mul_le_mul_of_nonneg_right hcs hV
  linarith

/-- The chord bound for a positive combination of reciprocal exponential functions. -/
private lemma exp_chord (u w t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    exp ((1 - t) * u + t * w) ≤ (1 - t) * exp u + t * exp w := by
  have h := convexOn_exp.2 (mem_univ u) (mem_univ w)
    (show 0 ≤ 1 - t by linarith) ht1 (by ring)
  simpa only [smul_eq_mul] using h

private lemma cosh_exp_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    exp x + exp (-x) ≤ exp y + exp (-y) := by
  have h1 : 0 ≤ exp y - exp x := sub_nonneg.2 (exp_le_exp.2 hxy)
  have h2 : exp (-(x + y)) ≤ 1 := exp_le_one_iff.2 (by linarith)
  have h3 : exp (-x) - exp (-y) = (exp y - exp x) * exp (-(x + y)) := by
    rw [sub_mul, ← exp_add, ← exp_add]
    congr 2 <;> ring
  nlinarith [mul_le_mul_of_nonneg_left h2 h1]

private lemma weighted_integral_left {b c l r v : ℝ} (hb : 0 < b) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hl0 : 0 ≤ l) (hlr : l < r) (hrv : r ≤ v) :
    (∫ t in (0 : ℝ)..1, (1 + c * (1 - 2 * t)) * bKernel b v (l + (r - l) * t) ) ≤
      (bKernel b v l + bKernel b v r) / 2 := by
  let A := bKernel b v l
  let B := bKernel b v r
  have hform (z : ℝ) (hz : z ≤ v) :
      bKernel b v z = exp (-(b * v)) * (exp (b * z) + exp (-(b * z))) := by
    unfold bKernel
    rw [abs_of_nonpos (sub_nonpos.2 hz), mul_add, ← exp_add, ← exp_add]
    congr 2 <;> ring
  have hAB : A ≤ B := by
    dsimp [A, B]
    rw [hform l (hlr.le.trans hrv), hform r hrv]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    exact cosh_exp_mono (mul_nonneg hb.le hl0) (mul_le_mul_of_nonneg_left hlr.le hb.le)
  have hc : ∀ t ∈ Icc (0 : ℝ) 1,
      (1 + c * (1 - 2 * t)) * bKernel b v (l + (r - l) * t) ≤
        (1 + c * (1 - 2 * t)) * (A + (B - A) * t) := by
    intro t ht
    have hw : 0 ≤ 1 + c * (1 - 2 * t) := by
      nlinarith [mul_nonneg hc0 (show 0 ≤ 1 - t by linarith [ht.2]),
        mul_nonneg (show 0 ≤ 1 - c by linarith) ht.1]
    apply mul_le_mul_of_nonneg_left _ hw
    have hz : l + (r - l) * t ≤ v := by nlinarith [ht.1, ht.2]
    have h1 := exp_chord (b * l) (b * r) t ht.1 ht.2
    have h2 := exp_chord (-(b * l)) (-(b * r)) t ht.1 ht.2
    have he1 : (1 - t) * (b * l) + t * (b * r) = b * (l + (r - l) * t) := by ring
    have he2 : (1 - t) * (-(b * l)) + t * (-(b * r)) = -(b * (l + (r - l) * t)) := by ring
    rw [he1] at h1
    rw [he2] at h2
    have hsum := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (exp_pos (-(b * v))).le
    dsimp [A, B]
    rw [hform _ hz, hform l (hlr.le.trans hrv), hform r hrv]
    nlinarith [hsum]
  have hi1 : IntervalIntegrable
      (fun t : ℝ ↦ (1 + c * (1 - 2 * t)) * bKernel b v (l + (r - l) * t)) volume 0 1 := by
    apply Continuous.intervalIntegrable
    unfold bKernel
    fun_prop
  have hi2 : IntervalIntegrable
      (fun t : ℝ ↦ (1 + c * (1 - 2 * t)) * (A + (B - A) * t)) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦ (1 + c * (1 - 2 * t)) * (A + (B - A) * t)).intervalIntegrable _ _
  have hint := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hi1 hi2 hc
  rw [integral_linear_weight] at hint
  change _ ≤ (A + B) / 2
  nlinarith [mul_nonneg (sub_nonneg.2 hAB) hc0]

private lemma cell_curvature_le_scale {n k : ℕ} (hn : 0 < n) (hk : k < n)
    {b : ℝ} (hb : braessA n ≤ b) :
    (braessZ n (k + 1) - braessZ n k) ^ 2 / (4 * n) ≤
      b * (braessZ n (k + 1) - braessZ n k) / 2 := by
  let h := braessZ n (k + 1) - braessZ n k
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hh : 0 < h := sub_pos.2 (braessZ_lt_succ hn hk)
  have hle : h ≤ 2 * √(n : ℝ) := braessZ_succ_sub_le hn hk
  have hs : 0 < √(n : ℝ) := sqrt_pos.2 hn0
  have hsq : √(n : ℝ) ^ 2 = n := sq_sqrt hn0.le
  have hπ := pi_gt_three
  -- `h / (2 n) ≤ 1 / √n ≤ braessA n ≤ b`, up to the factor `π / 2 > 1`.
  have hbase : h / (2 * n) ≤ b := by
    have h1 : h / (2 * n) ≤ 1 / √(n : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hs]
      nlinarith
    have h2 : 1 / √(n : ℝ) ≤ braessA n := by
      unfold braessA
      rw [div_le_div_iff₀ hs (by positivity)]
      nlinarith
    exact h1.trans (h2.trans hb)
  change h ^ 2 / (4 * n) ≤ b * h / 2
  have := mul_le_mul_of_nonneg_right hbase (show 0 ≤ h / 2 by positivity)
  convert this using 1 <;> ring

private lemma weighted_cell_eq (n : ℕ) (f : ℝ → ℝ) {k : ℕ} (hn : 0 < n) (hk : k < n) :
    (∫ z in braessZ n k..braessZ n (k + 1), bRho n z * f z) =
      ∫ t in (0 : ℝ)..1,
        (1 + (braessZ n (k + 1) - braessZ n k) ^ 2 / (4 * n) * (1 - 2 * t)) *
          f (braessZ n k + (braessZ n (k + 1) - braessZ n k) * t) := by
  rw [integral_normalize _ (braessZ_lt_succ hn hk), ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [← mul_assoc, cell_density hn hk t]

/-- On every cell not containing the singularity, the weighted integral of the exponential
kernel is at most the average of its endpoint values. -/
private lemma bKernel_cell_trapezoid {n k : ℕ} (hn : 0 < n) (hk : k < n)
    {b v : ℝ} (hb : braessA n ≤ b)
    (hside : braessZ n (k + 1) ≤ v ∨ v ≤ braessZ n k) :
    (∫ z in braessZ n k..braessZ n (k + 1), bRho n z * bKernel b v z) ≤
      (bKernel b v (braessZ n k) + bKernel b v (braessZ n (k + 1))) / 2 := by
  let l := braessZ n k
  let r := braessZ n (k + 1)
  let c := (r - l) ^ 2 / (4 * n)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hb0 : 0 < b := (braessA_pos hn).trans_le hb
  have hlr : l < r := braessZ_lt_succ hn hk
  have hc0 : 0 ≤ c := by dsimp [c]; positivity
  have hc1 : c ≤ 1 := cell_curvature_le_one hn hk
  rw [weighted_cell_eq n _ hn hk]
  change (∫ t in (0 : ℝ)..1, (1 + c * (1 - 2 * t)) * bKernel b v (l + (r - l) * t)) ≤
    (bKernel b v l + bKernel b v r) / 2
  rcases hside with hleft | hright
  · apply weighted_integral_left hb0 hc0 hc1 _ hlr hleft
    dsimp [l]
    exact braessZ_nonneg (Nat.cast_nonneg k)
  · let C := exp (b * v) + exp (-(b * v))
    let s := b * (r - l)
    have hs : 0 < s := mul_pos hb0 (sub_pos.2 hlr)
    have hform (z : ℝ) (hz : v ≤ z) :
        bKernel b v z = C * exp (-(b * z)) := by
      unfold bKernel
      rw [abs_of_nonneg (sub_nonneg.2 hz)]
      dsimp [C]
      rw [add_mul, ← exp_add, ← exp_add]
      congr 2 <;> ring
    have hexp (z : ℝ) :
        exp (-(b * (l + (r - l) * z))) = exp (-(b * l)) * exp (-s * z) := by
      rw [← exp_add]
      congr 1
      dsimp [s]
      ring
    have hint :
        (∫ t in (0 : ℝ)..1, (1 + c * (1 - 2 * t)) * bKernel b v (l + (r - l) * t)) =
        (C * exp (-(b * l))) *
          ∫ t in (0 : ℝ)..1, (1 + c * (1 - 2 * t)) * exp (-s * t) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t ht
      have ht0 : 0 ≤ t := by
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        exact ht.1
      have hz : v ≤ l + (r - l) * t := by
        change v ≤ l at hright
        nlinarith
      dsimp only
      rw [hform _ hz, hexp]
      ring
    rw [hint]
    have htrap := weighted_integral_right hs hc0 (show c ≤ s / 2 from
      cell_curvature_le_scale hn hk hb)
    have hC : 0 ≤ C * exp (-(b * l)) := by dsimp [C]; positivity
    have := mul_le_mul_of_nonneg_left htrap hC
    have hright' : v ≤ l := hright
    rw [hform l hright', hform r (hright'.trans hlr.le)]
    have hr : exp (-(b * r)) = exp (-(b * l)) * exp (-s) := by
      have := hexp 1
      simpa using this
    rw [hr]
    nlinarith [this]

end TauCeti
