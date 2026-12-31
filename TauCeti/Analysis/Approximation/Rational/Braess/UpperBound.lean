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
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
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
  have hmono : MonotoneOn F (Set.Ici (0 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_iff_continuousAt.2 fun x ↦ (hF x).continuousAt).continuousOn
    · exact fun x _ ↦ (hF x).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx0 : 0 ≤ x := interior_subset hx
      rw [(hF x).deriv]
      exact mul_nonneg hx0 (sub_nonneg.2 (exp_le_exp.2 (by linarith)))
  have hx : 0 ≤ y / 2 := by linarith
  have h := hmono (show (0 : ℝ) ∈ Set.Ici (0 : ℝ) from le_rfl) hx hx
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
  have hmono : MonotoneOn F (Set.Ici (0 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_iff_continuousAt.2 fun x ↦ (hF x).continuousAt).continuousOn
    · exact fun x _ ↦ (hF x).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx0 : 0 ≤ x := interior_subset hx
      rw [(hF x).deriv]
      have hx' : 0 ≤ exp x - exp (-x) := sub_nonneg.2 (exp_le_exp.2 (by linarith))
      positivity
  have hx : 0 ≤ y / 2 := by linarith
  have h := hmono (show (0 : ℝ) ∈ Set.Ici (0 : ℝ) from le_rfl) hx hx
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
  have hπ := Real.pi_lt_d2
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
  have hπ : 8 < exp π := h3.trans (exp_lt_exp.2 Real.pi_gt_three)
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
  unfold bQ
  simp only [braessZ_def]
  field_simp
  nlinarith [hs]

private lemma braessZ_zero (n : ℕ) : braessZ n 0 = 0 := by
  simp [braessZ_def, sqrt_mul, sqrt_sq_eq_abs]

private lemma braessZ_self (n : ℕ) : braessZ n n = 2 * n := by
  simp [braessZ_def]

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
  simp only [braessZ_def]
  linarith

private lemma braessZ_mono {n i j : ℕ} (hi : i ≤ j) (hj : j ≤ n) :
    braessZ n i ≤ braessZ n j := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : (i : ℝ) ≤ j := Nat.cast_le.2 hi
  have h2 : (0 : ℝ) ≤ (n : ℝ) - j := sub_nonneg.2 (Nat.cast_le.2 hj)
  have : √((n : ℝ) * ((n : ℝ) - j)) ≤ √((n : ℝ) * ((n : ℝ) - i)) :=
    sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith) hn0)
  simp only [braessZ_def]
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
    simp only [braessZ_def] at hcon
    change 2 * n - 2 * B - (2 * n - 2 * A) > 2 * √(n : ℝ) at hcon
    linarith
  have hsq : (B + √(n : ℝ)) ^ 2 < A ^ 2 := by
    nlinarith [add_nonneg hB0 hsn0]
  push_cast at hB
  nlinarith [mul_nonneg hB0 hsn0]

private lemma integral_normalize (f : ℝ → ℝ) {l r : ℝ} (hlr : l < r) :
    (∫ z in l..r, f z) = (r - l) * ∫ t in (0 : ℝ)..1, f (l + (r - l) * t) := by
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
  have h2' : bQ n r = ((k + 1 : ℕ) : ℝ) := h2
  clear h2
  rename h2' => h2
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
    simpa only [Nat.cast_add, Nat.cast_one] using braessZ_mono (show k + 1 ≤ n from hk) le_rfl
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
    apply (h1.mul h2).congr_deriv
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
    have hh := (h1.add h2).sub ((((hasDerivAt_pow 3 t).const_mul (2 * c * B))).div_const 3)
    convert hh using 1
    · funext x
      dsimp [F]
      ring
    · dsimp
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
        exact ((hasDerivAt_id t).sub (hasDerivAt_pow 2 t)).congr_deriv (by ring)
      have h2 : HasDerivAt (fun t : ℝ ↦ exp (-s * t)) (exp (-s * t) * (-s)) t := by
        simpa using ((hasDerivAt_id t).const_mul (-s)).exp
      exact (h1.mul h2).congr_deriv (by ring)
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
    (show 0 ≤ 1 - t by linarith) ht0 (by ring)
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
    congr 1 <;> congr 1 <;> ring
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
  have hπ := Real.pi_gt_three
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

/-! ### Series expansions -/

private lemma hasSum_bLog {y : ℝ} (hy : 0 < y) :
    HasSum (fun j : ℕ ↦ 2 * (1 / (2 * (j : ℝ) + 1)) * exp (-((2 * (j : ℝ) + 1) * y)))
      (bLog y) := by
  have h1 : exp (-y) < 1 := exp_lt_one_iff.2 (neg_neg_of_pos hy)
  have h := hasSum_log_sub_log_of_abs_lt_one (x := exp (-y))
    (by rw [abs_of_pos (exp_pos _)]; exact h1)
  convert h using 1
  · funext j
    rw [← exp_nat_mul]
    congr 2
    push_cast
    ring
  · rfl

private lemma hasSum_odd_inv_sq :
    HasSum (fun j : ℕ ↦ 1 / (2 * (j : ℝ) + 1) ^ 2) (π ^ 2 / 8) := by
  let f : ℕ → ℝ := fun m ↦ 1 / (m : ℝ) ^ 2
  have hf : HasSum f (π ^ 2 / 6) := hasSum_zeta_two
  have he : HasSum (fun j : ℕ ↦ f (2 * j)) (π ^ 2 / 24) := by
    convert hf.mul_left (1 / 4) using 1
    · funext j
      dsimp [f]
      push_cast
      simp only [mul_pow]
      ring
    · ring
  have ho_sum : Summable (fun j : ℕ ↦ f (2 * j + 1)) :=
    hf.summable.comp_injective (fun a b h ↦ by omega)
  have htotal := he.summable.tsum_even_add_odd ho_sum
  rw [he.tsum_eq, hf.tsum_eq] at htotal
  have ho := ho_sum.hasSum
  convert ho using 1
  · funext j
    simp [f]
  · linarith

/-! ### The integral of the exponential kernel -/

private def bPrimitive (n : ℕ) (b C : ℝ) (z : ℝ) : ℝ :=
  C * exp (b * z) * (bRho n z / b + 1 / (2 * n * b ^ 2))

private lemma integral_bPrimitive {n : ℕ} (hn : 0 < n) {b : ℝ} (hb : b ≠ 0)
    (C l r : ℝ) :
    (∫ z in l..r, C * (bRho n z * exp (b * z))) =
      bPrimitive n b C r - bPrimitive n b C l := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hF (z : ℝ) : HasDerivAt (bPrimitive n b C) (C * (bRho n z * exp (b * z))) z := by
    have hρ : HasDerivAt (bRho n) (-(1 / (2 * n))) z := by
      unfold bRho
      simpa using (((hasDerivAt_id z).div_const (2 * (n : ℝ))).const_sub 1)
    have he : HasDerivAt (fun z : ℝ ↦ exp (b * z)) (exp (b * z) * b) z := by
      simpa using ((hasDerivAt_id z).const_mul b).exp
    have h := (he.const_mul C).mul ((hρ.div_const b).add_const (1 / (2 * n * b ^ 2)))
    unfold bPrimitive
    convert h using 1
    field_simp
    ring
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦ hF z)
  apply Continuous.intervalIntegrable
  unfold bRho
  fun_prop

private lemma integral_bKernel_ge {n : ℕ} (hn : 0 < n) {b v : ℝ} (hb : 0 < b)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 2 * n) :
    2 / b - v / (b * n) - exp (-(b * v)) / (b ^ 2 * n) ≤
      ∫ z in (0 : ℝ)..(2 * n), bRho n z * bKernel b v z := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hc : Continuous (fun z ↦ bRho n z * bKernel b v z) := by
    unfold bRho bKernel
    fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 v) (hc.intervalIntegrable v (2 * n))]
  -- Split each side into two exponential terms.
  have hleft :
      (∫ z in (0 : ℝ)..v, bRho n z * bKernel b v z) =
        (bPrimitive n b (exp (-(b * v))) v - bPrimitive n b (exp (-(b * v))) 0) +
        (bPrimitive n (-b) (exp (-(b * v))) v - bPrimitive n (-b) (exp (-(b * v))) 0) := by
    rw [← integral_bPrimitive hn hb.ne', ← integral_bPrimitive hn (neg_ne_zero.2 hb.ne')]
    rw [← intervalIntegral.integral_add]
    · apply intervalIntegral.integral_congr
      intro z hz
      rw [uIcc_of_le hv0] at hz
      dsimp only
      unfold bKernel
      rw [abs_of_nonpos (sub_nonpos.2 hz.2)]
      have e1 : exp (-(b * -(z - v))) = exp (-(b * v)) * exp (b * z) := by
        rw [← exp_add]; congr 1; ring
      have e2 : exp (-(b * (z + v))) = exp (-(b * v)) * exp (-b * z) := by
        rw [← exp_add]; congr 1; ring
      rw [e1, e2]
      ring
    · apply Continuous.intervalIntegrable; unfold bRho; fun_prop
    · apply Continuous.intervalIntegrable; unfold bRho; fun_prop
  have hright :
      (∫ z in v..(2 * n), bRho n z * bKernel b v z) =
        bPrimitive n (-b) (exp (b * v) + exp (-(b * v))) (2 * n) -
          bPrimitive n (-b) (exp (b * v) + exp (-(b * v))) v := by
    rw [← integral_bPrimitive hn (neg_ne_zero.2 hb.ne')]
    apply intervalIntegral.integral_congr
    intro z hz
    rw [uIcc_of_le hv1] at hz
    dsimp only
    unfold bKernel
    rw [abs_of_nonneg (sub_nonneg.2 hz.1)]
    have e1 : exp (-(b * (z - v))) = exp (b * v) * exp (-b * z) := by
      rw [← exp_add]; congr 1; ring
    have e2 : exp (-(b * (z + v))) = exp (-(b * v)) * exp (-b * z) := by
      rw [← exp_add]; congr 1; ring
    rw [e1, e2]
    ring
  rw [hleft, hright]
  -- Evaluate the boundary terms; the two terms at the right endpoint are nonnegative.
  have hid :
      (bPrimitive n b (exp (-(b * v))) v - bPrimitive n b (exp (-(b * v))) 0) +
        (bPrimitive n (-b) (exp (-(b * v))) v - bPrimitive n (-b) (exp (-(b * v))) 0) +
        (bPrimitive n (-b) (exp (b * v) + exp (-(b * v))) (2 * n) -
          bPrimitive n (-b) (exp (b * v) + exp (-(b * v))) v) =
      2 / b - v / (b * n) - exp (-(b * v)) / (b ^ 2 * n) +
        (exp (b * v) + exp (-(b * v))) * exp (-b * (2 * n)) / (2 * n * b ^ 2) := by
    unfold bPrimitive bRho
    simp only [mul_zero, exp_zero, zero_div, sub_zero, neg_mul]
    set X := exp (b * v)
    set Y := exp (-(b * v))
    set W := exp (-(b * (2 * n)))
    have e1 : X * Y = 1 := by dsimp [X, Y]; rw [← exp_add]; simp
    rw [← sub_eq_zero]
    calc
      _ = (-2 * b * (-2 * n + v) * (X * Y - 1)) / (2 * b ^ 2 * n) := by
        field_simp
        ring
      _ = 0 := by rw [e1]; simp
  rw [hid]
  have : 0 ≤ (exp (b * v) + exp (-(b * v))) * exp (-b * (2 * n)) / (2 * n * b ^ 2) := by
    positivity
  linarith

/-! ### Integration of the logarithmic singularity -/

private lemma integral_mul_log_from_zero (U : ℝ) :
    (∫ s in (0 : ℝ)..U, s * log s) = U ^ 2 * log U / 2 - U ^ 2 / 4 := by
  let F : ℝ → ℝ := fun s ↦ s ^ 2 * log s / 2 - s ^ 2 / 4
  have hc : Continuous F := by
    have h : Continuous (fun s : ℝ ↦ s * (s * log s) / 2 - s ^ 2 / 4) := by
      have := continuous_mul_log
      fun_prop
    convert h using 1
    funext s
    dsimp [F]
    ring
  have hd (s : ℝ) (hs : s ≠ 0) : HasDerivAt F (s * log s) s := by
    have h1 := (hasDerivAt_pow 2 s)
    have h2 := hasDerivAt_log hs
    convert ((h1.mul h2).div_const 2).sub (h1.div_const 4) using 1
    simp only [Pi.mul_apply]
    field_simp
    ring
  have hi : IntervalIntegrable (fun s : ℝ ↦ s * log s) volume 0 U :=
    continuous_mul_log.intervalIntegrable _ _
  by_cases hU : U = 0
  · subst U; simp
  rcases lt_or_gt_of_ne hU with hneg | hpos
  · rw [intervalIntegral.integral_symm]
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hneg.le hc.continuousOn
      (fun s hs ↦ hd s (ne_of_lt hs.2)) hi.symm
    rw [h]
    simp [F]
  · have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpos.le hc.continuousOn
      (fun s hs ↦ hd s (ne_of_gt hs.1)) hi
    rw [h]
    simp [F]

/-- The integral against a linear weight of the logarithm of the distance to an interior point. -/
private lemma integral_weighted_log_normalized {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (c : ℝ) :
    (∫ t in (0 : ℝ)..1, (1 + c * (1 - 2 * t)) * (-log |t - p|)) =
      (1 - p * log p - (1 - p) * log (1 - p)) +
        c * (p * (1 - p) * log ((1 - p) / p) + 1 / 2 - p) := by
  let q := 1 - p
  have hq0 : 0 < q := sub_pos.2 hp1
  -- Integrate each half by translating its distance to the singularity.
  let J : ℝ → ℝ → ℝ := fun A B U ↦
    A * (U * log U - U) + B * (U ^ 2 * log U / 2 - U ^ 2 / 4)
  have hJ (A B U : ℝ) :
      (∫ s in (0 : ℝ)..U, (A + B * s) * log s) = J A B U := by
    have heq : (fun s : ℝ ↦ (A + B * s) * log s) =
        fun s ↦ A * log s + B * (s * log s) := by funext s; ring
    rw [heq, intervalIntegral.integral_add]
    · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_mul_log_from_zero]
      rw [show (∫ s in (0 : ℝ)..U, log s) = U * log U - U by
        rw [integral_log]; simp]
    · exact intervalIntegral.intervalIntegrable_log'.const_mul A
    · exact (continuous_mul_log.intervalIntegrable _ _).const_mul B
  -- Left half: `t = p - s`.
  have hleft :
      (∫ t in (0 : ℝ)..p, (1 + c * (1 - 2 * t)) * log |t - p|) =
        J (1 + c - 2 * c * p) (2 * c) p := by
    rw [← hJ]
    have hsub := intervalIntegral.integral_comp_sub_left
      (a := (0 : ℝ)) (b := p)
      (f := fun s : ℝ ↦ ((1 + c - 2 * c * p) + (2 * c) * s) * log s) p
    simp only [sub_self, sub_zero] at hsub
    rw [← hsub]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hp0.le] at ht
    dsimp only
    rw [abs_of_nonpos (sub_nonpos.2 ht.2), neg_sub]
    ring
  -- Right half: `t = p + s`.
  have hright :
      (∫ t in p..(1 : ℝ), (1 + c * (1 - 2 * t)) * log |t - p|) =
        J (1 + c - 2 * c * p) (-2 * c) q := by
    rw [← hJ]
    let F : ℝ → ℝ := fun s ↦ ((1 + c - 2 * c * p) + (-2 * c) * s) * log s
    have hsub := intervalIntegral.integral_comp_sub_right
      (a := p) (b := (1 : ℝ)) (f := F) p
    simp only [sub_self] at hsub
    change (∫ t in p..(1 : ℝ), F (t - p)) = ∫ s in (0 : ℝ)..q, F s at hsub
    rw [← hsub]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hp1.le] at ht
    dsimp only [F]
    rw [abs_of_nonneg (sub_nonneg.2 ht.1)]
    ring
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ (1 + c * (1 - 2 * t)) * log |t - p|) volume 0 1 := by
    have hlog : IntervalIntegrable (fun t : ℝ ↦ log (t - p)) volume 0 1 := by
      simpa using (intervalIntegrable_log' (a := -p) (b := 1 - p)).comp_sub_right p
    have hcont : ContinuousOn (fun t : ℝ ↦ 1 + c * (1 - 2 * t)) [[0, 1]] := by fun_prop
    simpa only [log_abs] using hlog.continuousOn_mul hcont
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set (show [[(0 : ℝ), p]] ⊆ [[(0 : ℝ), 1]] by
      rw [uIcc_of_le hp0.le, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact Icc_subset_Icc_right hp1.le))
    (hint.mono_set (show [[p, (1 : ℝ)]] ⊆ [[(0 : ℝ), 1]] by
      rw [uIcc_of_le hp1.le, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact Icc_subset_Icc_left hp0.le))
  simp_rw [mul_neg]
  rw [intervalIntegral.integral_neg, ← hsplit, hleft, hright]
  dsimp [J, q]
  rw [log_div (sub_ne_zero.2 hp1.ne') hp0.ne']
  ring

private lemma neg_mul_log_le_half {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    -x * log x ≤ 1 / 2 := by
  have h := log_le_sub_one_of_pos (show 0 < 1 / (2 * x) by positivity)
  rw [log_div (by norm_num) (by positivity), log_one] at h
  have hlog : -log x ≤ log 2 + 1 / (2 * x) - 1 := by
    rw [log_mul (by norm_num) hx.ne'] at h
    linarith
  have hm := mul_le_mul_of_nonneg_left hlog hx.le
  have he : x * (1 / (2 * x)) = 1 / 2 := by field_simp
  have hl2 : log 2 < 1 := by linarith [log_two_lt_d9]
  nlinarith

private lemma neg_log_sum_entropy_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    -p * log p - (1 - p) * log (1 - p) ≤ log 2 := by
  have hq0 : 0 < 1 - p := sub_pos.2 hp1
  have h1 := log_le_sub_one_of_pos (show 0 < 1 / (2 * p) by positivity)
  have h2 := log_le_sub_one_of_pos (show 0 < 1 / (2 * (1 - p)) by positivity)
  rw [log_div (by norm_num) (by positivity), log_one, log_mul (by norm_num) hp0.ne'] at h1
  rw [log_div (by norm_num) (by positivity), log_one, log_mul (by norm_num) hq0.ne'] at h2
  have m1 := mul_le_mul_of_nonneg_left h1 hp0.le
  have m2 := mul_le_mul_of_nonneg_left h2 hq0.le
  have e1 : p * (1 / (2 * p)) = 1 / 2 := by field_simp
  have e2 : (1 - p) * (1 / (2 * (1 - p))) = 1 / 2 := by field_simp
  nlinarith

/-- The weighted logarithmic singularity, reduced by half of each endpoint value, is at most
`2`. The second bound is used on the last cell. -/
private lemma weighted_log_bounds {p c : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    (∫ t in (0 : ℝ)..1, (1 + c * (1 - 2 * t)) * (-log |t - p|)) +
        (1 / 2) * log (p * (1 - p)) ≤ 2 ∧
    (∫ t in (0 : ℝ)..1, (1 + c * (1 - 2 * t)) * (-log |t - p|)) +
        (1 / 2) * log p ≤ 2 + log 2 := by
  rw [integral_weighted_log_normalized hp0 hp1 c]
  let q := 1 - p
  have hq0 : 0 < q := sub_pos.2 hp1
  -- The uncorrected entropy term.
  have hS0 : (1 - p * log p - q * log q) + (1 / 2) * log (p * q) ≤ 1 := by
    rw [log_mul hp0.ne' hq0.ne']
    have hq : q = 1 - p := rfl
    rcases le_total p q with hpq | hpq
    · have hlog : 0 ≤ log q - log p := sub_nonneg.2 (log_le_log hp0 hpq)
      -- Use `q - p = 1 - 2 p`.
      have hh : (1 / 2 - p) * (log p - log q) ≤ 0 := by
        have : 0 ≤ 1 / 2 - p := by dsimp [q] at hpq; linarith
        nlinarith
      dsimp [q] at *
      nlinarith
    · have hlog : log q - log p ≤ 0 := sub_nonneg.2 (log_le_log hq0 hpq)
      have hh : (1 / 2 - p) * (log p - log q) ≤ 0 := by
        have : 1 / 2 - p ≤ 0 := by dsimp [q] at hpq; linarith
        nlinarith
      dsimp [q] at *
      nlinarith
  -- The correction caused by the decreasing density.
  have hJ1 : p * q * log (q / p) + 1 / 2 - p ≤ 1 := by
    rw [log_div hq0.ne' hp0.ne']
    have a1 : -p * log p ≤ 1 / 2 := neg_mul_log_le_half hp0 hp1.le
    have a2 : log q ≤ 0 := log_nonpos hq0.le (by dsimp [q]; linarith)
    have a3 : q * (-p * log p) ≤ q * (1 / 2) :=
      mul_le_mul_of_nonneg_left a1 hq0.le
    have a4 : p * q * log q ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hp0.le hq0.le) a2
    have hq1 : q ≤ 1 := by dsimp [q]; linarith
    nlinarith
  have hcorr : c * (p * q * log (q / p) + 1 / 2 - p) ≤ 1 := by
    by_cases hpos : 0 ≤ p * q * log (q / p) + 1 / 2 - p
    · nlinarith [mul_le_mul_of_nonneg_right hc1 hpos]
    · have := mul_nonpos_of_nonneg_of_nonpos hc0 (le_of_not_ge hpos)
      linarith
  have hent := neg_log_sum_entropy_le hp0 hp1
  have hlp : log p ≤ 0 := log_nonpos hp0.le hp1.le
  change _ + (1 / 2) * log (p * q) ≤ 2 ∧ _
  constructor
  · dsimp [q] at *
    linarith
  · dsimp [q] at *
    linarith

/-! ### Partial sums of the logarithmic kernel -/

private def bOne (a : ℝ) (M : ℕ) (d : ℝ) : ℝ :=
  ∑ j ∈ range M, 2 * (1 / (2 * (j : ℝ) + 1)) * exp (-((2 * (j : ℝ) + 1) * (a * d)))

private def bPart (a : ℝ) (M : ℕ) (v z : ℝ) : ℝ :=
  bOne a M |z - v| + bOne a M (z + v)

private lemma bOne_nonneg (a : ℝ) (M : ℕ) (d : ℝ) : 0 ≤ bOne a M d := by
  unfold bOne
  positivity

private lemma bOne_le {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (M : ℕ) :
    bOne a M d ≤ bLog (a * d) := by
  apply sum_le_hasSum (range M) _ (hasSum_bLog (mul_pos ha hd))
  intro j _
  positivity

private lemma tendsto_bOne {a d : ℝ} (ha : 0 < a) (hd : 0 < d) :
    Tendsto (fun M ↦ bOne a M d) atTop (𝓝 (bLog (a * d))) :=
  (hasSum_bLog (mul_pos ha hd)).tendsto_sum_nat

private lemma bPart_eq_sum (a : ℝ) (M : ℕ) (v z : ℝ) :
    bPart a M v z =
      ∑ j ∈ range M, 2 * (1 / (2 * (j : ℝ) + 1)) *
        bKernel ((2 * (j : ℝ) + 1) * a) v z := by
  unfold bPart bOne bKernel
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  ring_nf

private lemma continuous_bPart (a : ℝ) (M : ℕ) (v : ℝ) : Continuous (bPart a M v) := by
  unfold bPart bOne
  fun_prop

private lemma tendsto_bPart {a v z : ℝ} (ha : 0 < a) (hzv : z ≠ v) (hzv' : 0 < z + v) :
    Tendsto (fun M ↦ bPart a M v z) atTop
      (𝓝 (bLog (a * |z - v|) + bLog (a * (z + v)))) := by
  exact (tendsto_bOne ha (abs_pos.2 (sub_ne_zero.2 hzv))).add (tendsto_bOne ha hzv')

private lemma bRho_nonneg {n : ℕ} (hn : 0 < n) {z : ℝ} (hz : z ≤ 2 * n) :
    0 ≤ bRho n z := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  unfold bRho
  rw [sub_nonneg, div_le_one (by positivity)]
  exact hz

private lemma integral_bRho_cell {n k : ℕ} (hn : 0 < n) (hk : k < n) :
    (∫ z in braessZ n k..braessZ n (k + 1), bRho n z) = 1 := by
  have h := weighted_cell_eq n (fun _ ↦ 1) hn hk
  simp only [mul_one] at h
  rw [h]
  have h2 := integral_linear_weight
    ((braessZ n (k + 1) - braessZ n k) ^ 2 / (4 * n)) 1 0
  simpa using h2

private lemma integral_shifted_log_weighted {n k : ℕ} (hn : 0 < n) (hk : k < n)
    (v : ℝ) :
    IntervalIntegrable (fun z ↦ bRho n z * log |z - v|) volume
      (braessZ n k) (braessZ n (k + 1)) := by
  let l := braessZ n k
  let r := braessZ n (k + 1)
  have hlog : IntervalIntegrable (fun z : ℝ ↦ log (z - v)) volume l r := by
    simpa using (intervalIntegrable_log' (a := l - v) (b := r - v)).comp_sub_right v
  have hcont : ContinuousOn (bRho n) [[l, r]] := by unfold bRho; fun_prop
  simpa only [log_abs] using hlog.continuousOn_mul hcont

/-- Crossing-cell estimate for every partial sum of the kernel. -/
private lemma crossing_integral_le {n j M : ℕ} (hn : 0 < n) (hj : j < n)
    {v : ℝ} (hlv : braessZ n j < v) (hvr : v < braessZ n (j + 1)) :
    (∫ z in braessZ n j..braessZ n (j + 1),
        bRho n z * bPart (braessA n) M v z) ≤
      bLog (braessA n * v) + log 2 + 1 -
        log (braessA n * (braessZ n (j + 1) - braessZ n j)) +
      ∫ t in (0 : ℝ)..1,
        (1 + (braessZ n (j + 1) - braessZ n j) ^ 2 / (4 * n) * (1 - 2 * t)) *
          (-log |t - (v - braessZ n j) / 
            (braessZ n (j + 1) - braessZ n j)|) := by
  let a := braessA n
  let l := braessZ n j
  let r := braessZ n (j + 1)
  let h := r - l
  have ha : 0 < a := braessA_pos hn
  have hh : 0 < h := sub_pos.2 (braessZ_lt_succ hn hj)
  have hv : 0 < v := lt_of_le_of_lt (braessZ_nonneg (Nat.cast_nonneg j)) hlv
  have hr2 : r ≤ 2 * n := by
    rw [← braessZ_self n]
    exact braessZ_mono (show j + 1 ≤ n from hj) le_rfl
  have hl0 : 0 ≤ l := braessZ_nonneg (Nat.cast_nonneg j)
  -- A logarithmic majorant with the same singularity.
  let G : ℝ → ℝ := fun z ↦ bLog (a * v) + (log 2 + 1 - log (a * h)) -
    log (|z - v| / h)
  have hlogint : IntervalIntegrable (fun z ↦ bRho n z * log |z - v|) volume l r :=
    integral_shifted_log_weighted hn hj v
  have hρint : IntervalIntegrable (bRho n) volume l r := by
    apply Continuous.intervalIntegrable
    unfold bRho
    fun_prop
  have hGeq : (fun z ↦ bRho n z * G z) = fun z ↦
      (bLog (a * v) + (log 2 + 1 - log (a * h))) * bRho n z -
        (bRho n z * log |z - v| - log h * bRho n z) := by
    funext z
    dsimp [G]
    by_cases hz : z = v
    · simp [hz]
    · rw [log_div (abs_ne_zero.2 (sub_ne_zero.2 hz)) hh.ne']
      ring
  have hGint : IntervalIntegrable (fun z ↦ bRho n z * G z) volume l r := by
    rw [hGeq]
    exact (hρint.const_mul _).sub (hlogint.sub (hρint.const_mul _))
  have hleftint : IntervalIntegrable (fun z ↦ bRho n z * bPart a M v z) volume l r :=
    ((show Continuous (bRho n) by unfold bRho; fun_prop).mul
      (continuous_bPart a M v)).intervalIntegrable _ _
  have hpoint : ∀ z ∈ Ioo l r, z ≠ v → bRho n z * bPart a M v z ≤ bRho n z * G z := by
    intro z hz hzv
    have hρ : 0 ≤ bRho n z := bRho_nonneg hn (hz.2.le.trans hr2)
    apply mul_le_mul_of_nonneg_left _ hρ
    have hz0 : 0 ≤ z := hl0.trans hz.1.le
    have hd : 0 < |z - v| := abs_pos.2 (sub_ne_zero.2 hzv)
    have hdh : |z - v| ≤ h := by
      rw [abs_le]
      dsimp [h]
      change l < v at hlv
      change v < r at hvr
      constructor <;> linarith [hz.1, hz.2]
    have hah : a * h ≤ π := by
      have hlen : h ≤ 2 * √(n : ℝ) := braessZ_succ_sub_le hn hj
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
      have hs : 0 < √(n : ℝ) := sqrt_pos.2 hn0
      calc a * h ≤ a * (2 * √(n : ℝ)) := mul_le_mul_of_nonneg_left hlen ha.le
        _ = π := by dsimp [a, braessA]; field_simp
    have h1 := bOne_le ha hd M
    have h2 := bLog_upper (mul_pos ha hd)
      ((mul_le_mul_of_nonneg_left hdh ha.le).trans hah)
    have href : 0 < z + v := by linarith
    have h3 := bOne_le ha href M
    have h4 : bLog (a * (z + v)) ≤ bLog (a * v) :=
      bLog_antitone (mul_pos ha hv) (by nlinarith)
    have hlog : log (a * |z - v|) = log (a * h) + log (|z - v| / h) := by
      rw [← log_mul (mul_pos ha hh).ne' (div_pos hd hh).ne']
      congr 1
      field_simp
    dsimp [bPart, G]
    linarith
  have hmono : (∫ z in l..r, bRho n z * bPart a M v z) ≤
      ∫ z in l..r, bRho n z * G z := by
    rw [intervalIntegral.integral_of_le hh.le, intervalIntegral.integral_of_le hh.le]
    apply MeasureTheory.setIntegral_mono_ae_restrict
    · exact hleftint.1
    · exact hGint.1
    · have hne : ∀ᵐ z ∂(volume : Measure ℝ), z ≠ v := by
        simp [ae_iff, measure_singleton]
      have hI : ∀ᵐ z ∂(volume.restrict (Ioc l r)), z ∈ Ioc l r :=
        ae_restrict_mem measurableSet_Ioc
      -- Endpoint masses vanish.
      have hrne : ∀ᵐ z ∂(volume : Measure ℝ), z ≠ r := by
        simp [ae_iff, measure_singleton]
      filter_upwards [ae_restrict_of_ae hne, ae_restrict_of_ae hrne, hI] with z hzv hzr hz
      exact hpoint z ⟨hz.1, lt_of_le_of_ne hz.2 hzr⟩ hzv
  -- Integrate the majorant term by term.
  have hGval : (∫ z in l..r, bRho n z * G z) =
      bLog (a * v) + log 2 + 1 - log (a * h) +
        ∫ z in l..r, bRho n z * (-log (|z - v| / h)) := by
    have heq : (fun z ↦ bRho n z * G z) = fun z ↦
        (bLog (a * v) + (log 2 + 1 - log (a * h))) * bRho n z +
          bRho n z * (-log (|z - v| / h)) := by
      funext z
      dsimp [G]
      ring
    have hi : IntervalIntegrable (fun z ↦ bRho n z * (-log (|z - v| / h))) volume l r := by
      have he : (fun z ↦ bRho n z * (-log (|z - v| / h))) =
          fun z ↦ -(bRho n z * log |z - v|) + log h * bRho n z := by
        funext z
        by_cases hz : z = v
        · simp [hz]
        · rw [log_div (abs_ne_zero.2 (sub_ne_zero.2 hz)) hh.ne']
          ring
      rw [he]
      exact hlogint.neg.add (hρint.const_mul _)
    rw [heq, intervalIntegral.integral_add (hρint.const_mul _) hi,
      intervalIntegral.integral_const_mul, integral_bRho_cell hn hj]
    ring
  have hnorm :
      (∫ z in l..r, bRho n z * (-log (|z - v| / h))) =
        ∫ t in (0 : ℝ)..1,
          (1 + h ^ 2 / (4 * n) * (1 - 2 * t)) * (-log |t - (v - l) / h|) := by
    rw [weighted_cell_eq n _ hn hj]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    congr 2
    have he : l + (r - l) * t - v = h * (t - (v - l) / h) := by
      dsimp [h]
      field_simp
      ring
    change |l + (r - l) * t - v| / h = |t - (v - l) / h|
    rw [he, abs_mul, abs_of_pos hh]
    field_simp
  rw [hGval, hnorm] at hmono
  exact hmono

private lemma exists_crossing_cell {n : ℕ} (hn : 0 < n) {v : ℝ}
    (hv0 : 0 < v) (hv : v < 2 * n) (hne : ∀ k ≤ n, v ≠ braessZ n k) :
    ∃ j < n, braessZ n j < v ∧ v < braessZ n (j + 1) := by
  classical
  have hex : ∃ k : ℕ, v < braessZ n (k + 1) := by
    refine ⟨n - 1, ?_⟩
    rw [Nat.sub_add_cancel hn, braessZ_self]
    exact hv
  let j := Nat.find hex
  have hjv : v < braessZ n (j + 1) := Nat.find_spec hex
  have hjn : j < n := by
    have : j ≤ n - 1 := Nat.find_min' hex (by
      rw [Nat.sub_add_cancel hn, braessZ_self]
      exact hv)
    omega
  refine ⟨j, hjn, ?_, hjv⟩
  by_cases hj0 : j = 0
  · rw [hj0, braessZ_zero]
    exact hv0
  · have hprev : ¬ v < braessZ n ((j - 1) + 1) :=
      Nat.find_min hex (show j - 1 < j by omega)
    rw [Nat.sub_add_cancel (show 1 ≤ j by omega)] at hprev
    exact lt_of_le_of_ne (le_of_not_gt hprev) (hne j hjn.le).symm

private lemma sum_trapezoids (f : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ range n, (f k + f (k + 1)) / 2) =
      (∑ k ∈ range n, f k) - f 0 / 2 + f n / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, ih]
    ring

private lemma bPart_cell_trapezoid {n k M : ℕ} (hn : 0 < n) (hk : k < n)
    {v : ℝ} (hside : braessZ n (k + 1) ≤ v ∨ v ≤ braessZ n k) :
    (∫ z in braessZ n k..braessZ n (k + 1), bRho n z * bPart (braessA n) M v z) ≤
      (bPart (braessA n) M v (braessZ n k) +
        bPart (braessA n) M v (braessZ n (k + 1))) / 2 := by
  let a := braessA n
  let c : ℕ → ℝ := fun j ↦ 2 * (1 / (2 * (j : ℝ) + 1))
  have heq : (fun z ↦ bRho n z * bPart a M v z) =
      fun z ↦ ∑ j ∈ range M, c j * (bRho n z * bKernel ((2 * (j : ℝ) + 1) * a) v z) := by
    funext z
    rw [bPart_eq_sum, mul_sum]
    apply sum_congr rfl
    intro j _
    dsimp [c]
    ring
  change (∫ z in braessZ n k..braessZ n (k + 1), bRho n z * bPart a M v z) ≤ _
  rw [heq, intervalIntegral.integral_finsetSum]
  · have hterm (j : ℕ) :
        (∫ z in braessZ n k..braessZ n (k + 1),
          c j * (bRho n z * bKernel ((2 * (j : ℝ) + 1) * a) v z)) ≤
        c j * ((bKernel ((2 * (j : ℝ) + 1) * a) v (braessZ n k) +
          bKernel ((2 * (j : ℝ) + 1) * a) v (braessZ n (k + 1))) / 2) := by
      rw [intervalIntegral.integral_const_mul]
      apply mul_le_mul_of_nonneg_left _ (by dsimp [c]; positivity)
      apply bKernel_cell_trapezoid hn hk _ hside
      have ha := braessA_pos hn
      dsimp [a]
      nlinarith [show (0 : ℝ) ≤ j from Nat.cast_nonneg j]
    refine (sum_le_sum fun j _ ↦ hterm j).trans_eq ?_
    change _ = (bPart a M v (braessZ n k) + bPart a M v (braessZ n (k + 1))) / 2
    rw [bPart_eq_sum, bPart_eq_sum, ← sum_add_distrib, sum_div]
    apply sum_congr rfl
    intro j _
    dsimp [c]
    ring
  · intro j _
    apply Continuous.intervalIntegrable
    unfold bRho bKernel
    fun_prop

/-- Summing the trapezoidal estimates leaves only the contribution of the crossing cell. -/
private lemma global_quadrature {n j M : ℕ} (hn : 0 < n) (hj : j < n)
    {v : ℝ} (hlv : braessZ n j < v) (hvr : v < braessZ n (j + 1)) :
    (∫ z in (0 : ℝ)..(2 * n), bRho n z * bPart (braessA n) M v z) ≤
      (∑ k ∈ range n, bPart (braessA n) M v (braessZ n k)) -
        bPart (braessA n) M v (braessZ n 0) / 2 +
        bPart (braessA n) M v (braessZ n n) / 2 +
      (∫ z in braessZ n j..braessZ n (j + 1), bRho n z * bPart (braessA n) M v z) -
        (bPart (braessA n) M v (braessZ n j) +
          bPart (braessA n) M v (braessZ n (j + 1))) / 2 := by
  let a := braessA n
  let f := fun k ↦ bPart a M v (braessZ n k)
  let I := fun k ↦ ∫ z in braessZ n k..braessZ n (k + 1), bRho n z * bPart a M v z
  have hsum : (∑ k ∈ range n, I k) = ∫ z in (0 : ℝ)..(2 * n), bRho n z * bPart a M v z := by
    have h := intervalIntegral.sum_integral_adjacent_intervals
      (a := fun k : ℕ ↦ braessZ n k) (n := n)
      (μ := volume) (f := fun z ↦ bRho n z * bPart a M v z)
      (fun k _ ↦ (show Continuous (fun z ↦ bRho n z * bPart a M v z) by
        apply Continuous.mul _ (continuous_bPart a M v)
        unfold bRho
        fun_prop).intervalIntegrable _ _)
    simpa only [braessZ_zero, braessZ_self] using h
  let D := I j - (f j + f (j + 1)) / 2
  have hcell (k : ℕ) (hk : k < n) :
      I k ≤ (f k + f (k + 1)) / 2 + (if k = j then D else 0) := by
    by_cases hkj : k = j
    · subst k
      simp [D]
    · rw [if_neg hkj, add_zero]
      apply bPart_cell_trapezoid hn hk
      rcases lt_or_gt_of_ne hkj with hlt | hgt
      · left
        exact (braessZ_mono (show k + 1 ≤ j by omega) hj.le).trans hlv.le
      · right
        exact hvr.le.trans (braessZ_mono (show j + 1 ≤ k by omega) hk.le)
  have hs := sum_le_sum (s := range n) (fun k hk ↦ hcell k (mem_range.1 hk))
  rw [hsum, sum_add_distrib, sum_trapezoids] at hs
  simp only [sum_ite_eq', mem_range, hj, ite_true] at hs
  dsimp [D, I, f, a] at hs
  linarith

private lemma integral_bPart_lower {n M : ℕ} (hn : 0 < n) {v : ℝ}
    (hv0 : 0 ≤ v) (hv1 : v ≤ 2 * n) :
    (∑ j ∈ range M, (2 / braessA n) * (2 - v / n) * (1 / (2 * (j : ℝ) + 1) ^ 2)) - 1 ≤
      ∫ z in (0 : ℝ)..(2 * n), bRho n z * bPart (braessA n) M v z := by
  let a := braessA n
  have ha : 0 < a := braessA_pos hn
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have heq : (fun z ↦ bRho n z * bPart a M v z) =
      fun z ↦ ∑ j ∈ range M, (2 * (1 / (2 * (j : ℝ) + 1))) *
        (bRho n z * bKernel ((2 * (j : ℝ) + 1) * a) v z) := by
    funext z
    rw [bPart_eq_sum, mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  change _ ≤ ∫ z in (0 : ℝ)..(2 * n), bRho n z * bPart a M v z
  rw [heq, intervalIntegral.integral_finsetSum]
  · let E : ℕ → ℝ := fun j ↦
      2 * (1 / (2 * (j : ℝ) + 1)) *
        (exp (-(((2 * (j : ℝ) + 1) * a) * v)) /
          (((2 * (j : ℝ) + 1) * a) ^ 2 * n))
    have hterm (j : ℕ) :
        (2 / a) * (2 - v / n) * (1 / (2 * (j : ℝ) + 1) ^ 2) - E j ≤
        ∫ z in (0 : ℝ)..(2 * n), (2 * (1 / (2 * (j : ℝ) + 1))) *
          (bRho n z * bKernel ((2 * (j : ℝ) + 1) * a) v z) := by
      rw [intervalIntegral.integral_const_mul]
      let m : ℝ := 2 * (j : ℝ) + 1
      have hm : 0 < m := by dsimp [m]; positivity
      have h := integral_bKernel_ge hn (b := m * a) (mul_pos hm ha) hv0 hv1
      have hc : 0 ≤ 2 * (1 / m) := by positivity
      have hh := mul_le_mul_of_nonneg_left h hc
      convert hh using 1
      dsimp [E, m]
      field_simp
      ring
    have hs := sum_le_sum (s := range M) (fun j _ ↦ hterm j)
    rw [sum_sub_distrib] at hs
    -- The accumulated error is at most one.
    have ha2 : a ^ 2 * n = π ^ 2 / 4 := by
      dsimp [a, braessA]
      rw [div_pow, mul_pow, sq_sqrt hn0.le]
      field_simp
      ring
    have hE (j : ℕ) : E j ≤
        (2 / (a ^ 2 * n)) * (1 / (2 * (j : ℝ) + 1) ^ 2) := by
      let m : ℝ := 2 * (j : ℝ) + 1
      have hm : 1 ≤ m := by dsimp [m]; linarith [show (0 : ℝ) ≤ j from Nat.cast_nonneg j]
      have hexp : exp (-((m * a) * v)) ≤ 1 :=
        exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
      change 2 * (1 / m) * (exp (-((m * a) * v)) / ((m * a) ^ 2 * n)) ≤
        (2 / (a ^ 2 * n)) * (1 / m ^ 2)
      have hm0 : 0 < m := by linarith
      have h1 : 1 / m ≤ 1 := (div_le_one hm0).2 hm
      have hden : 0 < (m * a) ^ 2 * n := by positivity
      calc
        2 * (1 / m) * (exp (-((m * a) * v)) / ((m * a) ^ 2 * n))
            ≤ 2 * (1 / m) * (1 / ((m * a) ^ 2 * n)) := by gcongr
        _ ≤ 2 * 1 * (1 / ((m * a) ^ 2 * n)) := by gcongr
        _ = (2 / (a ^ 2 * n)) * (1 / m ^ 2) := by field_simp
    have hsumE : (∑ j ∈ range M, E j) ≤ 1 := by
      calc
        (∑ j ∈ range M, E j)
            ≤ ∑ j ∈ range M, (2 / (a ^ 2 * n)) * (1 / (2 * (j : ℝ) + 1) ^ 2) :=
              sum_le_sum fun j _ ↦ hE j
        _ = (2 / (a ^ 2 * n)) *
              ∑ j ∈ range M, (1 / (2 * (j : ℝ) + 1) ^ 2) := by rw [mul_sum]
        _ ≤ (2 / (a ^ 2 * n)) * (π ^ 2 / 8) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact sum_le_hasSum (range M) (fun j _ ↦ by positivity) hasSum_odd_inv_sq
        _ = 1 := by
          rw [ha2]
          field_simp
          ring
    dsimp [a] at *
    linarith
  · intro j _
    apply Continuous.intervalIntegrable
    unfold bRho bKernel
    fun_prop

private lemma tendsto_main_integral {n : ℕ} (hn : 0 < n) (v : ℝ) :
    Tendsto (fun M ↦
      (∑ j ∈ range M, (2 / braessA n) * (2 - v / n) * (1 / (2 * (j : ℝ) + 1) ^ 2)) - 1)
      atTop (𝓝 (π * √(n : ℝ) - braessA n * v - 1)) := by
  have h := ((hasSum_odd_inv_sq.mul_left ((2 / braessA n) * (2 - v / n))).tendsto_sum_nat).sub_const 1
  convert h using 2
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hs : 0 < √(n : ℝ) := sqrt_pos.2 hn0
  have hsq : √(n : ℝ) ^ 2 = n := sq_sqrt hn0.le
  unfold braessA
  field_simp
  nlinarith [hsq, pi_pos]

private lemma logarithmic_sum_lower {n : ℕ} (hn : 0 < n) {v : ℝ}
    (hv0 : 0 < v) (hv1 : v < 2 * n) (hne : ∀ k ≤ n, v ≠ braessZ n k) :
    π * √(n : ℝ) - braessA n * v - 9 / 2 ≤
      ∑ k ∈ range n, (bLog (braessA n * |braessZ n k - v|) +
        bLog (braessA n * (braessZ n k + v))) := by
  let a := braessA n
  let H := fun z ↦ bLog (a * |z - v|) + bLog (a * (z + v))
  obtain ⟨j, hj, hlv, hvr⟩ := exists_crossing_cell hn hv0 hv1 hne
  let l := braessZ n j
  let r := braessZ n (j + 1)
  let h := r - l
  let c := h ^ 2 / (4 * n)
  let p := (v - l) / h
  let J := ∫ t in (0 : ℝ)..1, (1 + c * (1 - 2 * t)) * (-log |t - p|)
  have ha : 0 < a := braessA_pos hn
  have hh : 0 < h := sub_pos.2 (braessZ_lt_succ hn hj)
  have hp0 : 0 < p := div_pos (sub_pos.2 hlv) hh
  have hp1 : p < 1 := (div_lt_one hh).2 (by dsimp [h]; linarith)
  have hc0 : 0 ≤ c := by dsimp [c]; positivity
  have hc1 : c ≤ 1 := cell_curvature_le_one hn hj
  have hJ := weighted_log_bounds hp0 hp1 hc0 hc1
  change J + (1 / 2) * log (p * (1 - p)) ≤ 2 ∧
    J + (1 / 2) * log p ≤ 2 + log 2 at hJ

  have hnode (k : ℕ) (hk : k ≤ n) :
      Tendsto (fun M ↦ bPart a M v (braessZ n k)) atTop (𝓝 (H (braessZ n k))) := by
    apply tendsto_bPart ha (hne k hk).symm
    have := braessZ_nonneg (n := n) (k := (k : ℝ)) (Nat.cast_nonneg k)
    linarith

  let U := bLog (a * v) + log 2 + 1 - log (a * h) + J
  let S := ∑ k ∈ range n, H (braessZ n k)
  have hfinite (M : ℕ) :
      ((∑ i ∈ range M, (2 / a) * (2 - v / n) * (1 / (2 * (i : ℝ) + 1) ^ 2)) - 1) +
        bPart a M v (braessZ n 0) / 2 - bPart a M v (braessZ n n) / 2 +
        (bPart a M v l + bPart a M v r) / 2 ≤ S + U := by
    have h1 := integral_bPart_lower (M := M) hn hv0.le hv1.le
    have h2 := global_quadrature (M := M) hn hj hlv hvr
    have h3 := crossing_integral_le (M := M) hn hj hlv hvr
    have hS : (∑ k ∈ range n, bPart a M v (braessZ n k)) ≤ S := by
      apply sum_le_sum
      intro k hk
      have hk' : k ≤ n := (mem_range.1 hk).le
      unfold bPart
      apply add_le_add
      · exact bOne_le ha (abs_pos.2 (sub_ne_zero.2 (hne k hk').symm)) M
      · apply bOne_le ha
        have := braessZ_nonneg (n := n) (k := (k : ℝ)) (Nat.cast_nonneg k)
        linarith
    dsimp [U, J, c, p, h, l, r, a] at *
    linarith

  have hlim := (((tendsto_main_integral hn v).add ((hnode 0 (Nat.zero_le n)).div_const 2)).sub
      ((hnode n le_rfl).div_const 2)).add
      (((hnode j hj.le).add (hnode (j + 1) hj)).div_const 2)
  have hlim' :
      (π * √(n : ℝ) - a * v - 1) + H (braessZ n 0) / 2 - H (braessZ n n) / 2 +
        (H l + H r) / 2 ≤ S + U :=
    le_of_tendsto hlim (Eventually.of_forall hfinite)

  have hH0 : H (braessZ n 0) = 2 * bLog (a * v) := by
    rw [braessZ_zero]
    dsimp [H]
    simp only [zero_sub, abs_neg, abs_of_pos hv0, zero_add]
    ring
  rw [hH0] at hlim'

  -- Distances from the neighboring nodes.
  have hvl : v - l = h * p := by dsimp [p]; field_simp
  have hrv : r - v = h * (1 - p) := by dsimp [p, h]; field_simp; ring
  have hbndL : log 2 - log (a * h) - log p ≤ bLog (a * (v - l)) := by
    have h1 := bLog_lower (mul_pos ha (sub_pos.2 hlv))
    have he : log (a * (v - l)) = log (a * h) + log p := by
      rw [hvl, ← mul_assoc, log_mul (mul_pos ha hh).ne' hp0.ne']
    linarith
  have hbndR : log 2 - log (a * h) - log (1 - p) ≤ bLog (a * (r - v)) := by
    have h1 := bLog_lower (mul_pos ha (sub_pos.2 hvr))
    have he : log (a * (r - v)) = log (a * h) + log (1 - p) := by
      rw [hrv, ← mul_assoc, log_mul (mul_pos ha hh).ne' (sub_pos.2 hp1).ne']
    linarith

  have hHl : bLog (a * (v - l)) ≤ H l := by
    dsimp [H]
    rw [abs_of_nonpos (sub_nonpos.2 hlv.le), neg_sub]
    have : 0 ≤ l := braessZ_nonneg (Nat.cast_nonneg j)
    linarith [bLog_nonneg (show 0 < a * (l + v) by nlinarith)]
  have hHr : bLog (a * (r - v)) ≤ H r := by
    dsimp [H]
    rw [abs_of_nonneg (sub_nonneg.2 hvr.le)]
    have : 0 ≤ r := braessZ_nonneg (Nat.cast_nonneg (j + 1))
    linarith [bLog_nonneg (show 0 < a * (r + v) by nlinarith)]

  change π * √(n : ℝ) - a * v - 9 / 2 ≤ S
  dsimp [U] at hlim'
  by_cases hlast : j + 1 = n
  · have hrn : r = braessZ n n := by dsimp [r]; rw [hlast]
    have hah : a * h = π := by
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
      have hs : 0 < √(n : ℝ) := sqrt_pos.2 hn0
      have hl : l = 2 * n - 2 * √(n : ℝ) := by
        dsimp [l]
        have : j = n - 1 := by omega
        rw [this]
        simp only [braessZ_def]
        have : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
          rw [Nat.cast_sub (show 1 ≤ n from hn)]
          ring
        rw [this, mul_one]
      have hr : r = 2 * n := hrn.trans (braessZ_self n)
      dsimp [h, a, braessA]
      rw [hr, hl]
      field_simp
      ring
    rw [hrn] at hlim'
    have hlogπ : 0 ≤ log π := log_nonneg (by linarith [Real.pi_gt_three])
    have hlog2 : log 2 < 1 := by linarith [log_two_lt_d9]
    have hrpos : 0 ≤ H (braessZ n n) := by
      rw [← hrn]
      have hrv0 : 0 < r := lt_trans hv0 hvr
      have := bLog_nonneg (mul_pos ha (sub_pos.2 hvr))
      have := bLog_nonneg (show 0 < a * (r + v) by nlinarith)
      dsimp [H]
      rw [abs_of_nonneg (sub_nonneg.2 hvr.le)]
      linarith
    rw [hah] at hlim' hbndL
    -- The right endpoint cancels with the boundary term.
    linarith [hJ.2]
  · have hj1 : j + 1 < n := by omega
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hs : 0 < √(n : ℝ) := sqrt_pos.2 hn0
    -- Before the last cell, the distance to the endpoint `2 n` is at least `2 √n`.
    have hvlast : v ≤ 2 * n - 2 * √(n : ℝ) := by
      have hmono := braessZ_mono (show j + 1 ≤ n - 1 by omega) (Nat.sub_le n 1)
      have heq : braessZ n ((n - 1 : ℕ) : ℝ) = 2 * n - 2 * √(n : ℝ) := by
        simp only [braessZ_def]
        rw [Nat.cast_sub (show 1 ≤ n from hn)]
        simp
      rw [heq] at hmono
      exact hvr.le.trans hmono
    have hdist : π ≤ a * (2 * n - v) := by
      have he : a * (2 * √(n : ℝ)) = π := by dsimp [a, braessA]; field_simp
      rw [← he]
      apply mul_le_mul_of_nonneg_left _ ha.le
      linarith
    have hend : H (braessZ n n) ≤ 1 := by
      rw [braessZ_self]
      dsimp [H]
      rw [abs_of_nonneg (sub_nonneg.2 hv1.le)]
      have h1 := bLog_antitone pi_pos hdist
      have h2 := bLog_antitone pi_pos (show π ≤ a * (2 * n + v) by nlinarith)
      linarith [bLog_pi_le]
    have hprod : log (p * (1 - p)) = log p + log (1 - p) :=
      log_mul hp0.ne' (sub_pos.2 hp1).ne'
    rw [hprod] at hJ
    linarith [hJ.1]


end TauCeti
