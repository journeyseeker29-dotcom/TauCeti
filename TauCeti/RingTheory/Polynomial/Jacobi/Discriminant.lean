/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import TauCeti.RingTheory.Polynomial.Jacobi.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.RingTheory.Polynomial.Jacobi.Derivative
import TauCeti.RingTheory.Polynomial.Pochhammer
import TauCeti.RingTheory.Polynomial.Resultant.Basic

/-!
# The discriminant of the Jacobi polynomials

This file computes the discriminant of the Jacobi polynomial `Pₙ^{(α,β)} = Polynomial.jacobi α β n`
in closed form.
-/

open Finset
open scoped Nat

namespace Polynomial

variable {K : Type*} [Field K] [CharZero K]

/-- The resultant of `Pₙ₊₁^{(α,β)}` and `Pₙ^{(α+1,β+1)}`, by the raising relation. -/
private theorem resultant_jacobi_succ {α β : K} {n : ℕ} (hn : 0 < n)
    (hd : (jacobi (α + 1) (β + 1) n).natDegree = n) :
    (2 * (n + 1) : K) ^ n * (jacobi α β (n + 1)).resultant (jacobi (α + 1) (β + 1) n) (n + 1) n =
      (jacobi (α + 1) (β + 1) n).eval 1 * (jacobi (α + 1) (β + 1) n).eval (-1) *
        ((-1) ^ (n * (n - 1) / 2) * (jacobi (α + 1) (β + 1) n).coeff n *
          (jacobi (α + 1) (β + 1) n).discr) := by
  have hr := X_sub_one_mul_X_add_one_mul_derivative_jacobi_add_one α β n
  have h0 := resultant_deriv (natDegree_pos_iff_degree_pos.1 (hd.symm ▸ hn))
  rw [hd, leadingCoeff, hd] at h0
  generalize jacobi (α + 1) (β + 1) n = f at *
  have hq : (C (β + 1) * (X - 1) + C (α + 1) * (X + 1) : K[X]).natDegree ≤ 1 := by compute_degree
  have hX : ((X - C 1) * (X + C 1) : K[X]).natDegree ≤ 1 + 1 := by compute_degree
  have hr' : C (2 * (n + 1) : K) * jacobi α β (n + 1) = (X - C 1) * (X + C 1) * derivative f +
      f * (C (β + 1) * (X - 1) + C (α + 1) * (X + 1)) := by
    simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, map_add,
      map_one, map_mul, map_ofNat, map_natCast] at hr ⊢
    linear_combination -hr
  rw [← resultant_C_mul_left, hr', resultant_add_mul_left _ _ _ _ _ (by omega) hd.le,
    show n + 1 = 1 + 1 + (n - 1) by omega, resultant_mul_left_of_natDegree_le hX
      ((natDegree_derivative_le f).trans_eq (by rw [hd])) hd.le,
    resultant_mul_left_of_natDegree_le (natDegree_X_sub_C_le _) (natDegree_X_add_C _).le hd.le,
    resultant_X_sub_C_left _ _ _ hd.le, resultant_X_add_C_left _ _ _ hd.le, resultant_comm, h0,
    mul_comm (n - 1), (Nat.even_mul_pred_self n).neg_one_pow, one_mul]

/-- One step of the recursion for the discriminant. -/
private theorem discr_jacobi_succ {α β : K} {n : ℕ}
    (h : (ascPochhammer K (n + 1)).smeval ((n + 1 : ℕ) + α + β + 1) ≠ 0)
    (h' : (ascPochhammer K n).smeval (n + (α + 1) + (β + 1) + 1) ≠ 0) :
    (n ! : K) ^ 2 * (4 * (n + 1)) ^ n * (jacobi α β (n + 1)).discr =
      (n + 1) * (n + α + β + 2) ^ n * ((ascPochhammer K n).smeval (α + 2) *
        (ascPochhammer K n).smeval (β + 2)) * (jacobi (α + 1) (β + 1) n).discr := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [discr_of_degree_eq_one (degree_jacobi α β 1 h), jacobi_zero, ← C_1, discr_C]
    simp
  have hfac : (n ! : K) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  have hd := natDegree_jacobi α β (n + 1) h
  have hB := resultant_jacobi_succ hn (natDegree_jacobi (α + 1) (β + 1) n h')
  have hlc := coeff_jacobi_self_ne_zero h
  have hder : derivative (jacobi α β (n + 1)) =
      C ((n + α + β + 2) / 2) * jacobi (α + 1) (β + 1) n := by
    rw [derivative_jacobi, Algebra.smul_def, ← mul_assoc, algebraMap_apply, ← C_mul]
    congr 2
    simp [div_eq_inv_mul]
  have hD : (jacobi α β (n + 1)).coeff (n + 1) * (n + 1) =
      (n + α + β + 2) / 2 * (jacobi (α + 1) (β + 1) n).coeff n := by
    rw [← coeff_C_mul, ← hder, coeff_derivative]
  have hA := resultant_deriv (natDegree_pos_iff_degree_pos.1 (hd.symm ▸ n.succ_pos))
  rw [hd, Nat.triangle_succ, Nat.add_sub_cancel, hder, resultant_C_mul_right, leadingCoeff, hd,
    pow_add, pow_succ ((_ : K) / 2)] at hA
  have h1 : (n ! : K) * (jacobi (α + 1) (β + 1) n).eval 1 =
      (ascPochhammer K n).smeval (α + 2) := by
    rw [eval_one_jacobi, add_assoc, one_add_one_eq_two, Rat.smul_def]
    push_cast
    field_simp
  have h2 : (n ! : K) * (jacobi (α + 1) (β + 1) n).eval (-1) =
      (-1) ^ n * (ascPochhammer K n).smeval (β + 2) := by
    rw [eval_neg_one_jacobi, add_assoc, one_add_one_eq_two, Rat.smul_def]
    push_cast
    field_simp
  have h4 : (4 * (n + 1) : K) ^ n = 2 ^ n * (2 * (n + 1)) ^ n := by rw [← mul_pow]; ring
  have hs : (n + α + β + 2 : K) ^ n = 2 ^ n * ((n + α + β + 2) / 2) ^ n := by
    rw [← mul_pow, mul_div_cancel₀ _ two_ne_zero]
  rw [h4, hs, ← h1]
  generalize (2 * (n + 1) : K) ^ n = k at *
  generalize (n + α + β + 2 : K) / 2 = c at *
  sorry

/-- The recursion of the closed form. -/
private theorem prod_discr_jacobi_succ (α β : K) (n : ℕ) :
    (n ! : K) ^ 2 * (n + 1) ^ n * ∏ ν ∈ Icc 1 (n + 1),
        ((ν : K) ^ ((ν : ℤ) - 2 * (n + 1 : ℕ) + 2) * (ν + α) ^ (ν - 1) * (ν + β) ^ (ν - 1) *
          ((n + 1 : ℕ) + ν + α + β) ^ (n + 1 - ν)) =
      (n + 1) * (n + α + β + 2) ^ n * ((ascPochhammer K n).smeval (α + 2) *
        (ascPochhammer K n).smeval (β + 2)) * ∏ ν ∈ Icc 1 n,
        ((ν : K) ^ ((ν : ℤ) - 2 * n + 2) * (ν + (α + 1)) ^ (ν - 1) * (ν + (β + 1)) ^ (ν - 1) *
          (n + ν + (α + 1) + (β + 1)) ^ (n - ν)) := by
  have hγ (a : K) : ∏ i ∈ range (n + 1), (((i + 1 : ℕ) : K) + a) ^ i =
      (ascPochhammer K n).smeval (a + 2) *
        ∏ i ∈ range n, (((i + 1 : ℕ) : K) + (a + 1)) ^ i := by
    rw [prod_range_succ', pow_zero, mul_one, ← eval_eq_smeval, ascPochhammer_eval_eq_prod_range,
      ← prod_mul_distrib]
    refine prod_congr rfl fun i _ ↦ ?_
    push_cast
    ring
  have hs : ∏ i ∈ range (n + 1), (((n + 1 : ℕ) : K) + (i + 1 : ℕ) + α + β) ^ (n + 1 - (i + 1)) =
      (n + α + β + 2) ^ n *
        ∏ i ∈ range n, ((n : K) + (i + 1 : ℕ) + (α + 1) + (β + 1)) ^ (n - (i + 1)) := by
    rw [prod_range_succ', mul_comm]
    congr 1
    · simp only [zero_add, Nat.add_sub_cancel]
      push_cast
      ring
    · refine prod_congr rfl fun i _ ↦ ?_
      rw [Nat.add_sub_add_right]
      push_cast
      ring
  have hν : (n ! : K) ^ 2 * (n + 1) ^ n *
      ∏ i ∈ range (n + 1), ((i + 1 : ℕ) : K) ^ (((i + 1 : ℕ) : ℤ) - 2 * (n + 1 : ℕ) + 2) =
      (n + 1) * ∏ i ∈ range n, ((i + 1 : ℕ) : K) ^ (((i + 1 : ℕ) : ℤ) - 2 * n + 2) := by
    have hterm (i : ℕ) : ((i + 1 : ℕ) : K) ^ (((i + 1 : ℕ) : ℤ) - 2 * n + 2) =
        ((i + 1 : ℕ) : K) ^ 2 *
          ((i + 1 : ℕ) : K) ^ (((i + 1 : ℕ) : ℤ) - 2 * (n + 1 : ℕ) + 2) := by
      rw [← zpow_natCast, ← zpow_add₀ (Nat.cast_ne_zero.2 i.succ_ne_zero)]
      congr 1
      push_cast
      ring
    have hlast : (n + 1 : K) ^ n * ((n + 1 : ℕ) : K) ^ (((n + 1 : ℕ) : ℤ) - 2 * (n + 1 : ℕ) + 2) =
        n + 1 := by
      rw [← Nat.cast_succ, ← zpow_natCast, ← zpow_add₀ (Nat.cast_ne_zero.2 n.succ_ne_zero)]
      convert zpow_one _ using 2
      push_cast
      ring
    rw [prod_congr rfl fun i _ ↦ hterm i, prod_mul_distrib, prod_pow, ← Nat.cast_prod,
      prod_range_add_one_eq_factorial, prod_range_succ]
    linear_combination (n ! : K) ^ 2 * (∏ i ∈ range n,
      ((i + 1 : ℕ) : K) ^ (((i + 1 : ℕ) : ℤ) - 2 * (n + 1 : ℕ) + 2)) * hlast
  simp only [prod_Icc_one_eq_prod_range, prod_mul_distrib, Nat.add_sub_cancel]
  rw [hγ, hγ, hs]
  linear_combination (ascPochhammer K n).smeval (α + 2) * hν

/-- **The discriminant of the Jacobi polynomials**. -/
public theorem discr_jacobi {α β : K} {n : ℕ}
    (h : (ascPochhammer K n).smeval (n + α + β + 1) ≠ 0) :
    (jacobi α β n).discr = (2 : K) ^ (-(n * (n - 1) : ℤ)) *
      ∏ ν ∈ Icc 1 n, ((ν : K) ^ ((ν : ℤ) - 2 * n + 2) * (ν + α) ^ (ν - 1) *
        (ν + β) ^ (ν - 1) * (n + ν + α + β) ^ (n - ν)) := by
  induction n generalizing α β with
  | zero => rw [jacobi_zero, ← C_1, discr_C]; simp
  | succ n ih =>
    have h' : (ascPochhammer K n).smeval (n + (α + 1) + (β + 1) + 1) ≠ 0 := by
      rw [← eval_eq_smeval, ascPochhammer_succ_eval_left] at h
      rw [← eval_eq_smeval]
      convert right_ne_zero_of_mul h using 2
      push_cast
      ring
    have h2 : (2 : K) ^ (-(n * (n - 1) : ℤ)) =
        4 ^ n * 2 ^ (-((n + 1 : ℕ) * ((n + 1 : ℕ) - 1) : ℤ)) := by
      rw [show (4 : K) = 2 ^ 2 by norm_num, ← pow_mul, ← zpow_natCast,
        ← zpow_add₀ two_ne_zero]
      congr 1
      push_cast
      ring
    have hfac : (n ! : K) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
    refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hfac)
      (pow_ne_zero n (mul_ne_zero four_ne_zero (Nat.cast_add_one_ne_zero n)))) ?_
    rw [discr_jacobi_succ h h', ih h', h2, mul_pow 4]
    linear_combination -(4 ^ n * 2 ^ (-((n + 1 : ℕ) * ((n + 1 : ℕ) - 1) : ℤ))) *
      prod_discr_jacobi_succ α β n

/-- **The discriminant of the Jacobi polynomials over `ℝ`**. -/
public theorem discr_jacobi_real {α β : ℝ} (h : -2 < α + β) (n : ℕ) :
    (jacobi α β n).discr = (2 : ℝ) ^ (-(n * (n - 1) : ℤ)) *
      ∏ ν ∈ Icc 1 n, ((ν : ℝ) ^ ((ν : ℤ) - 2 * n + 2) * (ν + α) ^ (ν - 1) *
        (ν + β) ^ (ν - 1) * (n + ν + α + β) ^ (n - ν)) :=
  discr_jacobi (ascPochhammer_smeval_ne_zero_of_neg_two_lt_add h n)

example {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    (jacobi α β n).discr = (2 : ℝ) ^ (-(n * (n - 1) : ℤ)) *
      ∏ ν ∈ Finset.Icc 1 n, ((ν : ℝ) ^ ((ν : ℤ) - 2 * n + 2) * (ν + α) ^ (ν - 1) *
        (ν + β) ^ (ν - 1) * (n + ν + α + β) ^ (n - ν)) :=
  discr_jacobi_real (by linarith) n

end Polynomial
