/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import TauCeti.RingTheory.Polynomial.Jacobi.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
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
in closed form (Szegő, (6.71.5)):

`discr Pₙ^{(α,β)} = 2^{-n(n-1)} ∏_{ν=1}^{n} ν^{ν-2n+2} (ν+α)^{ν-1} (ν+β)^{ν-1} (n+ν+α+β)^{n-ν}`.

`Polynomial.discr_jacobi` holds over every field of characteristic zero when `(n + α + β + 1)ₙ ≠ 0`,
that is, when `Pₙ^{(α,β)}` has degree `n`; `Polynomial.discr_jacobi_real` is the case of real
parameters with `-2 < α + β`, which contains the orthogonality range `-1 < α`, `-1 < β`.

The proof is by induction on `n` with both parameters raised by one: the derivative of
`Pₙ₊₁^{(α,β)}` is a multiple of `Pₙ^{(α+1,β+1)}`, and by the raising relation the resultant of the
two is a product of values of `Pₙ^{(α+1,β+1)}` at `±1` and its resultant with its own derivative.

## References

* G. Szegő, *Orthogonal Polynomials*, AMS Colloquium Publications 23, §6.71, (6.71.5).
-/

open Finset
open scoped Nat

namespace Polynomial

variable {K : Type*} [Field K] [CharZero K]

/-- The recursion for the discriminant of the Jacobi polynomials, from index `n` and parameters
`(α + 1, β + 1)` to index `n + 1` and parameters `(α, β)`, when both polynomials have full degree. -/
private theorem discr_jacobi_succ {α β : K} {n : ℕ}
    (h : (ascPochhammer K (n + 1)).smeval ((n + 1 : ℕ) + α + β + 1) ≠ 0)
    (h' : (ascPochhammer K n).smeval (n + (α + 1) + (β + 1) + 1) ≠ 0) :
    (n ! : K) ^ 2 * (2 ^ (2 * n) * (n + 1) ^ n) * (jacobi α β (n + 1)).discr =
      (n + 1) * (n + α + β + 2) ^ n * ((ascPochhammer K n).smeval (α + 2) *
        (ascPochhammer K n).smeval (β + 2)) * (jacobi (α + 1) (β + 1) n).discr := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [discr_of_degree_eq_one (degree_jacobi α β 1 h), ← C_1, -map_one]
  have hev : (n ! : K) ^ 2 * ((jacobi (α + 1) (β + 1) n).eval 1 *
      (jacobi (α + 1) (β + 1) n).eval (-1)) = (-1) ^ n *
        ((ascPochhammer K n).smeval (α + 2) * (ascPochhammer K n).smeval (β + 2)) := by
    have hfac : (n ! : K) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
    rw [eval_one_jacobi, eval_neg_one_jacobi, add_assoc α, add_assoc β, one_add_one_eq_two,
      Rat.smul_def, Rat.smul_def]
    push_cast
    field_simp
  have hder : C 2 * derivative (jacobi α β (n + 1)) =
      C (n + α + β + 2) * jacobi (α + 1) (β + 1) n := by
    rw [derivative_jacobi, Algebra.smul_def, ← mul_assoc, algebraMap_apply, ← C_mul]
    simp
  have hr := X_sub_one_mul_X_add_one_mul_derivative_jacobi_add_one α β n
  have hg := natDegree_jacobi α β (n + 1) h
  have hf := natDegree_jacobi (α + 1) (β + 1) n h'
  have hlg := coeff_jacobi_self_ne_zero h
  generalize jacobi α β (n + 1) = g, jacobi (α + 1) (β + 1) n = f at *
  -- The leading coefficients, and the resultants of `f` and `g` with their derivatives.
  have hlc := congrArg (fun p ↦ p.coeff n) hder
  simp only [coeff_C_mul, coeff_derivative] at hlc
  have hB := resultant_deriv (natDegree_pos_iff_degree_pos.1 (by omega : 0 < f.natDegree))
  have hG := resultant_deriv (natDegree_pos_iff_degree_pos.1 (by omega : 0 < g.natDegree))
  have hA := resultant_C_mul_right g (derivative g) (n + 1) n 2
  rw [hf, leadingCoeff, hf] at hB
  rw [hg, Nat.triangle_succ, Nat.add_sub_cancel, leadingCoeff, hg, pow_add] at hG
  rw [hder, resultant_C_mul_right, hG] at hA
  -- The raising relation computes the resultant of `f` and `g`.
  rw [eq_sub_iff_add_eq, nsmul_eq_mul, ← C_eq_natCast, mul_comm _ f, ← C_1] at hr
  have hR := resultant_C_mul_left g f (n + 1) n ((2 * (n + 1) : ℕ) : K)
  have hq : (C (β + 1) * (X - C 1) + C (α + 1) * (X + C 1)).natDegree ≤ 1 := by compute_degree
  have hX : ((X - C 1) * (X + C 1) : K[X]).natDegree ≤ 1 + 1 := by compute_degree
  rw [← hr, resultant_add_mul_left _ _ _ _ _ (by omega) hf.le,
    show n + 1 = 1 + 1 + (n - 1) by omega, resultant_mul_left_of_natDegree_le hX
      ((natDegree_derivative_le _).trans_eq (by rw [hf])) hf.le,
    resultant_mul_left_of_natDegree_le (natDegree_X_sub_C_le _) (natDegree_X_add_C _).le hf.le,
    resultant_X_sub_C_left _ _ _ hf.le, resultant_X_add_C_left _ _ _ hf.le, resultant_comm, hB,
    mul_comm (n - 1), (Nat.even_mul_pred_self n).neg_one_pow, one_mul] at hR
  push_cast [mul_pow] at hR
  have h1 (k : ℕ) : (-1 : K) ^ k ≠ 0 := pow_ne_zero k (neg_ne_zero.2 one_ne_zero)
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (h1 (n * (n - 1) / 2)) (h1 n)) hlg) ?_
  refine mul_left_cancel₀ (two_ne_zero (α := K)) ?_
  generalize (n + α + β + 2 : K) = s at *
  linear_combination -((n ! : K) ^ 2 * 2 ^ n * (n + 1) ^ n) * hA -
    (n ! : K) ^ 2 * s ^ (n + 1) * hR +
    s ^ (n + 1) * (-1) ^ (n * (n - 1) / 2) * f.coeff n * f.discr * hev -
    s ^ n * (-1) ^ (n * (n - 1) / 2) * (-1) ^ n * ((ascPochhammer K n).smeval (α + 2) *
      (ascPochhammer K n).smeval (β + 2)) * f.discr * hlc

/-- **The discriminant of the Jacobi polynomials** -/
public theorem discr_jacobi {α β : K} {n : ℕ}
    (h : (ascPochhammer K n).smeval (n + α + β + 1) ≠ 0) :
    (jacobi α β n).discr = (2 : K) ^ (-(n * (n - 1) : ℤ)) *
      ∏ ν ∈ Icc 1 n, ((ν : K) ^ ((ν : ℤ) - 2 * n + 2) * (ν + α) ^ (ν - 1) *
        (ν + β) ^ (ν - 1) * (n + ν + α + β) ^ (n - ν)) := by
  induction n generalizing α β with
  | zero => simp [← C_1, -map_one]
  | succ n ih =>
    have h' : (ascPochhammer K n).smeval (n + (α + 1) + (β + 1) + 1) ≠ 0 := by
      rw [← eval_eq_smeval, TauCeti.ascPochhammer_succ_eval_left] at h
      convert right_ne_zero_of_mul h using 1
      rw [← eval_eq_smeval]
      push_cast
      ring_nf
    have hz (i k : ℕ) (e : ℤ) : ((i + 1 : ℕ) : K) ^ k * ((i + 1 : ℕ) : K) ^ e =
        ((i + 1 : ℕ) : K) ^ (k + e) := by
      rw [zpow_add₀ (Nat.cast_ne_zero.2 i.succ_ne_zero), zpow_natCast]
    -- The powers of `ν`, with the factor `ν = n + 1` split off.
    have hν : (n ! : K) ^ 2 * ((n + 1 : ℕ) : K) ^ n *
        ∏ i ∈ range (n + 1), ((i + 1 : ℕ) : K) ^ (((i + 1 : ℕ) : ℤ) - 2 * (n + 1 : ℕ) + 2) =
        (∏ i ∈ range n, ((i + 1 : ℕ) : K) ^ (((i + 1 : ℕ) : ℤ) - 2 * n + 2)) * (n + 1 : ℕ) := by
      rw [prod_range_succ, mul_mul_mul_comm, ← prod_range_add_one_eq_factorial, Nat.cast_prod,
        ← prod_pow, ← prod_mul_distrib, hz]
      congr 1
      · refine prod_congr rfl fun i _ ↦ ?_
        rw [hz]
        congr 1
        push_cast
        ring
      · convert zpow_one _ using 2
        push_cast
        ring
    -- The other powers, with the factor `ν = 1` split off.
    have hs : ∏ i ∈ range (n + 1), (((i + 1 : ℕ) + α) ^ i * ((i + 1 : ℕ) + β) ^ i *
        ((n + 1 : ℕ) + (i + 1 : ℕ) + α + β) ^ (n + 1 - (i + 1))) =
        ((ascPochhammer K n).smeval (α + 2) * (ascPochhammer K n).smeval (β + 2)) *
          (∏ i ∈ range n, (((i + 1 : ℕ) + (α + 1)) ^ i * ((i + 1 : ℕ) + (β + 1)) ^ i *
            (n + (i + 1 : ℕ) + (α + 1) + (β + 1)) ^ (n - (i + 1)))) * (n + α + β + 2) ^ n := by
      rw [prod_range_succ', ← eval_eq_smeval, ← eval_eq_smeval,
        TauCeti.ascPochhammer_eval_eq_prod_range, TauCeti.ascPochhammer_eval_eq_prod_range,
        ← prod_mul_distrib, ← prod_mul_distrib]
      congr 1
      · refine prod_congr rfl fun i _ ↦ ?_
        rw [Nat.add_sub_add_right]
        push_cast
        ring
      · simp only [zero_add, Nat.add_sub_cancel]
        push_cast
        ring
    have h2 : (2 : K) ^ (-(n * (n - 1) : ℤ)) =
        2 ^ (2 * n) * 2 ^ (-((n + 1 : ℕ) * ((n + 1 : ℕ) - 1) : ℤ)) := by
      rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]
      congr 1
      push_cast
      ring
    have hfac : (n ! : K) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
    refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hfac) (mul_ne_zero
      (pow_ne_zero (2 * n) two_ne_zero) (pow_ne_zero n (Nat.cast_add_one_ne_zero n)))) ?_
    rw [discr_jacobi_succ h h', ih h', h2]
    simp only [prod_Icc_one_eq_prod_range, Nat.add_sub_cancel, mul_assoc ((_ : K) ^ (_ : ℤ)),
      prod_mul_distrib (f := fun i : ℕ ↦ ((i + 1 : ℕ) : K) ^ (_ : ℤ))]
    rw [hs]
    linear_combination -(2 ^ (2 * n) * 2 ^ (-((n + 1 : ℕ) * ((n + 1 : ℕ) - 1) : ℤ)) *
      ((ascPochhammer K n).smeval (α + 2) * (ascPochhammer K n).smeval (β + 2)) *
      (∏ i ∈ range n, (((i + 1 : ℕ) + (α + 1)) ^ i * ((i + 1 : ℕ) + (β + 1)) ^ i *
        (n + (i + 1 : ℕ) + (α + 1) + (β + 1)) ^ (n - (i + 1)))) * (n + α + β + 2) ^ n) * hν

/-- **The discriminant of the Jacobi polynomials over `ℝ`** -/
public theorem discr_jacobi_real {α β : ℝ} (h : -2 < α + β) (n : ℕ) :
    (jacobi α β n).discr = (2 : ℝ) ^ (-(n * (n - 1) : ℤ)) *
      ∏ ν ∈ Icc 1 n, ((ν : ℝ) ^ ((ν : ℤ) - 2 * n + 2) * (ν + α) ^ (ν - 1) *
        (ν + β) ^ (ν - 1) * (n + ν + α + β) ^ (n - ν)) :=
  discr_jacobi (ascPochhammer_smeval_ne_zero_of_neg_two_lt_add h n)

end Polynomial
