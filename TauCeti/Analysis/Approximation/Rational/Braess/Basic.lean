/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Analysis.Approximation.Rational.Newman
import TauCeti.Algebra.Order.BigOperators.Ring.Finset

/-!
# Braess's rational approximation of `|x|`

Braess's knots give a rational function of type `(n + 1, n)` whose error against `|x|` on
`[-1, 1]` has the sharp root-exponential rate `exp (-π √n)`. The construction starts from the
nodes `ξ_k = exp (-a z_k)` with `z_k = 2n - 2 √(n (n - k))` and `a = π / (2 √n)`, forms the
auxiliary product `P(x) = ∏_{k < n} (x + ξ_k) (x + 1 / ξ_k)`, and transfers it to `[0, 1]` by
the substitution `z = 2x / (1 + x²)`. The transferred knots are truncated below by
`z₀ = 3n exp (-π √n + 5)`, which produces a polynomial `p` of degree `n`. The rational
function is the Newman quotient `x (p(x) - p(-x)) / (p(x) + p(-x))`.

## Main definitions

* `TauCeti.braessA`, `TauCeti.braessZ`, `TauCeti.braessXi`: the scale, the nodes in the
  logarithmic coordinate, and the knots `ξ_k`.
* `TauCeti.braessPhi`: the substitution `x ↦ 2x / (1 + x²)`.
* `TauCeti.braessZ0`, `TauCeti.braessZeta`: the truncation level and the transferred knots.
* `TauCeti.braessAuxPoly`, `TauCeti.braessPoly`, `TauCeti.braessFun`: the auxiliary product,
  the transferred polynomial, and the rational function.

## Main statements

* `TauCeti.abs_braessPoly_neg_div_eq`: without truncation, `|p(-φ(x)) / p(φ(x))|` equals
  `|P(-x) / P(x)|`.
* `TauCeti.abs_braessZeta_sub_div_le`: truncation only decreases each factor of the quotient.
* `TauCeti.exists_mem_rationalSet_eq_braessFun`: Braess's function lies in
  `rationalSet (-1) 1 (n + 1) n`.
* `TauCeti.sub_braessFun`: for `x ≥ 0` the error is `2 x p(-x) / (p(x) + p(-x))`.

## References

* D. Braess, *Nonlinear Approximation Theory*, Springer, 1986, Chapter V, §5E, pp. 153–157.
-/

public section

noncomputable section

open Finset Polynomial Real Set

namespace TauCeti

/-! ### The substitution `x ↦ 2x / (1 + x²)` -/

/-- The substitution `φ(x) = 2x / (1 + x²)` used to transfer Braess's knots to `[0, 1]`. -/
def braessPhi (x : ℝ) : ℝ :=
  2 * x / (1 + x ^ 2)

theorem braessPhi_def (x : ℝ) : braessPhi x = 2 * x / (1 + x ^ 2) :=
  (rfl)

@[simp]
theorem braessPhi_zero : braessPhi 0 = 0 := by
  simp [braessPhi_def]

@[simp]
theorem braessPhi_one : braessPhi 1 = 1 := by
  norm_num [braessPhi_def]

theorem one_add_sq_pos (x : ℝ) : 0 < 1 + x ^ 2 := by
  positivity

theorem braessPhi_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ braessPhi x := by
  rw [braessPhi_def]
  positivity

theorem braessPhi_pos {x : ℝ} (hx : 0 < x) : 0 < braessPhi x := by
  rw [braessPhi_def]
  positivity

theorem braessPhi_le_one (x : ℝ) : braessPhi x ≤ 1 := by
  rw [braessPhi_def, div_le_one (one_add_sq_pos x)]
  nlinarith [sq_nonneg (x - 1)]

theorem self_le_braessPhi {x : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 1) : x ≤ braessPhi x := by
  rw [braessPhi_def, le_div_iff₀ (one_add_sq_pos x)]
  nlinarith [mul_nonneg hx (sub_nonneg.2 hx₁)]

theorem braessPhi_le_two_mul {x : ℝ} (hx : 0 ≤ x) : braessPhi x ≤ 2 * x := by
  rw [braessPhi_def, div_le_iff₀ (one_add_sq_pos x)]
  nlinarith [sq_nonneg x]

theorem braessPhi_inv {x : ℝ} (hx : x ≠ 0) : braessPhi x⁻¹ = braessPhi x := by
  rw [braessPhi_def, braessPhi_def]
  field_simp [hx, (one_add_sq_pos x).ne', (one_add_sq_pos x⁻¹).ne']
  ring

/-- The inverse of `braessPhi` on `[0, 1]`. -/
def braessPhiInv (t : ℝ) : ℝ :=
  if t = 0 then 0 else (1 - √(1 - t ^ 2)) / t

theorem braessPhiInv_zero : braessPhiInv 0 = 0 := by
  simp [braessPhiInv]

theorem braessPhiInv_nonneg {t : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1) : 0 ≤ braessPhiInv t := by
  obtain rfl | ht := ht.eq_or_lt
  · simp [braessPhiInv]
  · rw [braessPhiInv, ite_eq_right ht.ne']
    refine div_nonneg ?_ ht.le
    have hs : √(1 - t ^ 2) ≤ 1 :=
      (sqrt_le_iff.2 ⟨zero_le_one, by nlinarith [sq_nonneg t]⟩)
    linarith

theorem braessPhiInv_le_one {t : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1) : braessPhiInv t ≤ 1 := by
  obtain rfl | ht := ht.eq_or_lt
  · simp [braessPhiInv]
  · rw [braessPhiInv, ite_eq_right ht.ne', div_le_iff₀ ht]
    have : 1 - t ≤ √(1 - t ^ 2) := by
      rw [← sqrt_sq (sub_nonneg.2 ht₁)]
      exact sqrt_le_sqrt (by nlinarith)
    linarith

theorem braessPhi_braessPhiInv {t : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1) :
    braessPhi (braessPhiInv t) = t := by
  obtain rfl | ht := ht.eq_or_lt
  · simp [braessPhiInv]
  · have hsq : 0 ≤ 1 - t ^ 2 := by nlinarith
    set s := √(1 - t ^ 2)
    have hs : s ^ 2 = 1 - t ^ 2 := sq_sqrt hsq
    rw [braessPhiInv, ite_eq_right ht.ne', braessPhi_def]
    field_simp [ht.ne']
    nlinarith

theorem braessPhi_add (x y : ℝ) :
    braessPhi x + braessPhi y =
      2 * (x + y) * (1 + x * y) / ((1 + x ^ 2) * (1 + y ^ 2)) := by
  simp only [braessPhi_def]
  field_simp [(one_add_sq_pos x).ne', (one_add_sq_pos y).ne']
  ring

theorem braessPhi_sub (x y : ℝ) :
    braessPhi y - braessPhi x =
      2 * (y - x) * (1 - x * y) / ((1 + x ^ 2) * (1 + y ^ 2)) := by
  simp only [braessPhi_def]
  field_simp [(one_add_sq_pos x).ne', (one_add_sq_pos y).ne']
  ring

/-! ### Braess's knots -/

/-- The scale `a = π / (2 √n)` of Braess's knots. -/
def braessA (n : ℕ) : ℝ :=
  π / (2 * √n)

/-- The node `z_k = 2n - 2 √(n (n - k))` in the logarithmic coordinate. -/
def braessZ (n : ℕ) (k : ℝ) : ℝ :=
  2 * n - 2 * √(n * (n - k))

/-- Braess's knot `ξ_k = exp (-a z_k)`. -/
def braessXi (n k : ℕ) : ℝ :=
  exp (-(braessA n * braessZ n k))

/-- The truncation level `z₀ = 3n exp (-π √n + 5)`. -/
def braessZ0 (n : ℕ) : ℝ :=
  3 * n * exp (-(π * √n) + 5)

/-- The transferred and truncated knot `ζ_k = max (z₀, φ(ξ_k))`. -/
def braessZeta (n k : ℕ) : ℝ :=
  max (braessZ0 n) (braessPhi (braessXi n k))

theorem braessA_def (n : ℕ) : braessA n = π / (2 * √n) := (rfl)

theorem braessZ_def (n : ℕ) (k : ℝ) : braessZ n k = 2 * n - 2 * √(n * (n - k)) := (rfl)

theorem braessXi_def (n k : ℕ) : braessXi n k = exp (-(braessA n * braessZ n k)) := (rfl)

theorem braessZ0_def (n : ℕ) : braessZ0 n = 3 * n * exp (-(π * √n) + 5) := (rfl)

theorem braessZeta_def (n k : ℕ) :
    braessZeta n k = max (braessZ0 n) (braessPhi (braessXi n k)) := (rfl)

theorem braessA_pos {n : ℕ} (hn : 0 < n) : 0 < braessA n := by
  have : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [braessA]
  positivity

theorem braessZ_nonneg {n : ℕ} {k : ℝ} (hk₀ : 0 ≤ k) : 0 ≤ braessZ n k := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hsq : √(n * ((n : ℝ) - k)) ≤ n := by
    rw [← sqrt_sq hn]
    refine sqrt_le_sqrt ?_
    have hnk : (n : ℝ) - k ≤ n := by linarith
    simpa [sq] using mul_le_mul_of_nonneg_left hnk hn
  rw [braessZ]
  linarith

theorem braessXi_pos (n k : ℕ) : 0 < braessXi n k :=
  exp_pos _

theorem braessXi_le_one {n k : ℕ} (hn : 0 < n) : braessXi n k ≤ 1 := by
  rw [braessXi, exp_le_one_iff, neg_nonpos]
  exact mul_nonneg (braessA_pos hn).le (braessZ_nonneg (Nat.cast_nonneg k))

theorem braessZ0_pos {n : ℕ} (hn : 0 < n) : 0 < braessZ0 n := by
  have : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [braessZ0]
  positivity

theorem braessZeta_pos {n k : ℕ} (hn : 0 < n) : 0 < braessZeta n k :=
  (braessZ0_pos hn).trans_le (le_max_left _ _)

theorem braessZeta_ge_phi (n k : ℕ) : braessPhi (braessXi n k) ≤ braessZeta n k :=
  le_max_right _ _

theorem braessZeta_ge_z0 (n k : ℕ) : braessZ0 n ≤ braessZeta n k :=
  le_max_left _ _

/-! ### The auxiliary product and the transferred polynomial -/

/-- Braess's auxiliary polynomial `P(x) = ∏_{k < n} (x + ξ_k) (x + 1 / ξ_k)`. -/
def braessAuxPoly (n : ℕ) : ℝ[X] :=
  ∏ k ∈ range n, (X + C (braessXi n k)) * (X + C (braessXi n k)⁻¹)

/-- The polynomial `p(x) = ∏_{k < n} (x + ζ_k)` of Braess's construction. -/
def braessPoly (n : ℕ) : ℝ[X] :=
  ∏ k ∈ range n, (X + C (braessZeta n k))

/-- Braess's rational function `x (p(x) - p(-x)) / (p(x) + p(-x))`. -/
def braessFun (n : ℕ) (x : ℝ) : ℝ :=
  x * ((braessPoly n).eval x - (braessPoly n).eval (-x)) /
    ((braessPoly n).eval x + (braessPoly n).eval (-x))

theorem braessAuxPoly_def (n : ℕ) :
    braessAuxPoly n = ∏ k ∈ range n, (X + C (braessXi n k)) * (X + C (braessXi n k)⁻¹) :=
  (rfl)

theorem braessPoly_def (n : ℕ) : braessPoly n = ∏ k ∈ range n, (X + C (braessZeta n k)) :=
  (rfl)

theorem eval_braessAuxPoly (n : ℕ) (x : ℝ) :
    (braessAuxPoly n).eval x =
      ∏ k ∈ range n, (x + braessXi n k) * (x + (braessXi n k)⁻¹) := by
  simp [braessAuxPoly_def, eval_prod]

theorem eval_braessPoly (n : ℕ) (x : ℝ) :
    (braessPoly n).eval x = ∏ k ∈ range n, (x + braessZeta n k) := by
  simp [braessPoly_def, eval_prod]

theorem monic_braessPoly (n : ℕ) : (braessPoly n).Monic :=
  monic_prod_of_monic _ _ fun _ _ ↦ monic_X_add_C _

@[simp]
theorem natDegree_braessPoly (n : ℕ) : (braessPoly n).natDegree = n := by
  rw [braessPoly_def, natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_add_C _]
  simp

theorem eval_braessPoly_pos {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 0 ≤ x) :
    0 < (braessPoly n).eval x := by
  rw [eval_braessPoly]
  exact prod_pos fun k _ ↦ add_pos_of_nonneg_of_pos hx (braessZeta_pos hn)

theorem eval_braessPoly_add_eval_neg_pos {n : ℕ} (hn : 0 < n) (x : ℝ) :
    0 < (braessPoly n).eval x + (braessPoly n).eval (-x) := by
  simpa only [eval_braessPoly] using
    prod_add_add_prod_neg_add_pos (fun k _ ↦ braessZeta_pos (k := k) hn) x

theorem braessFun_def (n : ℕ) (x : ℝ) :
    braessFun n x =
      x * ((braessPoly n).eval x - (braessPoly n).eval (-x)) /
        ((braessPoly n).eval x + (braessPoly n).eval (-x)) :=
  (rfl)

@[simp]
theorem braessFun_apply_zero (n : ℕ) : braessFun n 0 = 0 := by
  simp [braessFun_def]

theorem braessFun_neg (n : ℕ) (x : ℝ) : braessFun n (-x) = braessFun n x := by
  rw [braessFun_def, braessFun_def, neg_neg, add_comm ((braessPoly n).eval (-x))]
  ring

/-- **Braess's function is a rational function of type `(n + 1, n)`** without poles on
`[-1, 1]`. -/
theorem exists_mem_rationalSet_eq_braessFun {n : ℕ} (hn : 0 < n) :
    ∃ g ∈ rationalSet (-1) 1 (n + 1) n, ∀ x : Icc (-1 : ℝ) 1, g x = braessFun n x :=
  exists_mem_rationalSet_eq_mul_sub_div_add (natDegree_braessPoly n).le
    fun x _ ↦ (eval_braessPoly_add_eval_neg_pos hn x).ne'

/-- For `x ≥ 0` the error of Braess's function against `x` is
`2 x p(-x) / (p(x) + p(-x))`. -/
theorem sub_braessFun {n : ℕ} (hn : 0 < n) (x : ℝ) :
    x - braessFun n x =
      2 * x * (braessPoly n).eval (-x) /
        ((braessPoly n).eval x + (braessPoly n).eval (-x)) := by
  rw [braessFun_def, sub_div' (eval_braessPoly_add_eval_neg_pos hn x).ne']
  ring

theorem abs_eval_braessPoly_neg_lt {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 0 < x) :
    |(braessPoly n).eval (-x)| < (braessPoly n).eval x := by
  rw [eval_braessPoly, eval_braessPoly]
  refine abs_prod_lt_prod (fun k _ ↦ add_pos hx (braessZeta_pos hn)) (fun k _ ↦ ?_)
    ⟨0, mem_range.2 hn, ?_⟩
  · exact (abs_lt.2 ⟨by linarith [braessZeta_pos (n := n) (k := k) hn],
      by linarith [braessZeta_pos (n := n) (k := k) hn]⟩).le
  · exact abs_lt.2 ⟨by linarith [braessZeta_pos (n := n) (k := 0) hn],
      by linarith [braessZeta_pos (n := n) (k := 0) hn]⟩

/-! ### The error in terms of the quotient -/

/-- If every knot is at least `x ≥ 0`, the error of Braess's function is at most `x`. -/
theorem abs_sub_braessFun_le_self {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 0 ≤ x)
    (hk : ∀ k ∈ range n, x ≤ braessZeta n k) : |x - braessFun n x| ≤ x := by
  have hD := eval_braessPoly_add_eval_neg_pos hn x
  have hQ : 0 ≤ (braessPoly n).eval (-x) := by
    rw [eval_braessPoly]
    exact prod_nonneg fun k h ↦ by linarith [hk k h]
  have hQP : (braessPoly n).eval (-x) ≤ (braessPoly n).eval x := by
    rw [eval_braessPoly, eval_braessPoly]
    exact prod_le_prod₀ (fun k h ↦ by linarith [hk k h]) fun k _ ↦ by linarith
  rw [sub_braessFun hn, abs_of_nonneg (by positivity), div_le_iff₀ hD]
  nlinarith

/-- If `|p(-x) / p(x)| ≤ R < 1` and `x ≥ 0`, the error of Braess's function is at most
`2 x R / (1 - R)`. -/
theorem abs_sub_braessFun_le_of_abs_div_le {n : ℕ} (hn : 0 < n) {x R : ℝ} (hx : 0 ≤ x)
    (hR : |(braessPoly n).eval (-x) / (braessPoly n).eval x| ≤ R) (hR₁ : R < 1) :
    |x - braessFun n x| ≤ 2 * x * R / (1 - R) := by
  obtain rfl | hx := hx.eq_or_lt
  · simp
  have hP := eval_braessPoly_pos hn hx.le
  have hD := eval_braessPoly_add_eval_neg_pos hn x
  have hratio : |(braessPoly n).eval (-x)| ≤ R * (braessPoly n).eval x := by
    rwa [abs_div, abs_of_pos hP, div_le_iff₀ hP] at hR
  have hden : (1 - R) * (braessPoly n).eval x ≤
      (braessPoly n).eval x + (braessPoly n).eval (-x) := by
    linarith [neg_abs_le ((braessPoly n).eval (-x))]
  have h1R : 0 < 1 - R := sub_pos.2 hR₁
  rw [sub_braessFun hn, abs_div, abs_of_pos hD, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * x)]
  have hnum : 2 * x * |(braessPoly n).eval (-x)| ≤ 2 * x * R * (braessPoly n).eval x := by
    nlinarith
  refine (div_le_div_of_nonneg_left (by positivity) (mul_pos h1R hP) hden).trans ?_
  rw [div_le_div_iff₀ (mul_pos h1R hP) h1R]
  nlinarith

/-! ### Transfer of the quotient -/

/-- The reciprocal factor `|1/ξ - x| / (1/ξ + x)` equals `|1 - ξ x| / (1 + ξ x)`. -/
theorem abs_inv_sub_div_inv_add {ξ x : ℝ} (hξ : 0 < ξ) (hx : 0 ≤ x) :
    |ξ⁻¹ - x| / (ξ⁻¹ + x) = |1 - ξ * x| / (1 + ξ * x) := by
  have hden : 0 < ξ⁻¹ + x := add_pos_of_pos_of_nonneg (inv_pos.2 hξ) hx
  have hden' : 0 < 1 + ξ * x := by positivity
  rw [div_eq_div_iff hden.ne' hden'.ne']
  have h1 : ξ⁻¹ - x = (1 - ξ * x) / ξ := by field_simp [hξ.ne']
  have h2 : ξ⁻¹ + x = (1 + ξ * x) / ξ := by field_simp [hξ.ne']
  rw [h1, h2, abs_div, abs_of_pos hξ]
  field_simp [hξ.ne']

/-- One transferred factor equals the product of the two corresponding auxiliary factors. -/
theorem abs_braessPhi_sub_div {x ξ : ℝ} (hx : 0 < x) (hξ : 0 < ξ) :
    |braessPhi ξ - braessPhi x| / (braessPhi ξ + braessPhi x) =
      |ξ - x| / (ξ + x) * (|ξ⁻¹ - x| / (ξ⁻¹ + x)) := by
  have hden : 0 < (1 + x ^ 2) * (1 + ξ ^ 2) := by positivity
  have hsum : braessPhi ξ + braessPhi x =
      2 * (ξ + x) * (1 + ξ * x) / ((1 + x ^ 2) * (1 + ξ ^ 2)) := by
    rw [add_comm, braessPhi_add, mul_comm x ξ, add_comm x ξ]
  have hdiff : braessPhi ξ - braessPhi x =
      2 * (ξ - x) * (1 - x * ξ) / ((1 + x ^ 2) * (1 + ξ ^ 2)) := by
    rw [braessPhi_sub]
  have hxξ : 0 < 1 + ξ * x := by positivity
  rw [hdiff, hsum, abs_div, abs_of_pos hden, abs_mul, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 2), abs_inv_sub_div_inv_add hξ hx.le]
  have hsumpos : 0 < braessPhi ξ + braessPhi x :=
    add_pos (braessPhi_pos hξ) (braessPhi_pos hx)
  field_simp [hden.ne', (add_pos hξ hx).ne', hxξ.ne', hsumpos.ne']

/-- The auxiliary quotient as a product of linear factors. -/
theorem abs_eval_braessAuxPoly_neg_div (n : ℕ) {x : ℝ} (hx : 0 < x) :
    |(braessAuxPoly n).eval (-x) / (braessAuxPoly n).eval x| =
      ∏ k ∈ range n,
        |braessXi n k - x| / (braessXi n k + x) *
          (|(braessXi n k)⁻¹ - x| / ((braessXi n k)⁻¹ + x)) := by
  have hP : 0 < (braessAuxPoly n).eval x := by
    rw [eval_braessAuxPoly]
    exact prod_pos fun k _ ↦
      mul_pos (add_pos hx (braessXi_pos n k)) (add_pos hx (inv_pos.2 (braessXi_pos n k)))
  rw [abs_div, abs_of_pos hP, eval_braessAuxPoly, eval_braessAuxPoly, abs_prod,
    ← prod_div_distrib]
  refine prod_congr rfl fun k _ ↦ ?_
  have hξ := braessXi_pos n k
  have hinv : 0 < (braessXi n k)⁻¹ := inv_pos.2 hξ
  have h1 : -x + braessXi n k = braessXi n k - x := by ring
  have h2 : -x + (braessXi n k)⁻¹ = (braessXi n k)⁻¹ - x := by ring
  rw [h1, h2, add_comm x (braessXi n k), add_comm x (braessXi n k)⁻¹]
  field_simp [(add_pos (braessXi_pos n k) hx).ne', (add_pos hinv hx).ne']
  rw [abs_div, abs_mul, abs_div, abs_of_pos hξ]
  ring

/-- Without truncation, `|p(-φ(x)) / p(φ(x))| = |P(-x) / P(x)|` for `x ∈ (0, 1]`. -/
theorem abs_braessPoly_neg_div_eq {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 0 < x)
    (hζ : ∀ k ∈ range n, braessZeta n k = braessPhi (braessXi n k)) :
    |(braessPoly n).eval (-braessPhi x) / (braessPoly n).eval (braessPhi x)| =
      |(braessAuxPoly n).eval (-x) / (braessAuxPoly n).eval x| := by
  have hφ := braessPhi_pos hx
  have hp : 0 < (braessPoly n).eval (braessPhi x) := eval_braessPoly_pos hn hφ.le
  rw [abs_div, abs_of_pos hp, eval_braessPoly, eval_braessPoly, abs_prod, ← prod_div_distrib,
    abs_eval_braessAuxPoly_neg_div n hx]
  refine prod_congr rfl fun k hk ↦ ?_
  have hneg : -braessPhi x + braessZeta n k = braessZeta n k - braessPhi x := by ring
  rw [hneg, hζ k hk, add_comm (braessPhi x)]
  exact abs_braessPhi_sub_div hx (braessXi_pos n k)

/-- Raising a positive knot towards a larger value decreases the factor `|ζ - t| / (ζ + t)`
once `t` lies above the new knot. -/
theorem abs_sub_div_add_le_of_le {φ ζ t : ℝ} (hφ : 0 < φ) (hφζ : φ ≤ ζ) (hζt : ζ ≤ t) :
    |ζ - t| / (ζ + t) ≤ |φ - t| / (φ + t) := by
  have hζ : 0 < ζ := hφ.trans_le hφζ
  have ht : 0 < t := hζ.trans_le hζt
  rw [abs_of_nonpos (sub_nonpos.2 hζt), abs_of_nonpos (sub_nonpos.2 (hφζ.trans hζt)),
    neg_sub, neg_sub, div_le_div_iff₀ (add_pos hζ ht) (add_pos hφ ht)]
  nlinarith

/-- Truncation decreases each factor of the transferred quotient for `t > z₀`. -/
theorem abs_braessZeta_sub_div_le {n k : ℕ} {t : ℝ} (ht : braessZ0 n < t) :
    |braessZeta n k - t| / (braessZeta n k + t) ≤
      |braessPhi (braessXi n k) - t| / (braessPhi (braessXi n k) + t) := by
  have hφ : 0 < braessPhi (braessXi n k) := braessPhi_pos (braessXi_pos n k)
  rcases le_total (braessPhi (braessXi n k)) (braessZ0 n) with h | h
  · have hζ : braessZeta n k = braessZ0 n := max_eq_left h
    rw [hζ]
    exact abs_sub_div_add_le_of_le hφ h ht.le
  · have hζ : braessZeta n k = braessPhi (braessXi n k) := max_eq_right h
    rw [hζ]

end TauCeti
