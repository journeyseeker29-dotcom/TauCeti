/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.CalderonZygmund.StandardKernel
import TauCeti.Analysis.SpecificLimits.DyadicSum.LargeScales

/-!
# Standard kernels as sums over dyadic scales

A Calderón–Zygmund operator is often built scale by scale, as a sum over `j ∈ ℤ` of kernels `k j`
which at scale `2 ^ (-j)` look like a smooth bump: for an exponent `n > 0`, `k j x y` is of size
`(2 ^ j) ^ n`, has differences in either variable of size `(2 ^ j) ^ (n + 1)` times the distance,
and vanishes when `dist x y` is at least a fixed multiple of `2 ^ (-j)`. This file shows that the
sum is a standard kernel with growth exponent `n` and smoothness exponent `1`
(`TauCeti.exists_isStandardKernel_tsum_of_dyadic`).

At a point off the diagonal only the scales `2 ^ (-j) ≳ dist x y` contribute, and over these the
bounds form a geometric series (`TauCeti.summable_and_norm_tsum_le_of_norm_le_two_zpow_rpow`).

## References

* E. M. Stein, *Harmonic Analysis*, Princeton University Press, 1993, Ch. VII, §3.
* G. David and J.-L. Journé, *A boundedness criterion for generalized Calderón–Zygmund
  operators*, Ann. of Math. 120 (1984), 371–397.
-/

public section

open scoped NNReal

namespace TauCeti

variable {X G : Type*} [MetricSpace X] [NormedAddCommGroup G] [CompleteSpace G]

/-- **A sum of bump kernels over the dyadic scales is a standard kernel.** For `n > 0` and `ρ ≥ 0`
there is a constant `C` with the following property. Let the kernels `k j`, `j ∈ ℤ`, on a metric
space, with values in a complete normed group, satisfy for some `A ≥ 0`

* `k j x y = 0` if `ρ ≤ 2 ^ j * dist x y`;
* `‖k j x y‖ ≤ A * (2 ^ j) ^ n`;
* `‖k j x y - k j x y'‖ ≤ A * (2 ^ j) ^ (n + 1) * dist y y'`, and the same in the first variable.

Then `∑ j, k j` is a standard kernel of growth exponent `n`, with constant `C * A` and smoothness
exponent `1`. -/
theorem exists_isStandardKernel_tsum_of_dyadic {n : ℝ} (hn : 0 < n) (ρ : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ {A : ℝ≥0} {k : ℤ → X → X → G},
      (∀ j x y, ρ ≤ (2 : ℝ) ^ j * dist x y → k j x y = 0) →
      (∀ j x y, ‖k j x y‖ ≤ A * ((2 : ℝ) ^ j) ^ n) →
      (∀ j x y y', ‖k j x y - k j x y'‖ ≤ A * ((2 : ℝ) ^ j) ^ (n + 1) * dist y y') →
      (∀ j x x' y, ‖k j x y - k j x' y‖ ≤ A * ((2 : ℝ) ^ j) ^ (n + 1) * dist x x') →
      IsStandardKernel (fun x y ↦ ∑' j, k j x y) n (C * A) 1 := by
  set c : ℝ → ℝ := fun s ↦ 2 * (1 - (2 : ℝ) ^ (-s))⁻¹
  refine ⟨(max (c n * ρ ^ n) (2 * (c (n + 1) * (2 * ρ) ^ (n + 1)))).toNNReal,
    fun {A k} h0 hsize hsnd hfst ↦ ?_⟩
  have hsum {x y : X} (hxy : 0 < dist x y) := summable_and_norm_tsum_le_of_norm_le_two_zpow_rpow hn
    hxy ρ.coe_nonneg (fun j ↦ h0 j x y) fun j ↦ hsize j x y
  refine ⟨one_pos, fun x y hxy ↦ ?_, fun x y y' hy ↦ ?_⟩
  · have hd := dist_pos.2 hxy
    calc _ ≤ c n * A * (ρ / dist x y) ^ n := (hsum hd).2
      _ = c n * ρ ^ n * A / dist x y ^ n := by
        rw [Real.div_rpow ρ.coe_nonneg hd.le]; ring
      _ ≤ _ := by
        push_cast
        gcongr
        exact (le_max_left _ _).trans (Real.le_coe_toNNReal _)
  · have hd : 0 < dist x y := (by positivity : 0 ≤ 2 * dist y y').trans_lt hy
    have hyy' : dist x y / 2 ≤ dist x y' := by linarith [dist_triangle_right x y y']
    have hd' : 0 < dist x y' := by linarith
    -- Both `k j x y` and `k j x y'` vanish when `2 * ρ ≤ 2 ^ j * dist x y`.
    have hle {j : ℤ} (hj : 2 * ρ ≤ (2 : ℝ) ^ j * dist x y) :
        ρ ≤ (2 : ℝ) ^ j * dist x y ∧ ρ ≤ (2 : ℝ) ^ j * dist x y' := by
      have : (2 : ℝ) ^ j * (dist x y / 2) ≤ 2 ^ j * dist x y' := by gcongr
      constructor <;> linarith [ρ.coe_nonneg]
    have h₁ := (summable_and_norm_tsum_le_of_norm_le_two_zpow_rpow (f := fun j ↦ k j x y - k j x y')
      (B := A * dist y y') (by linarith : 0 < n + 1) hd (by positivity : 0 ≤ 2 * (ρ : ℝ))
      (fun j hj ↦ by
        rw [h0 j x y (hle hj).1, h0 j x y' (hle hj).2, sub_zero])
      fun j ↦ (hsnd j x y y').trans_eq (by ring)).2
    have h₂ := (summable_and_norm_tsum_le_of_norm_le_two_zpow_rpow (f := fun j ↦ k j y x - k j y' x)
      (B := A * dist y y') (by linarith : 0 < n + 1) hd (by positivity : 0 ≤ 2 * (ρ : ℝ))
      (fun j hj ↦ by
        rw [h0 j y x (dist_comm x y ▸ (hle hj).1), h0 j y' x (dist_comm x y' ▸ (hle hj).2),
          sub_zero])
      fun j ↦ (hfst j y y' x).trans_eq (by ring)).2
    rw [(hsum hd).1.tsum_sub (hsum hd').1] at h₁
    rw [(hsum (dist_comm x y ▸ hd)).1.tsum_sub (hsum (dist_comm x y' ▸ hd')).1] at h₂
    calc _ ≤ _ := add_le_add h₁ h₂
      _ = 2 * (c (n + 1) * (2 * ρ) ^ (n + 1)) * A * dist y y' ^ (1 : ℝ) / dist x y ^ (n + 1) := by
        rw [Real.div_rpow (by positivity) hd.le, Real.rpow_one]; ring
      _ ≤ _ := by
        push_cast
        gcongr
        exact (le_max_right _ _).trans (Real.le_coe_toNNReal _)

end TauCeti
