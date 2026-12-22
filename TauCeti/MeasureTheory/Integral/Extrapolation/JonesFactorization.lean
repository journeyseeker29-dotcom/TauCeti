/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Average
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Integral.Average.Zero

/-!
# Ball-average estimates for the reverse direction of Jones's factorization

This file collects the set-average estimates used to prove the reverse direction of Jones's
factorization of `A_p` weights.

## Main declarations

* `TauCeti.ae_eq_top_of_setLAverage_eq_top`: if `⨍⁻_B v = ∞` and `⨍⁻_B v ≤ C * v` a.e. on `B`
  with `C ≠ ∞`, then `v = ∞` a.e. on `B`.
* `TauCeti.setLAverage_mul_rpow_one_sub_le`: if `⨍⁻_B v ≤ C * v` a.e. on `B` with
  `⨍⁻_B v ≠ 0`, `C ≠ ∞` and `1 < r`, then
  `⨍⁻_B u * v ^ (1 - r) ≤ (⨍⁻_B u) * ((⨍⁻_B v) ^ (1 - r) * C ^ (r - 1))`.
* `TauCeti.reverse_jones_cancel_algebra`: the exponent cancellation combining both bounds into
  the constant `C₀ * C₁ ^ (p - 1)`.

## References

* P. W. Jones, *Factorization of `A_p` weights*, Ann. of Math. (2) **111** (1980), 511–530.
* L. Grafakos, *Modern Fourier Analysis*, 3rd ed., Springer GTM 250, 2014, §7.5.
-/

public section

namespace TauCeti

open MeasureTheory Set
open scoped ENNReal NNReal

section ReverseJones

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- If `⨍⁻_B v = ∞` and `⨍⁻_B v ≤ C * v` a.e. on `B` with `C ≠ ∞`, then `v = ∞` a.e.
on `B`. -/
theorem ae_eq_top_of_setLAverage_eq_top {B : Set X} {C : ℝ≥0∞} (hC : C ≠ ∞)
    {v : X → ℝ≥0∞} (htop : ⨍⁻ z in B, v z ∂μ = ∞)
    (hB_ae : ∀ᵐ z ∂(μ.restrict B), ⨍⁻ z in B, v z ∂μ ≤ C * v z) :
    ∀ᵐ z ∂(μ.restrict B), v z = ∞ := by
  filter_upwards [hB_ae] with z hz
  rw [htop, top_le_iff] at hz
  by_contra hzt; exact ENNReal.mul_ne_top hC hzt hz

/-- Bound `⨍⁻ z in B, u z * v z ^ (1 - r) ∂μ` when `(⨍⁻_B v) ≤ C * v` a.e. on `B`
with `⨍⁻_B v ≠ 0`, `C ≠ ∞`, and `1 < r`. -/
theorem setLAverage_mul_rpow_one_sub_le {B : Set X} {r : ℝ} (hr : 1 < r)
    {C : ℝ≥0∞} (hC : C ≠ ∞) {u v : X → ℝ≥0∞}
    (hv0 : ⨍⁻ z in B, v z ∂μ ≠ 0)
    (hB_ae : ∀ᵐ z ∂(μ.restrict B), ⨍⁻ z in B, v z ∂μ ≤ C * v z) :
    ⨍⁻ z in B, u z * v z ^ (1 - r) ∂μ ≤
      (⨍⁻ z in B, u z ∂μ) * ((⨍⁻ z in B, v z ∂μ) ^ (1 - r) * C ^ (r - 1)) := by
  set a := ⨍⁻ z in B, v z ∂μ
  by_cases hvtop : a = ∞
  · have htop_ae : ∀ᵐ z ∂(μ.restrict B), v z = ∞ :=
      ae_eq_top_of_setLAverage_eq_top hC hvtop hB_ae
    have hzero : ∀ᵐ z ∂(μ.restrict B), u z * v z ^ (1 - r) = 0 := by
      filter_upwards [htop_ae] with z hz
      rw [hz, ENNReal.top_rpow_of_neg (by linarith), mul_zero]
    rw [laverage_congr hzero, laverage_zero]
    exact zero_le
  have hμB0 : μ B ≠ 0 := fun h0 ↦
    hv0 (by dsimp only [a]; rw [setLAverage_eq, setLIntegral_measure_zero _ _ h0, ENNReal.zero_div])
  have : (ae (μ.restrict B)).NeBot := ae_neBot.mpr (by simp [hμB0])
  have hC0 : C ≠ 0 := by
    obtain ⟨z, hz⟩ := hB_ae.exists
    intro h0
    rw [h0, zero_mul] at hz
    exact hv0 (nonpos_iff_eq_zero.mp hz)
  have hconst_top : a ^ (1 - r) * C ^ (r - 1) ≠ ∞ := by
    refine ENNReal.mul_ne_top ?_ (ENNReal.rpow_ne_top_of_nonneg (by linarith) hC)
    rw [← neg_neg (1 - r), ENNReal.rpow_neg]
    exact ENNReal.inv_ne_top.mpr (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hv0) hvtop).ne'
  have hle : ∀ᵐ z ∂(μ.restrict B), u z * v z ^ (1 - r) ≤ u z * (a ^ (1 - r) * C ^ (r - 1)) := by
    filter_upwards [hB_ae] with z hz
    refine mul_le_mul_right ?_ (u z)
    have hpow := ENNReal.rpow_le_rpow_neg_mul_of_le_mul hC0 hC hz (show 1 - r ≤ 0 by linarith)
    simpa only [neg_sub, mul_comm (C ^ (r - 1))] using hpow
  calc ⨍⁻ z in B, u z * v z ^ (1 - r) ∂μ
      ≤ ⨍⁻ z in B, u z * (a ^ (1 - r) * C ^ (r - 1)) ∂μ := laverage_mono_ae hle
    _ = (⨍⁻ z in B, u z ∂μ) * (a ^ (1 - r) * C ^ (r - 1)) := by
        rw [setLAverage_eq, setLAverage_eq, lintegral_mul_const' _ _ hconst_top,
          ENNReal.div_eq_inv_mul, ← mul_assoc, ← ENNReal.div_eq_inv_mul]

/-- Algebraic cancellation in the reverse direction of Jones's factorization: for Hölder
conjugate `p, q` and `a₀, a₁ ∉ {0, ∞}`, the averaged bounds combine to `C₀ * C₁ ^ (p - 1)`. -/
theorem reverse_jones_cancel_algebra {p q : ℝ} (hpq : p.HolderConjugate q)
    {a₀ a₁ C₀ C₁ : ℝ≥0∞} (ha₀0 : a₀ ≠ 0) (ha₀top : a₀ ≠ ∞) (ha₁0 : a₁ ≠ 0) (ha₁top : a₁ ≠ ∞) :
    (a₀ * (a₁ ^ (1 - p) * C₁ ^ (p - 1))) * (a₁ * (a₀ ^ (1 - q) * C₀ ^ (q - 1))) ^ (p - 1) =
      C₀ * C₁ ^ (p - 1) := by
  have hp_sub : 0 < p - 1 := sub_pos.mpr hpq.lt
  have h1q : (1 - q) * (p - 1) = -1 := by linear_combination -hpq.sub_one_mul_conj
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp_sub.le, ENNReal.mul_rpow_of_nonneg _ _ hp_sub.le,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, h1q,
    show (q - 1) * (p - 1) = 1 by linarith, ENNReal.rpow_one, ENNReal.rpow_neg_one]
  have ha1c : a₁ ^ (1 - p) * a₁ ^ (p - 1) = 1 := by
    rw [← ENNReal.rpow_add _ _ ha₁0 ha₁top, show (1 - p) + (p - 1) = 0 by ring, ENNReal.rpow_zero]
  calc a₀ * (a₁ ^ (1 - p) * C₁ ^ (p - 1)) * (a₁ ^ (p - 1) * (a₀⁻¹ * C₀))
      = (a₀ * a₀⁻¹) * (a₁ ^ (1 - p) * a₁ ^ (p - 1)) * (C₀ * C₁ ^ (p - 1)) := by ring
    _ = C₀ * C₁ ^ (p - 1) := by rw [ENNReal.mul_inv_cancel ha₀0 ha₀top, ha1c, one_mul, one_mul]

end ReverseJones

end TauCeti
