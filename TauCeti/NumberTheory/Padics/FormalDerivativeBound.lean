/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import TauCeti.Analysis.Normed.Ring.Ultra
public import TauCeti.NumberTheory.Padics.Basic
public import TauCeti.RingTheory.PowerSeries.Subst.Subring
import TauCeti.NumberTheory.Padics.Factorial
import TauCeti.RingTheory.PowerSeries.GaussNorm.CoeffBound
import TauCeti.RingTheory.PowerSeries.Rescale
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# A derivative bound for integral p-adic series

If the integral series in a parameter `y` are stable under formal differentiation, their
factorial-scaled coefficients have norm at most one. A rescaling at which the coefficients of
`y` through degree `n` are integral gives a second bound for the factorial-scaled coefficient of
degree `n`. For a CM formal group, this estimates the valuation of its invariant derivatives
in the logarithm coordinate.
-/

public section

namespace PowerSeries

/-- In a derivative-stable ring of integral series in `y`, the degree-`n` coefficient of `h`,
multiplied by `n!`, has norm at most one. If `y(c X)` has integral coefficients through degree
`n` and `‖c‖ = p ^ (-ρ)`, its norm is also at most `p ^ (log_p(n) + 1 - n γ)`, where
`γ = 1 / (p - 1) - ρ` and the logarithm is the natural-number logarithm. -/
theorem norm_factorial_mul_coeff_le_min_of_rescale {p : ℕ} [Fact p.Prime]
    {K : Type*} [SeminormedCommRing K] [NormOneClass K] [NormMulClass K] [NormedAlgebra ℚ_[p] K]
    [IsUltrametricDist K] (y : PowerSeries K) {h : PowerSeries K} (hy : constantCoeff y = 0)
    (hd : ∀ f ∈ substSubring (Subring.unitClosedBall K) y hy,
      derivative f ∈ substSubring (Subring.unitClosedBall K) y hy)
    (hh : h ∈ substSubring (Subring.unitClosedBall K) y hy)
    {c : K} {ρ : ℝ} (hc : ‖c‖ = (p : ℝ) ^ (-ρ)) (n : ℕ)
    (hscaled : ∀ k ≤ n, ‖coeff k (rescale c y)‖ ≤ 1) :
    ‖(n.factorial : K) * coeff n h‖ ≤ min 1 ((p : ℝ) ^
      ((Nat.log p n + 1 : ℝ) - (n : ℝ) * (1 / ((p : ℝ) - 1) - ρ))) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hrescaled : ‖coeff n (rescale c h)‖ ≤ 1 := by
    obtain ⟨g, hg⟩ := mem_substSubring_iff.mp hh
    rw [← hg, rescale_subst (HasSubst.of_constantCoeff_zero' hy)]
    refine norm_coeff_subst_le_of_le (by simpa only [constantCoeff_rescale] using hy) hscaled ?_
    intro j
    rw [one_pow, mul_one, coeff_map]
    exact Subring.mem_unitClosedBall.mp (coeff j g).property
  have hcoeff : ‖coeff n h‖ ≤ (p : ℝ) ^ (ρ * (n : ℝ)) := by
    rw [coeff_rescale, norm_mul, norm_pow, hc, ← Real.rpow_mul_natCast hp.le, neg_mul,
      Real.rpow_neg hp.le, inv_mul_eq_div] at hrescaled
    simpa only [one_mul] using (div_le_iff₀ (Real.rpow_pos_of_pos hp _)).mp hrescaled
  have hstable : Set.MapsTo (derivative (R := K))
      (substSubring (Subring.unitClosedBall K) y hy : Set (PowerSeries K))
      (substSubring (Subring.unitClosedBall K) y hy : Set (PowerSeries K)) := by
    intro f hf
    exact hd f hf
  refine le_min ?_ ?_
  · rw [← constantCoeff_iterate_derivative]
    exact Subring.mem_unitClosedBall.mp (constantCoeff_mem_of_mem_substSubring
      (hstable.iterate n hh))
  calc
    ‖(n.factorial : K) * coeff n h‖ = ‖(n.factorial : ℚ_[p])‖ * ‖coeff n h‖ :=
      TauCeti.norm_natCast_mul n.factorial _
    _ ≤ (p : ℝ) ^ ((Nat.log p n + 1 : ℝ) - (n : ℝ) / ((p : ℝ) - 1)) *
        (p : ℝ) ^ (ρ * (n : ℝ)) :=
      mul_le_mul (Padic.norm_factorial_le_rpow_log_add_one_sub_div n) hcoeff (norm_nonneg _)
        (by positivity)
    _ = _ := by
      rw [← Real.rpow_add hp]
      congr 1
      ring

end PowerSeries
