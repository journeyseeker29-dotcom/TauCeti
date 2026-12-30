/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Multiplicity
public import Mathlib.RingTheory.MvPowerSeries.GaussNorm
public import TauCeti.RingTheory.MvPolynomial.GaussFiltration

/-!
# Gauss filtration levels as norm balls

For an element `w` of a monoid and a real base `ρ`, `TauCeti.adicValue` sends an element with
finite power divisibility order `m` to `ρ ^ m`. The value is zero for elements divisible by every
power of `w`. Over a commutative ring, when `0 < ρ < 1`, the comparison
`TauCeti.mem_adicFiltration_iff_adicValue_le` identifies the `w`-adic level `t` with the bound
`ρ ^ t` on values. The theorem `TauCeti.mem_gaussFiltration_iff_gaussNorm_le` identifies the
Gauss level `t` of a multivariate polynomial, over a commutative ring with real variable weights
`c` and `0 < ρ < 1`, with the same bound on the Gauss norm of its associated power series.
The radius of variable `i` is `ρ ^ c i`.

## References

* The Gauss level comparison in `CompositeThetaLiftsAndShortForms`, §1.3, of the
  [Tau Ceti roadmap][roadmap].

[roadmap]: https://github.com/TauCetiProject/TauCetiRoadmap
-/

public section

namespace TauCeti

/-- The adic value at base `ρ` of `a` with respect to `w` in a monoid. It is `ρ ^ m` when `m`
is the largest exponent for which `w ^ m ∣ a`, and zero if every power of `w` divides `a`. -/
noncomputable def adicValue {R : Type*} [Monoid R] (w : R) (ρ : ℝ) (a : R) : ℝ :=
  if emultiplicity w a = ⊤ then 0 else ρ ^ (emultiplicity w a).toNat

/-- The adic value is the base raised to the extended multiplicity, with value zero at
infinite multiplicity. -/
theorem adicValue_def {R : Type*} [Monoid R] (w : R) (ρ : ℝ) (a : R) :
    adicValue w ρ a = if emultiplicity w a = ⊤ then 0 else ρ ^ (emultiplicity w a).toNat := by
  simp only [adicValue]

/-- Over a commutative ring, when `0 < ρ < 1`, membership in `w`-adic level `t` is equivalent to
having adic value at base `ρ` at most `ρ ^ t`. -/
theorem mem_adicFiltration_iff_adicValue_le {R : Type*} [CommRing R] {w a : R} {ρ t : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) : a ∈ adicFiltration w t ↔ adicValue w ρ a ≤ ρ ^ t := by
  rw [mem_adicFiltration_iff, pow_dvd_iff_le_emultiplicity, adicValue_def]
  by_cases h : emultiplicity w a = ⊤
  · rw [ite_eq_left h, h]
    exact iff_of_true le_top (Real.rpow_nonneg hρ.le _)
  · rw [ite_eq_right h, ← Real.rpow_natCast, Real.rpow_le_rpow_left_iff_of_base_lt_one hρ hρ₁,
      ← Nat.ceil_le]
    conv_lhs => rw [← ENat.natCast_toNat h, ENat.natCast_le_natCast]

/-- Over a commutative ring, for a real level `t`, real variable weights `c`, and a base
`0 < ρ < 1`, the level `t` of the `w`-adic Gauss filtration is the Gauss norm ball of bound
`ρ ^ t`. The norm uses the `w`-adic value at base `ρ` for coefficients of the polynomial viewed
as a power series, and radius `ρ ^ c i` at each variable `i`. -/
theorem mem_gaussFiltration_iff_gaussNorm_le {σ R : Type*} [CommRing R] {w : R} {ρ t : ℝ}
    {c : σ → ℝ} {f : MvPolynomial σ R} (hρ : 0 < ρ) (hρ₁ : ρ < 1) :
    f ∈ gaussFiltration (adicFiltration w) c t ↔
      MvPowerSeries.gaussNorm (adicValue w ρ) (fun i ↦ ρ ^ c i)
        (f : MvPowerSeries σ R) ≤ ρ ^ t := by
  have hbounded := MvPowerSeries.hasGaussNorm_of_finite_support (adicValue w ρ)
    (fun i ↦ ρ ^ c i) (by simp [adicValue_def, emultiplicity_zero_right]) (f : MvPowerSeries σ R)
    (f.support.finite_toSet.subset fun α hα ↦ by
      simpa only [Finset.mem_coe, MvPolynomial.mem_support_iff, MvPolynomial.coeff_coe] using
        Function.mem_support.mp hα)
  have hterm (α : σ →₀ ℕ) :
      f.coeff α ∈ adicFiltration w (t - Finsupp.weight c α) ↔
        adicValue w ρ (MvPowerSeries.coeff α (f : MvPowerSeries σ R)) *
          α.prod (fun i n ↦ (ρ ^ c i) ^ n) ≤ ρ ^ t := by
    have hprod : α.prod (fun i n ↦ (ρ ^ c i) ^ n) = ρ ^ Finsupp.weight c α := by
      rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.prod, Real.rpow_sum_of_pos hρ]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← Real.rpow_mul_natCast hρ.le, nsmul_eq_mul, mul_comm]
    rw [hprod, MvPolynomial.coeff_coe, mem_adicFiltration_iff_adicValue_le hρ hρ₁,
      Real.rpow_sub hρ, le_div_iff₀ (Real.rpow_pos_of_pos hρ _)]
  rw [mem_gaussFiltration_iff]
  constructor
  · intro h
    rw [MvPowerSeries.gaussNorm]
    exact ciSup_le fun α ↦ (hterm α).mp (h α)
  · intro h α
    exact (hterm α).mpr ((MvPowerSeries.le_gaussNorm _ _ _ hbounded α).trans h)

end TauCeti
