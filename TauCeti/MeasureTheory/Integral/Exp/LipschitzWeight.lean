/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Calculus.BumpFunction.SmoothApprox.Basic

/-!
# Off-diagonal decay from exponentially weighted integral inequalities

Let `a` and `b` be nonnegative functions on a finite-dimensional real normed space, with `a`
integrable. If `∫ exp (c φ) a ≤ ∫ exp (c φ) b` for every bounded smooth `1`-Lipschitz function `φ`,
and `b` is supported in a set `t`, then `a` decays exponentially away from `t`: on a set `s` at
distance at least `d` from `t`, `∫_s a ≤ exp (-(c d)) ∫ b`. The sets `s` and `t` need not be
measurable.

This is the last step of Davies' method for off-diagonal estimates. There, `a` is the energy density
of a solution of an elliptic or parabolic equation, `b` is that of the data, and the weighted
inequality comes from testing the equation against `exp (c φ)` times the solution. The weight `φ` is
a smooth approximation of the truncated distance `min d (dist(·, t))`.

## References

* E. B. Davies, *Uniformly elliptic operators with measurable coefficients*, J. Funct. Anal. 132
  (1995), 141–169.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {s t : Set E} {c d : ℝ}

/-- A smooth `1`-Lipschitz approximation of `min d (dist(·, t))`, for `s` at distance at least `d`
from the nonempty set `t`: it is at least `d - ε` on `s` and at most `ε` on `t`. -/
private theorem exists_contDiff_lipschitzWith_sub_le_of_le_dist (ht : t.Nonempty)
    (hst : ∀ x ∈ s, ∀ y ∈ t, d ≤ dist x y) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : E → ℝ, ContDiff ℝ ∞ φ ∧ LipschitzWith 1 φ ∧ (∀ x, φ x ∈ Icc 0 (max d 0)) ∧
      (∀ x ∈ s, d - ε ≤ φ x) ∧ ∀ x ∈ t, φ x ≤ ε := by
  obtain ⟨φ, hφ, hφL, hφI, hφε⟩ :=
    (((lipschitz_infDist_pt t).const_min (max d 0)).lipschitzOnWith
      (s := univ)).exists_contDiff_lipschitzWith_mem_Icc_dist_lt (le_max_right d 0)
      (fun x _ ↦ ⟨le_min (le_max_right d 0) infDist_nonneg, min_le_left _ _⟩) hε
  refine ⟨φ, hφ, hφL, hφI, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hd : max d 0 ≤ infDist x t :=
      (le_infDist ht).2 fun y hy ↦ max_le (hst x hx y hy) dist_nonneg
    have := (abs_lt.1 (hφε x (mem_univ x))).1
    rw [min_eq_left hd] at this
    linarith [le_max_left d 0]
  · have := (abs_lt.1 (hφε x (mem_univ x))).2
    rw [infDist_zero_of_mem hx, min_eq_right (le_max_right d 0)] at this
    linarith

variable [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} {a b : E → ℝ}

/-- **Off-diagonal decay from exponential weights.** Let `a, b` be nonnegative almost everywhere,
with `a` integrable and `b` zero almost everywhere off `t`, let `0 ≤ c`, and suppose that
`∫ exp (c φ) a ≤ ∫ exp (c φ) b` for every bounded smooth `1`-Lipschitz function `φ`. If the points
of `s` have distance at least `d` from those of `t`, then `∫_s a ≤ exp (-(c d)) ∫ b`. -/
theorem MeasureTheory.setIntegral_le_exp_neg_mul_integral_of_forall_integral_exp_mul_le
    (ha : Integrable a μ) (ha0 : 0 ≤ᵐ[μ] a) (hb0 : 0 ≤ᵐ[μ] b)
    (hbt : ∀ᵐ x ∂μ, x ∉ t → b x = 0) (hc : 0 ≤ c) (hst : ∀ x ∈ s, ∀ y ∈ t, d ≤ dist x y)
    (h : ∀ (φ : E → ℝ) (M : ℝ), ContDiff ℝ ∞ φ → LipschitzWith 1 φ → (∀ x, |φ x| ≤ M) →
      ∫ x, Real.exp (c * φ x) * a x ∂μ ≤ ∫ x, Real.exp (c * φ x) * b x ∂μ) :
    ∫ x in s, a x ∂μ ≤ Real.exp (-(c * d)) * ∫ x, b x ∂μ := by
  have hsa : ∫ x in s, a x ∂μ ≤ ∫ x, a x ∂μ := setIntegral_le_integral ha ha0
  by_cases hb : ∫ x, b x ∂μ = 0
  · have h0 := h (fun _ ↦ 0) 0 contDiff_const (LipschitzWith.const' 0) (by simp)
    simp only [mul_zero, Real.exp_zero, one_mul, hb] at h0 ⊢
    exact hsa.trans h0
  have hbi : Integrable b μ := not_imp_comm.1 integral_undef hb
  have ht : t.Nonempty := by
    rw [← ne_empty_iff_nonempty]
    rintro rfl
    exact hb (integral_eq_zero_of_ae (hbt.mono fun x hx ↦ hx (notMem_empty x)))
  -- It is enough to lose an arbitrary `ε > 0` on both sets.
  suffices H : ∀ ε > 0, Real.exp (c * (d - ε)) * ∫ x in s, a x ∂μ ≤
      Real.exp (c * ε) * ∫ x, b x ∂μ by
    have hle := le_of_tendsto_of_tendsto (b := 𝓝[>] (0 : ℝ))
      (((by fun_prop : Continuous fun ε : ℝ ↦ Real.exp (c * (d - ε)) * ∫ x in s, a x ∂μ).tendsto
        0).mono_left nhdsWithin_le_nhds)
      (((by fun_prop : Continuous fun ε : ℝ ↦ Real.exp (c * ε) * ∫ x, b x ∂μ).tendsto
        0).mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall H)
    rw [sub_zero, mul_zero, Real.exp_zero, one_mul] at hle
    rwa [Real.exp_neg, inv_mul_eq_div, le_div_iff₀' (Real.exp_pos _)]
  intro ε hε
  obtain ⟨φ, hφ, hφL, hφI, hφs, hφt⟩ := exists_contDiff_lipschitzWith_sub_le_of_le_dist ht hst hε
  have hint {g : E → ℝ} (hg : Integrable g μ) : Integrable (fun x ↦ Real.exp (c * φ x) * g x) μ :=
    hg.bdd_mul (c := Real.exp (c * max d 0))
      (Real.continuous_exp.comp (hφ.continuous.const_mul c)).aestronglyMeasurable
      (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        gcongr
        exact (hφI x).2)
  have hs : ∀ᵐ x ∂μ.restrict s, d - ε ≤ φ x :=
    (ae_restrict_iff (measurableSet_le measurable_const hφ.continuous.measurable)).2
      (.of_forall hφs)
  calc Real.exp (c * (d - ε)) * ∫ x in s, a x ∂μ
      = ∫ x in s, Real.exp (c * (d - ε)) * a x ∂μ := (integral_const_mul _ _).symm
    _ ≤ ∫ x in s, Real.exp (c * φ x) * a x ∂μ := by
        refine setIntegral_mono_ae_restrict (ha.const_mul _).integrableOn (hint ha).integrableOn ?_
        filter_upwards [hs, ae_restrict_of_ae ha0] with x hx hax
        exact mul_le_mul_of_nonneg_right (by gcongr) hax
    _ ≤ ∫ x, Real.exp (c * φ x) * a x ∂μ := setIntegral_le_integral (hint ha)
        (ha0.mono fun x hx ↦ mul_nonneg (Real.exp_nonneg _) hx)
    _ ≤ ∫ x, Real.exp (c * φ x) * b x ∂μ :=
        h φ (max d 0) hφ hφL fun x ↦ (abs_of_nonneg (hφI x).1).trans_le (hφI x).2
    _ ≤ ∫ x, Real.exp (c * ε) * b x ∂μ := by
        refine integral_mono_ae (hint hbi) (hbi.const_mul _) ?_
        filter_upwards [hb0, hbt] with x hbx hx
        by_cases hxt : x ∈ t
        · exact mul_le_mul_of_nonneg_right (by gcongr; exact hφt x hxt) hbx
        · simp [hx hxt]
    _ = Real.exp (c * ε) * ∫ x, b x ∂μ := integral_const_mul _ _
