/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Covering.DyadicCubes.Basic
public import TauCeti.MeasureTheory.Measure.Doubling
import TauCeti.MeasureTheory.Covering.DyadicCubes.SmallBoundary

/-!
# Existence of dyadic systems on spaces of homogeneous type

Every space of homogeneous type, that is, every pseudometric space whose σ-algebra contains the
open sets, with a locally finite doubling measure that is positive on nonempty open sets, admits a
dyadic system. This is the
theorem of Christ on which dyadic martingales, dyadic maximal functions and Calderón–Zygmund
decompositions on such spaces rest.

The cubes are those of a net tree. Their small-boundary estimate follows from the geometric decay
of the boundary layers, by comparing `t` with the powers of `1 / 64`.

## Main results

* `TauCeti.exists_dyadicSystem`: existence of a `TauCeti.DyadicSystem` with `δ = 1 / 8`,
  `c₀ = 1 / 3`, `C₀ = 2` and small-boundary parameters that depend only on the doubling constant.

## References

* M. Christ, *A `T(b)` theorem with remarks on analytic capacity and the Cauchy integral*,
  Colloq. Math. 60/61 (1990), 601–628, Theorem 11.
* T. Hytönen and A. Kairema, *Systems of dyadic cubes in a doubling metric space*,
  Colloq. Math. 126 (2012), 1–33, Theorem 2.2.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace TauCeti

open DyadicSystem.Construction DyadicSystem.Construction.NetTree

/-- **Christ's small-boundary estimate** for the cubes of a net tree: the points of `cube T k z`
within distance `t * scale ^ k` of the complement have measure at most a constant times `t ^ κ`
times the measure of the cube. -/
private theorem measure_infEDist_compl_le {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} {D : ℝ≥0} [IsLocallyFiniteMeasure μ]
    (T : NetTree X scale)
    (hD : IsDoubling μ D) {k : ℤ} {z : X} (hz : z ∈ centers T k) {η κ : ℝ}
    (hη : η = 1 - ((max D 2 : ℝ≥0) : ℝ) ^ (-4 : ℤ)) (hκ : κ = -Real.log η / (2 * Real.log 8))
    {t : ℝ} (ht : 0 < t) :
    μ {x ∈ cube T k z | infEDist x (cube T k z)ᶜ ≤ ENNReal.ofReal (t * scale ^ k)} ≤
      ENNReal.ofReal (6 ^ κ * η⁻¹ * t ^ κ) * μ (cube T k z) := by
  obtain ⟨hη_pos, hη_lt⟩ : 0 < η ∧ η < 1 := by rw [hη]; exact one_sub_max_zpow_mem_Ioo D
  have hκ_pos : 0 < κ := by
    rw [hκ]
    exact div_pos (neg_pos.2 (Real.log_neg hη_pos hη_lt))
      (mul_pos two_pos (Real.log_pos (by norm_num)))
  rw [show (6 : ℝ) ^ κ * η⁻¹ * t ^ κ = (6 * t) ^ κ * η⁻¹ by
    rw [Real.mul_rpow (by norm_num) ht.le]; ring]
  rcases le_or_gt 1 (6 * t) with h6 | h6
  · refine (measure_mono (sep_subset _ _)).trans (le_mul_of_one_le_left bot_le ?_)
    exact ENNReal.one_le_ofReal.2 (one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow h6 hκ_pos.le) ((one_le_inv₀ hη_pos).2 hη_lt.le))
  · obtain ⟨n, hn, hn'⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists
      (p := fun n : ℕ ↦ (1 / 64 : ℝ) ^ n ≤ 6 * t) (by simpa using h6)
      ((exists_pow_lt_of_lt_one (by positivity : 0 < 6 * t)
        (by norm_num : (1 / 64 : ℝ) < 1)).imp fun _ h ↦ h.le)
    have hsub : {x ∈ cube T k z | infEDist x (cube T k z)ᶜ ≤ ENNReal.ofReal (t * scale ^ k)} ⊆
        boundaryLayer T k z (2 * n) := fun x hx ↦ by
      refine (mem_boundaryLayer_iff T k z _ x).2 ⟨hx.1, hx.2.trans_lt ?_⟩
      have hpow : scale ^ (k + ((2 * n : ℕ) : ℤ)) = (1 / 64 : ℝ) ^ n * scale ^ k := by
        rw [zpow_add₀ scale_pos.ne', zpow_natCast, pow_mul,
          show scale ^ 2 = 1 / 64 by rw [scale_eq]; norm_num, mul_comm]
      rw [hpow, ENNReal.ofReal_lt_ofReal_iff
        (mul_pos (by norm_num) (mul_pos (by positivity) (zpow_pos scale_pos k))), ← mul_assoc]
      exact mul_lt_mul_of_pos_right (by linarith [not_le.1 hn]) (zpow_pos scale_pos k)
    have hpow_le : η ^ n ≤ (6 * t) ^ κ * η⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hη_pos, ← pow_succ]
      calc η ^ (n + 1) = ((1 / 64 : ℝ) ^ (n + 1)) ^ κ := by
            rw [← Real.rpow_pow_comm (by norm_num), hκ,
              show -Real.log η / (2 * Real.log 8) = Real.logb (1 / 64) η by
                rw [← Real.log_div_log,
                  show Real.log (1 / 64) = -(2 * Real.log 8) by
                    rw [show (1 / 64 : ℝ) = (8 ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
                    push_cast
                    ring,
                  neg_div, div_neg],
              Real.rpow_logb (by norm_num) (by norm_num) hη_pos]
        _ ≤ (6 * t) ^ κ := Real.rpow_le_rpow (by positivity) hn' hκ_pos.le
    refine (measure_mono hsub).trans ((measure_boundaryLayer_two_mul_le T hD hz n).trans ?_)
    rw [← hη, ← ENNReal.ofReal_pow hη_pos.le]
    gcongr

/-- **Existence of a dyadic system on a space of homogeneous type** (Christ 1990, Theorem 11;
Hytönen–Kairema 2012, Theorem 2.2). Every pseudometric space whose σ-algebra contains the open
sets, with a locally finite doubling
measure `μ` with constant `D` that is positive on nonempty open sets admits a
`TauCeti.DyadicSystem` with `δ = 1 / 8`, `c₀ = 1 / 3`, `C₀ = 2`, and with the small-boundary
parameters `κ = -log η / (2 log 8)` and `Cbd = 6 ^ κ * η⁻¹`, where `η = 1 - (max D 2)⁻⁴`. -/
theorem exists_dyadicSystem {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X]
    {μ : Measure X} {D : ℝ≥0} [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hD : IsDoubling μ D) :
    ∃ 𝒟 : DyadicSystem X μ,
      𝒟.δ = 1 / 8 ∧ 𝒟.c₀ = 1 / 3 ∧ 𝒟.C₀ = 2 ∧
      𝒟.κ = -Real.log (1 - ((max D 2 : ℝ≥0) : ℝ) ^ (-4 : ℤ)) / (2 * Real.log 8) ∧
      𝒟.Cbd = 6 ^ 𝒟.κ * (1 - ((max D 2 : ℝ≥0) : ℝ) ^ (-4 : ℤ))⁻¹ := by
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 1 - ((max D 2 : ℝ≥0) : ℝ) ^ (-4 : ℤ) := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = -Real.log η / (2 * Real.log 8) := ⟨_, rfl⟩
  obtain ⟨hη_pos, hη_lt⟩ : 0 < η ∧ η < 1 := by rw [hη]; exact one_sub_max_zpow_mem_Ioo D
  have hκ_pos : 0 < κ := by
    rw [hκ]
    exact div_pos (neg_pos.2 (Real.log_neg hη_pos hη_lt))
      (mul_pos two_pos (Real.log_pos (by norm_num)))
  let T : NetTree X scale := netTree scale_pos fun r x R S hr hS hSR ↦
    hD.finite_of_le_dist_of_subset_closedBall (f := id) hr hS hSR
  refine ⟨{
    δ := scale
    c₀ := 1 / 3
    C₀ := 2
    κ := κ
    Cbd := 6 ^ κ * η⁻¹
    δ_pos := scale_pos
    δ_lt_one := scale_lt_one
    c₀_pos := by norm_num
    c₀_le_C₀ := by norm_num
    κ_pos := hκ_pos
    Cbd_nonneg := by positivity
    centers := centers T
    countable_centers := countable_centers T
    cube := fun k z ↦ cube T k z.val
    measurableSet_cube := fun k z ↦ measurableSet_cube T k z.val
    pairwiseDisjoint_cube := pairwiseDisjoint_cube T
    iUnion_cube := iUnion_cube T
    ball_subset_cube := fun _ z ↦ ball_subset_cube T z.property
    cube_subset_ball := fun k z ↦ cube_subset_ball T k z.val
    parent := fun k w ↦ ⟨parentPt T k w.val, parentPt_mem T k w.property⟩
    cube_subset_parent := fun k w ↦ cube_subset_parentPt T k w.val
    small_boundary := fun _ z _ ht _ ↦
      measure_infEDist_compl_le T hD z.property hη hκ ht
  }, scale_eq, rfl, rfl, hκ.trans (congrArg (fun x : ℝ ↦ -Real.log x / (2 * Real.log 8)) hη),
    congrArg (fun x : ℝ ↦ (6 : ℝ) ^ κ * x⁻¹) hη⟩

end TauCeti
