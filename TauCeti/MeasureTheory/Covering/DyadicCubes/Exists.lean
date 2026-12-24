/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Covering.DyadicCubes.SmallBoundary

/-!
# Existence of dyadic systems on spaces of homogeneous type

Every space of homogeneous type, a pseudometric Borel space `(X, d, μ)` with a locally finite,
open-positive doubling measure `μ` with constant `D`, admits a dyadic system.

## Main results

* `TauCeti.exists_dyadicSystem`: existence of a `TauCeti.DyadicSystem` with `δ = 1 / 8`,
  `c₀ = 1 / 3`, `C₀ = 2` and explicit `D`-dependent small-boundary parameters.

## References

* M. Christ, *A `T(b)` theorem with remarks on analytic capacity and the Cauchy integral*,
  Colloq. Math. 60/61 (1990), 601–628, Theorem 11.
* T. Hytönen and A. Kairema, *Systems of dyadic cubes in a doubling metric space*,
  Colloq. Math. 126 (2012), 1–33, Theorem 2.2.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace TauCeti.DyadicSystem.Construction.NetTree

variable {X : Type*} [PseudoMetricSpace X]

/-- Numerical comparison converting a small t to an even boundary layer. -/
theorem exists_bdryLayer_index {η t : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (ht0 : 0 < t)
    (ht : t < 1 / 6) :
    let κ : ℝ := -Real.log η / (2 * Real.log 8)
    ∃ m' : ℕ, t < (1 / 6) * scale ^ (2 * m') ∧ η ^ m' ≤ (6 : ℝ) ^ κ * η⁻¹ * t ^ κ := by
  intro κ
  have hlog8 : 0 < Real.log 8 := Real.log_pos (by norm_num)
  have h6t_pos : 0 < 6 * t := by linarith
  have h6t_lt : 6 * t < 1 := by linarith
  have harg_pos : 0 < -Real.log (6 * t) / (2 * Real.log 8) :=
    div_pos (neg_pos.2 (Real.log_neg h6t_pos h6t_lt)) (by linarith)
  -- Choose m' so that scale ^ (2 * m') barely exceeds 6 * t.
  set m' : ℕ := ⌈-Real.log (6 * t) / (2 * Real.log 8)⌉₊ - 1
  have hceil_pos : 1 ≤ ⌈-Real.log (6 * t) / (2 * Real.log 8)⌉₊ := Nat.ceil_pos.2 harg_pos
  have hm'_lt : (m' : ℝ) < -Real.log (6 * t) / (2 * Real.log 8) := by
    have hcast : (m' : ℝ) = (⌈-Real.log (6 * t) / (2 * Real.log 8)⌉₊ : ℝ) - 1 := by
      exact_mod_cast Nat.cast_sub hceil_pos
    rw [hcast, sub_lt_iff_lt_add]
    exact Nat.ceil_lt_add_one harg_pos.le
  have hm'_ge : -Real.log (6 * t) / (2 * Real.log 8) ≤ (m' : ℝ) + 1 := by
    have hcast : ((m' : ℝ) + 1) = (⌈-Real.log (6 * t) / (2 * Real.log 8)⌉₊ : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hceil_pos
    rw [hcast]; exact Nat.le_ceil _
  refine ⟨m', ?_, ?_⟩
  · have hlog_lt : (2 * m' : ℝ) * Real.log 8 < -Real.log (6 * t) := by
      linarith [(lt_div_iff₀ (by linarith : (0 : ℝ) < 2 * Real.log 8)).1 hm'_lt]
    have hexp := Real.exp_lt_exp.2 hlog_lt
    rw [mul_comm _ (Real.log 8), Real.exp_neg, Real.exp_log h6t_pos, Real.exp_mul,
      Real.exp_log (by norm_num : (0 : ℝ) < 8),
      show (2 * m' : ℝ) = ((2 * m' : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, show (8 : ℝ) ^ (2 * m') = (scale ^ (2 * m'))⁻¹ by
        rw [scale, one_div, inv_pow, inv_inv]] at hexp
    linarith [(inv_lt_inv₀ (pow_pos scale_pos _) h6t_pos).1 hexp]
  · have hle_exp : ((m' : ℝ) + 1) * Real.log η ≤ κ * Real.log (6 * t) := by
      have h1 := mul_le_mul_of_nonpos_right hm'_ge (Real.log_neg hη0 hη1).le
      rwa [show (-Real.log (6 * t) / (2 * Real.log 8)) * Real.log η = κ * Real.log (6 * t) by
        dsimp only [κ]; ring] at h1
    have hexp := Real.exp_le_exp.2 hle_exp
    rw [mul_comm ((m' : ℝ) + 1), mul_comm κ, Real.exp_mul, Real.exp_log hη0, Real.exp_mul,
      Real.exp_log h6t_pos, Real.rpow_add hη0, Real.rpow_natCast, Real.rpow_one,
      Real.mul_rpow (by norm_num) ht0.le] at hexp
    have hmul := mul_le_mul_of_nonneg_right hexp (inv_nonneg.2 hη0.le)
    rw [mul_assoc, mul_inv_cancel₀ hη0.ne', mul_one] at hmul
    linarith

/-- Iterated geometric decay of even boundary layers. -/
theorem measure_bdryLayer_even_le (T : NetTree X) [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    {D : ℝ≥0} [IsLocallyFiniteMeasure μ] (hD : IsDoubling μ D) {k : ℤ} {z : X} (hz : z ∈ T.centers k)
    (m : ℕ) :
    μ (T.bdryLayer k z (2 * m)) ≤
      ENNReal.ofReal ((1 - ((max D 2 : ℝ≥0) : ℝ) ^ (-4 : ℤ)) ^ m) * μ (T.cube k z) := by
  have hη_pos := (small_boundary_params_pos D).1
  induction m with
  | zero => simpa using measure_mono (μ := μ) fun _ (h : _ ∈ T.bdryLayer k z 0) ↦ h.1
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by omega]
    calc μ (T.bdryLayer k z (2 * m + 2))
        ≤ ENNReal.ofReal (1 - ((max D 2 : ℝ≥0) : ℝ) ^ (-4 : ℤ)) *
            μ (T.bdryLayer k z (2 * m)) := T.measure_bdryLayer_step hD hz (2 * m)
      _ ≤ ENNReal.ofReal (1 - ((max D 2 : ℝ≥0) : ℝ) ^ (-4 : ℤ)) *
            (ENNReal.ofReal ((1 - ((max D 2 : ℝ≥0) : ℝ) ^ (-4 : ℤ)) ^ m) * μ (T.cube k z)) := by
          gcongr
      _ = ENNReal.ofReal ((1 - ((max D 2 : ℝ≥0) : ℝ) ^ (-4 : ℤ)) ^ (m + 1)) * μ (T.cube k z) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hη_pos.le, pow_succ']

/-- **Christ's small-boundary estimate** for the constructed cubes. -/
theorem small_boundary (T : NetTree X) [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {D : ℝ≥0}
    [IsLocallyFiniteMeasure μ] (hD : IsDoubling μ D) {k : ℤ} {z : X} (hz : z ∈ T.centers k)
    {t : ℝ} (ht0 : 0 < t) :
    let D' : ℝ≥0 := max D 2
    let η : ℝ := 1 - (D' : ℝ) ^ (-4 : ℤ)
    let κ : ℝ := -Real.log η / (2 * Real.log 8)
    let Cbd : ℝ := (6 : ℝ) ^ κ * η⁻¹
    μ {x ∈ T.cube k z | Metric.infEDist x (T.cube k z)ᶜ ≤ ENNReal.ofReal (t * scale ^ k)} ≤
      ENNReal.ofReal (Cbd * t ^ κ) * μ (T.cube k z) := by
  intro D' η κ Cbd
  obtain ⟨hη_pos, hη_lt, hκ_pos⟩ := small_boundary_params_pos D
  -- For t ≥ 1 / 6 the factor Cbd * t ^ κ ≥ 1; for t < 1 / 6 embed into an even boundary layer.
  by_cases ht : (1 / 6 : ℝ) ≤ t
  · have hge1 : (1 : ℝ) ≤ Cbd * t ^ κ := by
      have hpow : (1 : ℝ) ≤ (6 * t) ^ κ := Real.one_le_rpow (by linarith) hκ_pos.le
      rw [Real.mul_rpow (by norm_num) ht0.le] at hpow
      have := mul_le_mul hpow ((one_le_inv₀ hη_pos).2 hη_lt.le) zero_le_one (by positivity)
      linarith
    calc μ {x ∈ T.cube k z | Metric.infEDist x (T.cube k z)ᶜ ≤ ENNReal.ofReal (t * scale ^ k)}
        ≤ μ (T.cube k z) := measure_mono fun _ h ↦ h.1
      _ = 1 * μ (T.cube k z) := (one_mul _).symm
      _ ≤ ENNReal.ofReal (Cbd * t ^ κ) * μ (T.cube k z) := by
          gcongr; exact ENNReal.one_le_ofReal.2 hge1
  · push Not at ht
    obtain ⟨m', ht_lt, hη_bound⟩ := exists_bdryLayer_index hη_pos hη_lt ht0 ht
    have hsub_layer :
        {x ∈ T.cube k z | Metric.infEDist x (T.cube k z)ᶜ ≤ ENNReal.ofReal (t * scale ^ k)} ⊆
          T.bdryLayer k z (2 * m') := by
      intro x ⟨hxQ, hxle⟩
      refine ⟨hxQ, hxle.trans_lt ?_⟩
      rw [show scale ^ (k + ((2 * m' : ℕ) : ℤ)) = scale ^ (2 * m') * scale ^ k by
        rw [zpow_add₀ scale_pos.ne', zpow_natCast, mul_comm], ← mul_assoc]
      exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos (mul_pos (by norm_num) (pow_pos scale_pos _))
        (scale_zpow_pos k))).2 (mul_lt_mul_of_pos_right ht_lt (scale_zpow_pos k))
    calc μ {x ∈ T.cube k z | Metric.infEDist x (T.cube k z)ᶜ ≤ ENNReal.ofReal (t * scale ^ k)}
        ≤ μ (T.bdryLayer k z (2 * m')) := measure_mono hsub_layer
      _ ≤ ENNReal.ofReal (η ^ m') * μ (T.cube k z) := T.measure_bdryLayer_even_le hD hz m'
      _ ≤ ENNReal.ofReal (Cbd * t ^ κ) * μ (T.cube k z) := by gcongr



end TauCeti.DyadicSystem.Construction.NetTree

namespace TauCeti

/-- **Existence of a dyadic system on a space of homogeneous type** (Christ (1990), Theorem 11;
Hytönen–Kairema (2012), Theorem 2.2). Every pseudometric Borel space `(X, d, μ)` with a locally
finite, open-positive doubling measure `μ` with constant `D` admits a `TauCeti.DyadicSystem`
with fixed geometric parameters `δ = 1 / 8`, `c₀ = 1 / 3`, `C₀ = 2`, and explicit
`D`-dependent small-boundary parameters `κ = -log η / (2 log 8)` and `Cbd = 6 ^ κ * η⁻¹`,
where `η = 1 - (max D 2) ^ (-4)`. -/
theorem exists_dyadicSystem {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {D : ℝ≥0} [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hD : IsDoubling μ D) :
    ∃ 𝒟 : DyadicSystem X μ,
      𝒟.δ = 1 / 8 ∧ 𝒟.c₀ = 1 / 3 ∧ 𝒟.C₀ = 2 ∧
      𝒟.κ = -Real.log (1 - ((max D 2 : ℝ≥0) : ℝ) ^ (-4 : ℤ)) / (2 * Real.log 8) ∧
      𝒟.Cbd = (6 : ℝ) ^ 𝒟.κ * (1 - ((max D 2 : ℝ≥0) : ℝ) ^ (-4 : ℤ))⁻¹ := by
  let T := DyadicSystem.Construction.netTree hD
  let η : ℝ := 1 - ((max D 2 : ℝ≥0) : ℝ) ^ (-4 : ℤ)
  let κ : ℝ := -Real.log η / (2 * Real.log 8)
  obtain ⟨hη_pos, _, hκ_pos⟩ := DyadicSystem.Construction.NetTree.small_boundary_params_pos D
  refine ⟨{
    δ := DyadicSystem.Construction.scale
    c₀ := 1 / 3
    C₀ := 2
    κ := κ
    Cbd := (6 : ℝ) ^ κ * η⁻¹
    δ_pos := DyadicSystem.Construction.scale_pos
    δ_lt_one := DyadicSystem.Construction.scale_lt_one
    c₀_pos := by norm_num
    c₀_le_C₀ := by norm_num
    κ_pos := hκ_pos
    Cbd_nonneg := by positivity
    centers := DyadicSystem.Construction.NetTree.centers T
    countable_centers := DyadicSystem.Construction.NetTree.countable_centers T
    cube := fun k z ↦ DyadicSystem.Construction.NetTree.cube T k z.val
    measurableSet_cube := fun k z ↦
      DyadicSystem.Construction.NetTree.measurableSet_cube T k z.val
    pairwiseDisjoint_cube := DyadicSystem.Construction.NetTree.pairwiseDisjoint_cube T
    iUnion_cube := DyadicSystem.Construction.NetTree.iUnion_cube T
    ball_subset_cube := fun k z ↦ DyadicSystem.Construction.NetTree.ball_subset_cube T z.property
    cube_subset_ball := fun k z ↦ DyadicSystem.Construction.NetTree.cube_subset_ball T k z.val
    parent := fun k w ↦ ⟨DyadicSystem.Construction.NetTree.parentPt T k w.val,
      DyadicSystem.Construction.NetTree.parent_mem T k w.property⟩
    cube_subset_parent := fun k w ↦ DyadicSystem.Construction.NetTree.cube_subset_parent T w.property
    small_boundary := fun k z {_} ht0 _ ↦
      DyadicSystem.Construction.NetTree.small_boundary T hD z.property ht0
  }, rfl, rfl, rfl, rfl, rfl⟩

end TauCeti
