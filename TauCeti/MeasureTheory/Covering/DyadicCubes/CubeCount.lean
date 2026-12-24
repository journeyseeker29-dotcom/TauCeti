/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.NNReal.Defs
public import TauCeti.MeasureTheory.Covering.DyadicCubes.Basic
public import TauCeti.MeasureTheory.Measure.Doubling

/-!
# Cubes of a dyadic system meeting a ball

Let `𝒟` be a dyadic system on a pseudometric measurable space `X`, and let `μ` be a locally
finite measure that is positive on nonempty open sets and doubling. For a ball `B(x, r)` and a
level `k` with `r ≤ δ ^ k`, the centres of the level-`k` cubes meeting `B(x, r)` lie in the
closed ball of radius `(1 + C₀) δ ^ k` about `x` and are pairwise `c₀ δ ^ k`-separated.

## Main results

* `TauCeti.DyadicSystem.finite_setOf_cube_inter_ball_nonempty`: only finitely many level-`k`
  cubes meet `B(x, r)`.
* `TauCeti.DyadicSystem.encard_setOf_cube_inter_ball_nonempty_le`: their number is at most
  `D (1 + 4 (1 + C₀) / c₀) ^ (log₂ D)`.

## References

* M. Christ, *A `T(b)` theorem with remarks on analytic capacity and the Cauchy integral*,
  Colloq. Math. 60/61 (1990), 601–628.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace TauCeti.DyadicSystem

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X}
variable (𝒟 : DyadicSystem X μ)

/-- Centres of distinct cubes at level `k` are at distance at least `c₀ δ ^ k`. -/
theorem le_dist_of_ne {k : ℤ} {z₁ z₂ : 𝒟.centers k} (hne : z₁ ≠ z₂) :
    𝒟.c₀ * 𝒟.δ ^ k ≤ dist z₁.val z₂.val := by
  by_contra! hlt
  have hmem : z₁.val ∈ 𝒟.cube k z₂ := 𝒟.ball_subset_cube k z₂ (mem_ball.2 hlt)
  exact Set.disjoint_left.1 (𝒟.pairwiseDisjoint_cube k hne) (𝒟.center_mem_cube k z₁) hmem

variable {D : ℝ≥0}

/-- The centres at level `k` whose cubes meet `B(x, r)` lie in the closed ball of radius
`(1 + C₀) δ ^ k` about `x` and are pairwise `c₀ δ ^ k`-separated, when `r ≤ δ ^ k`. -/
private theorem subset_closedBall_and_pairwise {x : X} {r : ℝ} {k : ℤ}
    (hr : r ≤ 𝒟.δ ^ k) :
    {z : 𝒟.centers k | (𝒟.cube k z ∩ ball x r).Nonempty} ⊆
        {z : 𝒟.centers k | z.val ∈ closedBall x ((1 + 𝒟.C₀) * 𝒟.δ ^ k)} ∧
      ({z : 𝒟.centers k | (𝒟.cube k z ∩ ball x r).Nonempty}).Pairwise
        fun a b ↦ 𝒟.c₀ * 𝒟.δ ^ k ≤ dist a.val b.val := by
  refine ⟨?_, fun a _ b _ hab ↦ 𝒟.le_dist_of_ne hab⟩
  rintro z ⟨y, hyQ, hyB⟩
  have hyz : y ∈ ball z.val (𝒟.C₀ * 𝒟.δ ^ k) := 𝒟.cube_subset_ball k z hyQ
  rw [mem_ball] at hyz hyB
  simp only [mem_ofPred_eq, mem_closedBall]
  linarith [dist_triangle z.val y x, dist_comm y z.val,
    mul_le_mul_of_nonneg_left hr 𝒟.C₀_pos.le]

/-- **Finitely many cubes meet a ball.** Let `𝒟` be a dyadic system and `μ` a locally finite
measure that is positive on nonempty open sets and doubling, on a space whose open sets are
measurable. If `r ≤ δ ^ k`, then only finitely many level-`k` cubes meet the ball `B(x, r)`. -/
theorem finite_setOf_cube_inter_ball_nonempty [OpensMeasurableSpace X]
    [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] (hD : IsDoubling μ D) {x : X} {r : ℝ}
    {k : ℤ} (hr : r ≤ 𝒟.δ ^ k) :
    {z : 𝒟.centers k | (𝒟.cube k z ∩ ball x r).Nonempty}.Finite := by
  obtain ⟨hsub, hsep⟩ := 𝒟.subset_closedBall_and_pairwise (x := x) hr
  exact (hD.finite_of_le_dist_of_subset_closedBall (f := Subtype.val)
    (mul_pos 𝒟.c₀_pos (𝒟.δ_zpow_pos k)) hsep fun z hz ↦ hsub hz)

/-- **Bounded number of cubes meeting a ball.** Let `𝒟` be a dyadic system and `μ` a locally
finite measure that is positive on nonempty open sets and doubling with constant `D`, on a space
whose open sets are measurable. If `r ≤ δ ^ k`, then the number of level-`k` cubes meeting the
ball `B(x, r)` is at most `D (1 + 4 (1 + C₀) / c₀) ^ (log₂ D)`. -/
theorem encard_setOf_cube_inter_ball_nonempty_le [OpensMeasurableSpace X]
    [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] (hD : IsDoubling μ D) {x : X} {r : ℝ}
    {k : ℤ} (hr : r ≤ 𝒟.δ ^ k) :
    {z : 𝒟.centers k | (𝒟.cube k z ∩ ball x r).Nonempty}.encard ≤
      ENNReal.ofReal ((D : ℝ) * (1 + 4 * (1 + 𝒟.C₀) / 𝒟.c₀) ^ Real.logb 2 D) := by
  have hδk : 0 < 𝒟.δ ^ k := 𝒟.δ_zpow_pos k
  obtain ⟨hsub, hsep⟩ := 𝒟.subset_closedBall_and_pairwise (x := x) hr
  have hle := hD.encard_le_of_le_dist_of_subset_closedBall (f := Subtype.val)
    (R := (1 + 𝒟.C₀) * 𝒟.δ ^ k) (mul_pos 𝒟.c₀_pos hδk) hsep fun z hz ↦ hsub hz
  have hratio : 4 * ((1 + 𝒟.C₀) * 𝒟.δ ^ k) / (𝒟.c₀ * 𝒟.δ ^ k) =
      4 * (1 + 𝒟.C₀) / 𝒟.c₀ := by
    rw [← mul_assoc, mul_div_mul_right _ _ hδk.ne', mul_div_assoc]
  rwa [hratio] at hle

end TauCeti.DyadicSystem
