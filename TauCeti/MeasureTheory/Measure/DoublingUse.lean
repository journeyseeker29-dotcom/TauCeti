/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Covering.DyadicCubes.Basic
public import TauCeti.MeasureTheory.Measure.Doubling
public import Mathlib.Topology.MetricSpace.CoveringNumbers
import Mathlib.Algebra.Order.Floor.Extended

/-! # Use test -/

public section

namespace TauCeti

open MeasureTheory Metric Set
open scoped ENNReal NNReal

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X} {D : ℝ≥0}
  [OpensMeasurableSpace X] [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]

/-- The roadmap's form: a subset of an open ball, with a real bound for its number of points. -/
theorem use_subset (hD : IsDoubling μ D) {s : Set X} {x : X} {r R : ℝ} (hr : 0 < r) (hR : 0 ≤ R)
    (hs : s ⊆ ball x R) (hsep : s.Pairwise fun a b ↦ r ≤ dist a b) :
    s.Finite ∧ (s.ncard : ℝ) ≤ D * (1 + 4 * R / r) ^ Real.logb 2 D := by
  have hb : ∀ a ∈ s, a ∈ closedBall x R := fun a ha ↦ ball_subset_closedBall (hs ha)
  have hfin := hD.finite_of_le_dist_of_subset_closedBall hr hsep hb
  have h := hD.encard_le_of_le_dist_of_subset_closedBall hr hsep hb
  rw [← hfin.cast_ncard_eq, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  exact ⟨hfin, h⟩

/-- The packing number of a ball. -/
theorem use_packing (hD : IsDoubling μ D) (x : X) (R : ℝ) {ε : ℝ≥0} (hε : 0 < ε) :
    (packingNumber ε (closedBall x R) : ℝ≥0∞) ≤
      ENNReal.ofReal (D * (1 + 4 * R / ε) ^ Real.logb 2 D) := by
  simp only [packingNumber, ENat.toENNReal_iSup]
  refine iSup₂_le fun C hC ↦ iSup_le fun hsep ↦ ?_
  refine hD.encard_le_of_le_dist_of_subset_closedBall (f := id) (NNReal.coe_pos.2 hε)
    (fun a ha b hb hab ↦ ?_) hC
  have h : (ε : ℝ≥0∞) < edist a b := hsep ha hb hab
  rw [eDist_nnDist, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nnDist] at h
  exact h.le

/-- Dyadic cubes of level `k` that meet a ball of radius at most `δ ^ k`. -/
theorem use_cubes (hD : IsDoubling μ D) (𝒟 : DyadicSystem X μ) {k : ℤ} {x : X} {r : ℝ}
    (hr : r ≤ 𝒟.δ ^ k) :
    ({z : 𝒟.centers k | (𝒟.cube k z ∩ ball x r).Nonempty}.encard : ℝ≥0∞) ≤
      ENNReal.ofReal (D * (1 + 4 * (1 + 𝒟.C₀) / 𝒟.c₀) ^ Real.logb 2 D) := by
  have hδ := 𝒟.δ_zpow_pos k
  have hc := 𝒟.c₀_pos
  have h := hD.encard_le_of_le_dist_of_subset_closedBall (f := Subtype.val) (x := x)
    (S := {z : 𝒟.centers k | (𝒟.cube k z ∩ ball x r).Nonempty}) (R := (1 + 𝒟.C₀) * 𝒟.δ ^ k)
    (mul_pos hc hδ) (fun a _ b _ hab ↦ ?_) ?_
  · have h1 : 4 * ((1 + 𝒟.C₀) * 𝒟.δ ^ k) / (𝒟.c₀ * 𝒟.δ ^ k) = 4 * (1 + 𝒟.C₀) / 𝒟.c₀ := by
      field_simp
    rwa [h1] at h
  · by_contra! hlt
    exact Set.disjoint_left.1 (𝒟.pairwiseDisjoint_cube k hab) (𝒟.center_mem_cube k a)
      (𝒟.ball_subset_cube k b (mem_ball.2 hlt))
  · rintro z ⟨y, hyQ, hyB⟩
    have hyz := mem_ball.1 (𝒟.cube_subset_ball k z hyQ)
    rw [mem_ball] at hyB
    rw [mem_closedBall]
    linarith [dist_triangle z.val y x, dist_comm y z.val]

end TauCeti
