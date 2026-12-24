/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Covering.DyadicCubes.TreeOrder
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Christ's small-boundary estimate for the constructed cubes

For a net tree `T`, the boundary layer `bdryLayer T k z j` is the part of the cube `cube T k z`
within distance `(1 / 6) * scale ^ (k + j)` of its complement. For a doubling measure, the measure
of the layer at depth `j + 2` is at most `1 - (max D 2)⁻⁴` times the measure at depth `j`.

## Main results

* `TauCeti.DyadicSystem.Construction.NetTree.measure_bdryLayer_step`: the two-step contraction
  `μ (bdryLayer T k z (j + 2)) ≤ (1 - (max D 2)⁻⁴) * μ (bdryLayer T k z j)`.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace TauCeti.DyadicSystem.Construction.NetTree

variable {X : Type*} [PseudoMetricSpace X]

/-- Boundary layer of `Q = cube T k z` at depth `j : ℕ`. -/
noncomputable def bdryLayer (T : NetTree X) (k : ℤ) (z : X) (j : ℕ) : Set X :=
  {x ∈ cube T k z |
    infEDist x (cube T k z)ᶜ < ENNReal.ofReal ((1 / 6) * scale ^ (k + (j : ℤ)))}

private theorem disjoint_ball_bdryLayer (T : NetTree X) {k : ℤ} {z w : X} {j : ℕ}
    (hw : w ∈ centers T (k + j)) (hsub : cube T (k + j) w ⊆ cube T k z) :
    Disjoint (ball w ((1 / 6) * scale ^ (k + (j : ℤ)))) (bdryLayer T k z j) := by
  rw [Set.disjoint_left]
  intro u hu hlayer
  have hge : ENNReal.ofReal ((1 / 6) * scale ^ (k + (j : ℤ))) ≤ infEDist u (cube T k z)ᶜ := by
    refine le_infEDist.2 fun y hy ↦ ?_
    have hy_not := not_lt.1 fun hyb ↦ hy (hsub (ball_subset_cube T hw hyb))
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith [dist_triangle y u w, dist_comm y u, dist_comm u w, mem_ball.1 hu]
  exact hge.not_gt hlayer.2

private theorem subcube_subset_bdryLayer (T : NetTree X) {k : ℤ} {z w : X} {j : ℕ}
    (hsub : cube T (k + (j + 2 : ℕ)) w ⊆ cube T k z)
    (hmeet : (cube T (k + (j + 2 : ℕ)) w ∩ bdryLayer T k z (j + 2)).Nonempty) :
    cube T (k + (j + 2 : ℕ)) w ⊆ bdryLayer T k z j := by
  obtain ⟨x, hxQ, -, hxinf⟩ := hmeet
  obtain ⟨y, hyc, hxy⟩ := infEDist_lt_iff.1 hxinf
  rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff (by positivity [zpow_scale_pos (k + (j + 2 : ℕ))])]
    at hxy
  have hpow : scale ^ (k + ((j + 2 : ℕ) : ℤ)) = (1 / 64 : ℝ) * scale ^ (k + (j : ℤ)) := by
    rw [show k + ((j + 2 : ℕ) : ℤ) = (k + (j : ℤ)) + 2 by omega, zpow_add₀ scale_pos.ne']
    norm_num [scale]; ring
  rw [hpow] at hxy
  intro u huQ
  refine ⟨hsub huQ, infEDist_lt_iff.2 ⟨y, hyc, ?_⟩⟩
  rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff (by positivity [zpow_scale_pos (k + (j : ℤ))])]
  have hux : dist u x < 4 * ((1 / 64 : ℝ) * scale ^ (k + (j : ℤ))) := by
    have h1 := mem_ball.1 (cube_subset_ball T _ w huQ)
    have h2 := mem_ball.1 (cube_subset_ball T _ w hxQ)
    rw [hpow] at h1 h2
    linarith [dist_triangle u w x, dist_comm x w]
  linarith [dist_triangle u x y, zpow_scale_pos (k + (j : ℤ))]

/-- Positivity and range bounds for `η = 1 - (max D 2)⁻⁴` and `κ = -log η / (2 log 8)`. -/
theorem small_boundary_params_pos (D : ℝ≥0) :
    let D' : ℝ≥0 := max D 2
    let η : ℝ := 1 - (D' : ℝ) ^ (-4 : ℤ)
    0 < η ∧ η < 1 ∧ 0 < -Real.log η / (2 * Real.log 8) := by
  intro D' η
  have hD'2 : (2 : ℝ) ≤ D' := by exact_mod_cast le_max_right D 2
  have hD'pos : (0 : ℝ) < D' := by linarith
  have h4 : (1 : ℝ) < (D' : ℝ) ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hD'2 4
    norm_num at this
    linarith
  have hη_pos : 0 < η := by
    have : (D' : ℝ) ^ (-4 : ℤ) < 1 := by
      rw [zpow_neg, zpow_ofNat]; exact inv_lt_one_of_one_lt₀ h4
    linarith
  have hη_lt : η < 1 := by linarith [zpow_pos hD'pos (-4 : ℤ)]
  exact ⟨hη_pos, hη_lt, div_pos (neg_pos.2 (Real.log_neg hη_pos hη_lt))
    (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 8)])⟩

/-- Removing the inner ball `ball w ((1 / 6) * scale ^ l)` from `cube T l w` reduces its measure
by at least a factor `1 - (max D 2)⁻⁴`. -/
private theorem measure_cube_diff_ball_le (T : NetTree X) [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {D : ℝ≥0} [IsLocallyFiniteMeasure μ] (hD : IsDoubling μ D)
    {l : ℤ} {w : X} (hw : w ∈ centers T l) :
    μ (cube T l w \ ball w ((1 / 6) * scale ^ l)) ≤
      ENNReal.ofReal (1 - ((max D 2 : ℝ≥0) : ℝ) ^ (-4 : ℤ)) * μ (cube T l w) := by
  set D' : ℝ≥0 := max D 2
  have hD' : IsDoubling μ D' := hD.mono (le_max_left D 2)
  have hD'pos : (0 : ℝ) < D' := by
    have : (2 : ℝ) ≤ D' := by exact_mod_cast le_max_right D 2
    linarith
  set η : ℝ := 1 - (D' : ℝ) ^ (-4 : ℤ)
  set r := (1 / 6) * scale ^ l
  have hball_sub : ball w r ⊆ cube T l w :=
    (ball_subset_ball (by dsimp only [r]; linarith [zpow_scale_pos l])).trans
      (ball_subset_cube T hw)
  have hdoub : μ (cube T l w) ≤ (D' : ℝ≥0∞) ^ 4 * μ (ball w r) :=
    calc μ (cube T l w) ≤ μ (ball w (2 ^ 4 * r)) :=
          measure_mono ((cube_subset_ball T l w).trans
            (ball_subset_ball (by norm_num [r]; linarith [zpow_scale_pos l])))
      _ ≤ (D' : ℝ≥0∞) ^ 4 * μ (ball w r) := hD'.measure_ball_two_pow_mul_le w r 4
  have hfin : μ (cube T l w) ≠ ∞ :=
    ne_top_of_le_ne_top (hD'.measure_ball_ne_top w _) (measure_mono (cube_subset_ball T l w))
  rw [measure_sdiff hball_sub measurableSet_ball.nullMeasurableSet
    (ne_top_of_le_ne_top hfin (measure_mono hball_sub))]
  have hlb : ENNReal.ofReal ((D' : ℝ) ^ (-4 : ℤ)) * μ (cube T l w) ≤ μ (ball w r) := by
    rw [zpow_neg, zpow_ofNat, ENNReal.ofReal_inv_of_pos (pow_pos hD'pos 4),
      ← ENNReal.div_eq_inv_mul,
      ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.2 (pow_pos hD'pos 4)).ne')
        (Or.inl ENNReal.ofReal_ne_top), mul_comm, ← NNReal.coe_pow,
      ENNReal.ofReal_coe_nnreal, ENNReal.coe_pow]
    exact hdoub
  have hsum : ENNReal.ofReal η + ENNReal.ofReal ((D' : ℝ) ^ (-4 : ℤ)) = 1 := by
    rw [← ENNReal.ofReal_add (small_boundary_params_pos D).1.le (zpow_nonneg hD'pos.le _)]
    simp [η]
  refine tsub_le_iff_right.2 ?_
  calc μ (cube T l w)
      = ENNReal.ofReal η * μ (cube T l w) +
          ENNReal.ofReal ((D' : ℝ) ^ (-4 : ℤ)) * μ (cube T l w) := by
          rw [← add_mul, hsum, one_mul]
    _ ≤ ENNReal.ofReal η * μ (cube T l w) + μ (ball w r) := add_le_add_right hlb _

/-- Two-step measure contraction of the boundary layers. -/
theorem measure_bdryLayer_step (T : NetTree X) [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {D : ℝ≥0} [IsLocallyFiniteMeasure μ] (hD : IsDoubling μ D)
    {k : ℤ} {z : X} (hz : z ∈ centers T k) (j : ℕ) :
    μ (bdryLayer T k z (j + 2)) ≤
      ENNReal.ofReal (1 - ((max D 2 : ℝ≥0) : ℝ) ^ (-4 : ℤ)) * μ (bdryLayer T k z j) := by
  set l : ℤ := k + ((j + 2 : ℕ) : ℤ)
  set η : ℝ := 1 - ((max D 2 : ℝ≥0) : ℝ) ^ (-4 : ℤ)
  set W : Set X := {w ∈ centers T l |
    cube T l w ⊆ cube T k z ∧ (cube T l w ∩ bdryLayer T k z (j + 2)).Nonempty}
  have hW_count : W.Countable := (countable_centers T l).mono fun _ h ↦ h.1
  have hcov :
      bdryLayer T k z (j + 2) ⊆ ⋃ w ∈ W, cube T l w \ ball w ((1 / 6) * scale ^ l) := by
    intro x hx
    have hxU : x ∈ ⋃ w : centers T l, cube T l w.val := by rw [iUnion_cube]; trivial
    obtain ⟨w, hxw⟩ := mem_iUnion.1 hxU
    have hsub_anc : cube T l w.val ⊆ cube T k (ancestor T k (j + 2) w.val) :=
      cube_subset_ancestor T k (j + 2) w.property
    have heq : ancestor T k (j + 2) w.val = z := by
      by_contra hne
      exact Set.disjoint_left.1 (pairwiseDisjoint_cube T k
        (by intro h; exact hne (congrArg Subtype.val h) :
          (⟨ancestor T k (j + 2) w.val, ancestor_mem T k _ w.property⟩ : centers T k) ≠ ⟨z, hz⟩))
        (hsub_anc hxw) hx.1
    have hsub : cube T l w.val ⊆ cube T k z := heq ▸ hsub_anc
    exact mem_biUnion ⟨w.property, hsub, ⟨x, hxw, hx⟩⟩
      ⟨hxw, Set.disjoint_right.1 (disjoint_ball_bdryLayer T w.property hsub) hx⟩
  have hdisj : W.PairwiseDisjoint (cube T l) := fun a ha b hb hab ↦
    pairwiseDisjoint_cube T l
      (by intro h; exact hab (congrArg Subtype.val h) : (⟨a, ha.1⟩ : centers T l) ≠ ⟨b, hb.1⟩)
  have hW_sub : (⋃ w ∈ W, cube T l w) ⊆ bdryLayer T k z j :=
    iUnion₂_subset fun _ hw ↦ subcube_subset_bdryLayer T hw.2.1 hw.2.2
  have : Countable W := hW_count.to_subtype
  calc μ (bdryLayer T k z (j + 2))
      ≤ μ (⋃ w ∈ W, cube T l w \ ball w ((1 / 6) * scale ^ l)) := measure_mono hcov
    _ ≤ ∑' w : W, μ (cube T l w.val \ ball w.val ((1 / 6) * scale ^ l)) := by
        rw [biUnion_eq_iUnion]; exact measure_iUnion_le _
    _ ≤ ∑' w : W, ENNReal.ofReal η * μ (cube T l w.val) :=
        tsum_le_tsum (fun w ↦ measure_cube_diff_ball_le T hD w.property.1) (fun _ ↦ bot_le)
          ENNReal.summable
    _ = ENNReal.ofReal η * ∑' w : W, μ (cube T l w.val) := ENNReal.tsum_mul_left
    _ = ENNReal.ofReal η * μ (⋃ w ∈ W, cube T l w) := by
        rw [measure_biUnion hW_count hdisj (fun _ _ ↦ measurableSet_cube T l _)]
    _ ≤ ENNReal.ofReal η * μ (bdryLayer T k z j) := by gcongr

end TauCeti.DyadicSystem.Construction.NetTree
