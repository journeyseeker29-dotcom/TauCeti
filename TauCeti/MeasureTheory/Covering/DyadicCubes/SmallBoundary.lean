/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import TauCeti.MeasureTheory.Covering.DyadicCubes.TreeOrder
public import TauCeti.MeasureTheory.Measure.Doubling

/-!
# Boundary layers of the cubes of a net tree

For a net tree `T`, the boundary layer `boundaryLayer T k z j` is the part of the cube `cube T k z`
within distance `scale ^ (k + j) / 6` of its complement. For a doubling measure its measure decays
geometrically in `j`. This is Christ's argument for the small-boundary estimate of the dyadic cubes:
every subcube two levels below depth `j` that meets the layer of depth `j + 2` lies in the layer of
depth `j`, while the layer of depth `j + 2` misses a ball around its centre.

## Main results

* `TauCeti.DyadicSystem.Construction.NetTree.measure_boundaryLayer_two_mul_le`:
  `μ (boundaryLayer T k z (2 * n)) ≤ (1 - (max D 2)⁻⁴) ^ n * μ (cube T k z)`.

## References

* M. Christ, *A `T(b)` theorem with remarks on analytic capacity and the Cauchy integral*,
  Colloq. Math. 60/61 (1990), 601–628, Theorem 11.
* T. Hytönen and A. Kairema, *Systems of dyadic cubes in a doubling metric space*,
  Colloq. Math. 126 (2012), 1–33, Theorem 2.2.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace TauCeti.DyadicSystem.Construction

/-- The contraction factor `1 - (max D 2)⁻⁴` of the boundary layers lies strictly between `0`
and `1`. -/
theorem one_sub_max_zpow_mem_Ioo (D : ℝ≥0) :
    1 - ((max D 2 : ℝ≥0) : ℝ) ^ (-4 : ℤ) ∈ Ioo (0 : ℝ) 1 := by
  have h2 : (2 : ℝ) ≤ ((max D 2 : ℝ≥0) : ℝ) := by exact_mod_cast le_max_right D 2
  have hpos : (0 : ℝ) < ((max D 2 : ℝ≥0) : ℝ) := by linarith
  have hlt : ((max D 2 : ℝ≥0) : ℝ) ^ (-4 : ℤ) < 1 :=
    zpow_lt_one_of_neg₀ (by linarith) (by norm_num)
  exact ⟨by linarith, by linarith [zpow_pos hpos (-4 : ℤ)]⟩

namespace NetTree

variable {X : Type*} [PseudoMetricSpace X]

/-- The boundary layer of `cube T k z` at depth `j`: the points of the cube at distance less than
`scale ^ (k + j) / 6` from its complement. -/
def boundaryLayer (T : NetTree X scale) (k : ℤ) (z : X) (j : ℕ) : Set X :=
  {x ∈ cube T k z | infEDist x (cube T k z)ᶜ < ENNReal.ofReal ((1 / 6) * scale ^ (k + (j : ℤ)))}

/-- Membership in a boundary layer. -/
theorem mem_boundaryLayer_iff (T : NetTree X scale) (k : ℤ) (z : X) (j : ℕ) (x : X) :
    x ∈ boundaryLayer T k z j ↔ x ∈ cube T k z ∧
      infEDist x (cube T k z)ᶜ < ENNReal.ofReal ((1 / 6) * scale ^ (k + (j : ℤ))) :=
  Iff.rfl

/-- The ball of radius `scale ^ (k + j) / 6` around the centre of a subcube of level `k + j` misses
the layer of depth `j`. -/
private theorem disjoint_ball_boundaryLayer (T : NetTree X scale) {k : ℤ} {z w : X} {j : ℕ}
    (hw : w ∈ centers T (k + j)) (hsub : cube T (k + j) w ⊆ cube T k z) :
    Disjoint (ball w ((1 / 6) * scale ^ (k + (j : ℤ)))) (boundaryLayer T k z j) := by
  rw [Set.disjoint_left]
  intro u hu hlayer
  have hge : ENNReal.ofReal ((1 / 6) * scale ^ (k + (j : ℤ))) ≤ infEDist u (cube T k z)ᶜ := by
    refine le_infEDist.2 fun y hy ↦ ?_
    have hyw : (1 / 3) * scale ^ (k + (j : ℤ)) ≤ dist y w :=
      not_lt.1 fun h ↦ hy (hsub (ball_subset_cube T hw (mem_ball.2 h)))
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith [dist_triangle y u w, dist_comm y u, mem_ball.1 hu]
  exact hge.not_gt hlayer.2

/-- A subcube of level `k + (j + 2)` that meets the layer of depth `j + 2` lies in the layer of
depth `j`. -/
private theorem subcube_subset_boundaryLayer (T : NetTree X scale) {k : ℤ} {z w : X} {j : ℕ}
    (hsub : cube T (k + (j + 2 : ℕ)) w ⊆ cube T k z)
    (hmeet : (cube T (k + (j + 2 : ℕ)) w ∩ boundaryLayer T k z (j + 2)).Nonempty) :
    cube T (k + (j + 2 : ℕ)) w ⊆ boundaryLayer T k z j := by
  obtain ⟨x, hxQ, -, hxinf⟩ := hmeet
  obtain ⟨y, hyc, hxy⟩ := infEDist_lt_iff.1 hxinf
  rw [edist_dist,
    ENNReal.ofReal_lt_ofReal_iff (mul_pos (by norm_num) (zpow_pos scale_pos _))] at hxy
  have hpow : scale ^ (k + ((j + 2 : ℕ) : ℤ)) = (1 / 64 : ℝ) * scale ^ (k + (j : ℤ)) := by
    rw [show k + ((j + 2 : ℕ) : ℤ) = 2 + (k + (j : ℤ)) by omega, zpow_add₀ scale_pos.ne',
      show scale ^ (2 : ℤ) = 1 / 64 by norm_num [scale]]
  rw [hpow] at hxy
  intro u huQ
  refine ⟨hsub huQ, infEDist_lt_iff.2 ⟨y, hyc, ?_⟩⟩
  rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff (mul_pos (by norm_num) (zpow_pos scale_pos _))]
  have h1 := mem_ball.1 (cube_subset_ball T _ w huQ)
  have h2 := mem_ball.1 (cube_subset_ball T _ w hxQ)
  rw [hpow] at h1 h2
  linarith [dist_triangle u w x, dist_comm x w, dist_triangle u x y,
    zpow_pos scale_pos (k + (j : ℤ))]

/-- Removing the inner ball `ball w ((1 / 6) * scale ^ l)` from `cube T l w` reduces its measure
by at least a factor `1 - (max D 2)⁻⁴`. -/
private theorem measure_cube_diff_ball_le (T : NetTree X scale) [MeasurableSpace X]
    [OpensMeasurableSpace X]
    {μ : Measure X} {D : ℝ≥0} [IsLocallyFiniteMeasure μ] (hD : IsDoubling μ D)
    {l : ℤ} {w : X} (hw : w ∈ centers T l) :
    μ (cube T l w \ ball w ((1 / 6) * scale ^ l)) ≤
      ENNReal.ofReal (1 - ((max D 2 : ℝ≥0) : ℝ) ^ (-4 : ℤ)) * μ (cube T l w) := by
  set D' : ℝ≥0 := max D 2
  have hD' : IsDoubling μ D' := hD.mono (le_max_left D 2)
  have hD'pos : (0 : ℝ) < D' := by
    have : (2 : ℝ) ≤ D' := by exact_mod_cast le_max_right D 2
    linarith
  set r := (1 / 6) * scale ^ l
  have hball_sub : ball w r ⊆ cube T l w :=
    (ball_subset_ball (by dsimp only [r]; linarith [zpow_pos scale_pos l])).trans
      (ball_subset_cube T hw)
  have hle : 2 * scale ^ l ≤ 2 ^ 4 * r := by dsimp only [r]; linarith [zpow_pos scale_pos l]
  have hdoub : μ (cube T l w) ≤ (D' : ℝ≥0∞) ^ 4 * μ (ball w r) :=
    calc μ (cube T l w) ≤ μ (ball w (2 ^ 4 * r)) :=
          measure_mono ((cube_subset_ball T l w).trans (ball_subset_ball hle))
      _ ≤ (D' : ℝ≥0∞) ^ 4 * μ (ball w r) := hD'.measure_ball_two_pow_mul_le w r 4
  have hfin : μ (cube T l w) ≠ ∞ :=
    ne_top_of_le_ne_top (hD'.measure_ball_ne_top w _) (measure_mono (cube_subset_ball T l w))
  rw [measure_sdiff hball_sub measurableSet_ball.nullMeasurableSet
    (ne_top_of_le_ne_top hfin (measure_mono hball_sub))]
  have hlb : ENNReal.ofReal ((D' : ℝ) ^ (-4 : ℤ)) * μ (cube T l w) ≤ μ (ball w r) := by
    have hinv : ENNReal.ofReal ((D' : ℝ) ^ (-4 : ℤ)) = ((D' : ℝ≥0∞) ^ 4)⁻¹ := by
      rw [zpow_neg, zpow_ofNat, ENNReal.ofReal_inv_of_pos (pow_pos hD'pos 4),
        ENNReal.ofReal_pow hD'pos.le, ENNReal.ofReal_coe_nnreal, ENNReal.coe_pow]
    rw [hinv]
    exact (ENNReal.inv_mul_le_iff₀ (ENNReal.pow_pos (ENNReal.coe_pos.2 (by positivity)) 4).ne'
      ENNReal.pow_ne_top ENNReal.coe_ne_top).2 hdoub
  have hsum : ENNReal.ofReal (1 - (D' : ℝ) ^ (-4 : ℤ)) +
      ENNReal.ofReal ((D' : ℝ) ^ (-4 : ℤ)) = 1 := by
    rw [← ENNReal.ofReal_add (one_sub_max_zpow_mem_Ioo D).1.le (zpow_nonneg hD'pos.le _),
      sub_add_cancel, ENNReal.ofReal_one]
  refine tsub_le_iff_right.2 ?_
  calc μ (cube T l w)
      = ENNReal.ofReal (1 - (D' : ℝ) ^ (-4 : ℤ)) * μ (cube T l w) +
          ENNReal.ofReal ((D' : ℝ) ^ (-4 : ℤ)) * μ (cube T l w) := by
          rw [← add_mul, hsum, one_mul]
    _ ≤ ENNReal.ofReal (1 - (D' : ℝ) ^ (-4 : ℤ)) * μ (cube T l w) + μ (ball w r) :=
        add_le_add le_rfl hlb

/-- Going down two levels contracts the measure of the boundary layers. -/
private theorem measure_boundaryLayer_add_two_le (T : NetTree X scale) [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} {D : ℝ≥0} [IsLocallyFiniteMeasure μ]
    (hD : IsDoubling μ D)
    {k : ℤ} {z : X} (hz : z ∈ centers T k) (j : ℕ) :
    μ (boundaryLayer T k z (j + 2)) ≤
      ENNReal.ofReal (1 - ((max D 2 : ℝ≥0) : ℝ) ^ (-4 : ℤ)) * μ (boundaryLayer T k z j) := by
  set l : ℤ := k + ((j + 2 : ℕ) : ℤ)
  set η : ℝ := 1 - ((max D 2 : ℝ≥0) : ℝ) ^ (-4 : ℤ)
  set W : Set X := {w ∈ centers T l |
    cube T l w ⊆ cube T k z ∧ (cube T l w ∩ boundaryLayer T k z (j + 2)).Nonempty}
  have hW_count : W.Countable := (countable_centers T l).mono fun _ h ↦ h.1
  have hcov :
      boundaryLayer T k z (j + 2) ⊆ ⋃ w ∈ W, cube T l w \ ball w ((1 / 6) * scale ^ l) := by
    intro x hx
    obtain ⟨w, hxw⟩ := mem_iUnion.1 ((iUnion_cube T l).ge (mem_univ x))
    have hsub_anc : cube T l w.val ⊆ cube T k (ancestor T k (j + 2) w.val) :=
      cube_subset_ancestor T k (j + 2) w.val
    have heq : ancestor T k (j + 2) w.val = z := by
      by_contra hne
      exact Set.disjoint_left.1 (pairwiseDisjoint_cube T k
        (by intro h; exact hne (congrArg Subtype.val h) :
          (⟨ancestor T k (j + 2) w.val, ancestor_mem T k _ w.property⟩ : centers T k) ≠ ⟨z, hz⟩))
        (hsub_anc hxw) hx.1
    have hsub : cube T l w.val ⊆ cube T k z := heq ▸ hsub_anc
    exact mem_biUnion ⟨w.property, hsub, ⟨x, hxw, hx⟩⟩
      ⟨hxw, Set.disjoint_right.1 (disjoint_ball_boundaryLayer T w.property hsub) hx⟩
  have hdisj : W.PairwiseDisjoint (cube T l) := fun a ha b hb hab ↦
    pairwiseDisjoint_cube T l
      (by intro h; exact hab (congrArg Subtype.val h) : (⟨a, ha.1⟩ : centers T l) ≠ ⟨b, hb.1⟩)
  have hW_sub : (⋃ w ∈ W, cube T l w) ⊆ boundaryLayer T k z j :=
    iUnion₂_subset fun _ hw ↦ subcube_subset_boundaryLayer T hw.2.1 hw.2.2
  have : Countable W := hW_count.to_subtype
  calc μ (boundaryLayer T k z (j + 2))
      ≤ μ (⋃ w ∈ W, cube T l w \ ball w ((1 / 6) * scale ^ l)) := measure_mono hcov
    _ ≤ ∑' w : W, μ (cube T l w.val \ ball w.val ((1 / 6) * scale ^ l)) := by
        rw [biUnion_eq_iUnion]; exact measure_iUnion_le _
    _ ≤ ∑' w : W, ENNReal.ofReal η * μ (cube T l w.val) :=
        tsum_le_tsum fun w ↦ measure_cube_diff_ball_le T hD w.property.1
    _ = ENNReal.ofReal η * ∑' w : W, μ (cube T l w.val) := ENNReal.tsum_mul_left
    _ = ENNReal.ofReal η * μ (⋃ w ∈ W, cube T l w) := by
        rw [measure_biUnion hW_count hdisj (fun _ _ ↦ measurableSet_cube T l _)]
    _ ≤ ENNReal.ofReal η * μ (boundaryLayer T k z j) := by gcongr

/-- **Decay of the boundary layers.** For a doubling measure `μ` with constant `D`, the boundary
layer of `cube T k z` at depth `2 * n` has at most `(1 - (max D 2)⁻⁴) ^ n` times the measure of the
cube. -/
theorem measure_boundaryLayer_two_mul_le (T : NetTree X scale) [MeasurableSpace X]
    [OpensMeasurableSpace X]
    {μ : Measure X} {D : ℝ≥0} [IsLocallyFiniteMeasure μ] (hD : IsDoubling μ D)
    {k : ℤ} {z : X} (hz : z ∈ centers T k) (n : ℕ) :
    μ (boundaryLayer T k z (2 * n)) ≤
      ENNReal.ofReal (1 - ((max D 2 : ℝ≥0) : ℝ) ^ (-4 : ℤ)) ^ n * μ (cube T k z) := by
  induction n with
  | zero =>
    rw [pow_zero, one_mul]
    exact measure_mono fun x hx ↦ hx.1
  | succ n ih =>
    rw [mul_add, mul_one, pow_succ', mul_assoc]
    exact (measure_boundaryLayer_add_two_le T hD hz (2 * n)).trans (by gcongr)

end NetTree

end TauCeti.DyadicSystem.Construction
