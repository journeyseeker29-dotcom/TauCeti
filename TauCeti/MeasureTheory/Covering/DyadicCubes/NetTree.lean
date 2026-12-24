/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Doubling
public import TauCeti.Topology.MetricSpace.Cover

/-!
# Nets with parents for the construction of a dyadic system

The construction of a dyadic system on a space of homogeneous type starts from maximal
`scale ^ k`-separated nets `centers k`, with `scale = 1 / 8`, together with a parent map from
`centers (k + 1)` to `centers k`. This file builds them on every space that carries a locally finite
doubling measure which is positive on nonempty open sets. The cubes of the dyadic system are later
assembled from the descendants of the net points.

## Main definitions

* `TauCeti.DyadicSystem.Construction.scale`: the scale parameter `1 / 8`.
* `TauCeti.DyadicSystem.Construction.NetTree`: maximal separated nets at every level, with
  parents.
* `TauCeti.DyadicSystem.Construction.NetTree.parentPt`: the parent map as a map `X → X`.
* `TauCeti.DyadicSystem.Construction.netTree`: a `NetTree` on a space of homogeneous type.

## References

* M. Christ, *A `T(b)` theorem with remarks on analytic capacity and the Cauchy integral*,
  Colloq. Math. 60/61 (1990), 601–628, Theorem 11.
* T. Hytönen and A. Kairema, *Systems of dyadic cubes in a doubling metric space*,
  Colloq. Math. 126 (2012), 1–33, Theorem 2.2.
-/

public section

open MeasureTheory Metric Set
open scoped NNReal

namespace TauCeti.DyadicSystem.Construction

/-- Fixed scale parameter `1 / 8`. -/
noncomputable abbrev scale : ℝ := 1 / 8

/-- The scale parameter is positive. -/
theorem scale_pos : (0 : ℝ) < scale := by norm_num

/-- The scale parameter is less than `1`. -/
theorem scale_lt_one : scale < (1 : ℝ) := by norm_num

/-- Every integer power of the scale parameter is positive. -/
theorem scale_zpow_pos (k : ℤ) : (0 : ℝ) < scale ^ k := zpow_pos scale_pos k

variable {X : Type*} [PseudoMetricSpace X]

/-- A tree of maximal `scale ^ k`-separated nets with parent assignments and local finiteness.
Separation is `scale ^ k ≤ dist a b` and covering is `dist x z < scale ^ k`, the conventions of
Hytönen and Kairema; they are complementary, so a net is separated and covering with the same
radius. -/
structure NetTree (X : Type*) [PseudoMetricSpace X] where
  /-- The maximal `scale ^ k`-separated net at level `k`. -/
  centers : ℤ → Set X
  /-- Points in `centers k` are at distance at least `scale ^ k`. -/
  pairwise_le_dist : ∀ k, (centers k).Pairwise fun a b ↦ scale ^ k ≤ dist a b
  /-- Every point of `X` lies within `scale ^ k` of some point of `centers k`. -/
  exists_mem_dist_lt : ∀ k x, ∃ z ∈ centers k, dist x z < scale ^ k
  /-- Parent map from the level-`(k + 1)` centres to the level-`k` centres. -/
  parent : ∀ k, centers (k + 1) → centers k
  /-- Every level-`(k + 1)` point lies within `scale ^ k` of its parent. -/
  dist_parent_lt : ∀ k (w : centers (k + 1)), dist w.val (parent k w).val < scale ^ k
  /-- A level-`k` point within `(1 / 2) * scale ^ k` is necessarily the parent. -/
  parent_eq_of_dist_lt : ∀ k (w : centers (k + 1)) {z}, z ∈ centers k →
    dist w.val z < (1 / 2) * scale ^ k → (parent k w).val = z
  /-- Every ball meets `centers k` in a finite set. -/
  finite_inter_ball : ∀ k x R, (centers k ∩ ball x R).Finite

namespace NetTree

/-- The parent of `w` at level `k`, as a point of `X`; it is `w` itself if
`w ∉ centers (k + 1)`. -/
noncomputable def parentPt (T : NetTree X) (k : ℤ) (w : X) : X :=
  open Classical in
  if h : w ∈ T.centers (k + 1) then (T.parent k ⟨w, h⟩).val else w

/-- On `centers (k + 1)`, `parentPt` is the parent map of the net tree. -/
theorem parentPt_of_mem (T : NetTree X) (k : ℤ) {w : X} (hw : w ∈ T.centers (k + 1)) :
    T.parentPt k w = (T.parent k ⟨w, hw⟩).val := by
  classical
  simp only [parentPt, dite_eq_left hw]

/-- Off `centers (k + 1)`, `parentPt` is the identity. -/
theorem parentPt_of_notMem (T : NetTree X) (k : ℤ) {w : X} (hw : w ∉ T.centers (k + 1)) :
    T.parentPt k w = w := by
  classical
  simp only [parentPt, dite_eq_right hw]

/-- Parents of level-`(k + 1)` points lie in `centers k`. -/
theorem parentPt_mem (T : NetTree X) (k : ℤ) {w : X} (hw : w ∈ T.centers (k + 1)) :
    T.parentPt k w ∈ T.centers k := by
  rw [parentPt_of_mem T k hw]; exact (T.parent k ⟨w, hw⟩).property

/-- The map `parentPt` at level `k` moves every point by less than `scale ^ k`. -/
theorem dist_parentPt_lt (T : NetTree X) (k : ℤ) (w : X) :
    dist w (T.parentPt k w) < scale ^ k := by
  by_cases hw : w ∈ T.centers (k + 1)
  · rw [parentPt_of_mem T k hw]; exact T.dist_parent_lt k ⟨w, hw⟩
  · rw [parentPt_of_notMem T k hw, dist_self]; exact scale_zpow_pos k

/-- A level-`k` point within `(1 / 2) * scale ^ k` of a level-`(k + 1)` point is necessarily its
parent. -/
theorem parentPt_eq_of_dist_lt (T : NetTree X) (k : ℤ) {w z : X}
    (hw : w ∈ T.centers (k + 1)) (hz : z ∈ T.centers k) (hlt : dist w z < (1 / 2) * scale ^ k) :
    T.parentPt k w = z := by
  rw [parentPt_of_mem T k hw]; exact T.parent_eq_of_dist_lt k ⟨w, hw⟩ hz hlt

/-- Each net `centers k` is countable. -/
theorem countable_centers (T : NetTree X) (k : ℤ) : (T.centers k).Countable := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · exact (Set.eq_empty_of_isEmpty (T.centers k)).symm ▸ countable_empty
  · rw [show T.centers k = ⋃ n : ℕ, (T.centers k ∩ ball x₀ n) by
      rw [← inter_iUnion, iUnion_ball_nat, inter_univ]]
    exact countable_iUnion fun n ↦ (T.finite_inter_ball k x₀ n).countable

end NetTree

/-- A `NetTree` on a space of homogeneous type: a pseudometric space with a locally finite doubling
measure that is positive on nonempty open sets, whose open sets are measurable. -/
noncomputable def netTree [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} {D : ℝ≥0} [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hD : IsDoubling μ D) : NetTree X := by
  classical
  let hnet := fun k : ℤ ↦
    TauCeti.Metric.exists_separated_forall_exists_dist_lt (X := X) (scale_zpow_pos k) univ
  let centers : ℤ → Set X := fun k ↦ (hnet k).choose
  have hsep : ∀ k, (centers k).Pairwise fun a b ↦ scale ^ k ≤ dist a b :=
    fun k ↦ (hnet k).choose_spec.2.1
  have hcov : ∀ k x, ∃ z ∈ centers k, dist x z < scale ^ k :=
    fun k x ↦ (hnet k).choose_spec.2.2 x (mem_univ x)
  let par : ∀ k, centers (k + 1) → centers k := fun k w ↦
    if h : ∃ z ∈ centers k, dist w.val z < (1 / 2) * scale ^ k then ⟨h.choose, h.choose_spec.1⟩
    else ⟨(hcov k w.val).choose, (hcov k w.val).choose_spec.1⟩
  refine
    { centers := centers
      pairwise_le_dist := hsep
      exists_mem_dist_lt := hcov
      parent := par
      dist_parent_lt := fun k w ↦ by
        dsimp only [par]; split_ifs with h
        · linarith [h.choose_spec.2, scale_zpow_pos k]
        · exact (hcov k w.val).choose_spec.2
      parent_eq_of_dist_lt := fun k w z hz hlt ↦ by
        have hex : ∃ z' ∈ centers k, dist w.val z' < (1 / 2) * scale ^ k := ⟨z, hz, hlt⟩
        dsimp only [par]; rw [dite_eq_left hex]; by_contra hne
        linarith [hsep k hex.choose_spec.1 hz hne, dist_triangle hex.choose w.val z,
          dist_comm hex.choose w.val, hex.choose_spec.2]
      finite_inter_ball := fun k x R ↦
        hD.finite_of_le_dist_of_subset_closedBall (f := id) (scale_zpow_pos k)
          ((hsep k).mono inter_subset_left) fun _ hz ↦ ball_subset_closedBall hz.2 }

end TauCeti.DyadicSystem.Construction
