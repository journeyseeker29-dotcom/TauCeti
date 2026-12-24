/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Basic.Rel.Cover
public import TauCeti.Basic.Rel.Separated
public import TauCeti.MeasureTheory.Measure.Doubling

/-!
# Nets with parents for the construction of a dyadic system

The construction of a dyadic system on a space of homogeneous type starts from maximal
`scale ^ k`-separated nets `centers k`, with `scale = 1 / 8`, together with a parent map from
`centers (k + 1)` to `centers k`. This file builds them.

## Main definitions

* `TauCeti.DyadicSystem.Construction.scale`: the scale parameter `1 / 8`.
* `TauCeti.DyadicSystem.Construction.NetTree`: maximal separated nets at every level, with
  parents.
* `TauCeti.DyadicSystem.Construction.netTree`: a `NetTree` on a space of homogeneous type.

## References

* M. Christ, *A `T(b)` theorem with remarks on analytic capacity and the Cauchy integral*,
  Colloq. Math. 60/61 (1990), 601–628, Theorem 11.
* T. Hytönen and A. Kairema, *Systems of dyadic cubes in a doubling metric space*,
  Colloq. Math. 126 (2012), 1–33.
-/

public section

open MeasureTheory Metric Set
open scoped NNReal

namespace TauCeti.DyadicSystem.Construction

/-- Fixed scale parameter `1 / 8`. -/
noncomputable abbrev scale : ℝ := 1 / 8

theorem scale_pos : (0 : ℝ) < scale := by norm_num

theorem scale_lt_one : scale < (1 : ℝ) := by norm_num

theorem zpow_scale_pos (k : ℤ) : (0 : ℝ) < scale ^ k := zpow_pos scale_pos k

variable {X : Type*} [PseudoMetricSpace X]

/-- For `r > 0`, every pseudometric space has an `r`-separated subset `N` (pairwise distances
`≥ r`) that is maximal: every point of `X` lies at distance `< r` from some point of `N`. -/
private theorem exists_maximal_separated {r : ℝ} (hr : 0 < r) :
    ∃ N : Set X, (N.Pairwise fun a b ↦ r ≤ dist a b) ∧
      ∀ x : X, ∃ z ∈ N, dist x z < r := by
  let U : SetRel X X := {p | dist p.1 p.2 < r}
  have : U.IsRefl := ⟨fun x ↦ by simpa [U] using hr⟩
  have : U.IsSymm := ⟨fun x y (h : dist x y < r) ↦ by simpa [U, dist_comm] using h⟩
  obtain ⟨N, -, hN⟩ := SetRel.IsSeparated.exists_le_maximal (R := U) (s := univ) (t := ∅)
    (empty_subset _) SetRel.IsSeparated.empty
  refine ⟨N, fun a ha b hb hab ↦ not_lt.1 (hN.1.2 ha hb hab), fun x ↦ ?_⟩
  obtain ⟨z, hz, hzx⟩ := SetRel.IsCover.of_maximal_isSeparated hN (mem_univ x)
  exact ⟨z, hz, hzx⟩

/-- A tree of maximal `scale ^ k`-separated nets with parent assignments and local finiteness. -/
structure NetTree (X : Type*) [PseudoMetricSpace X] where
  /-- The maximal `scale ^ k`-separated net at level `k`. -/
  centers : ℤ → Set X
  /-- Points in `centers k` are at distance at least `scale ^ k`. -/
  pairwise_le_dist : ∀ k, (centers k).Pairwise fun a b ↦ scale ^ k ≤ dist a b
  /-- Every point of `X` lies within `scale ^ k` of some point of `centers k`. -/
  exists_mem_dist_lt : ∀ k x, ∃ z ∈ centers k, dist x z < scale ^ k
  /-- Parent map from level `k + 1` to level `k`. -/
  parent : ℤ → X → X
  /-- Parents of level-`(k + 1)` points lie in `centers k`. -/
  parent_mem : ∀ k {w}, w ∈ centers (k + 1) → parent k w ∈ centers k
  /-- Every level-`(k + 1)` point lies within `scale ^ k` of its parent. -/
  dist_parent_lt : ∀ k {w}, w ∈ centers (k + 1) → dist w (parent k w) < scale ^ k
  /-- A level-`k` point within `(1 / 2) * scale ^ k` is necessarily the parent. -/
  parent_eq_of_dist_lt : ∀ k {w z}, w ∈ centers (k + 1) → z ∈ centers k →
    dist w z < (1 / 2) * scale ^ k → parent k w = z
  /-- Every ball meets `centers k` in a finite set. -/
  finite_inter_ball : ∀ k x R, (centers k ∩ ball x R).Finite

/-- Each net `centers k` is countable. -/
theorem NetTree.countable_centers (T : NetTree X) (k : ℤ) : (T.centers k).Countable := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · exact (Set.eq_empty_of_isEmpty (T.centers k)).symm ▸ countable_empty
  · rw [show T.centers k = ⋃ n : ℕ, (T.centers k ∩ ball x₀ n) by
      rw [← inter_iUnion, iUnion_ball_nat, inter_univ]]
    exact countable_iUnion fun n ↦ (T.finite_inter_ball k x₀ n).countable

/-- A `NetTree` on any space of homogeneous type. -/
noncomputable def netTree [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} {D : ℝ≥0} [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hD : IsDoubling μ D) : NetTree X := by
  classical
  let hnet := fun k : ℤ ↦ exists_maximal_separated (X := X) (zpow_scale_pos k)
  let centers : ℤ → Set X := fun k ↦ (hnet k).choose
  have hsep : ∀ k, (centers k).Pairwise fun a b ↦ scale ^ k ≤ dist a b :=
    fun k ↦ (hnet k).choose_spec.1
  have hcov : ∀ k x, ∃ z ∈ centers k, dist x z < scale ^ k := fun k ↦ (hnet k).choose_spec.2
  let parent : ℤ → X → X := fun k w ↦
    if h : ∃ z ∈ centers k, dist w z < (1 / 2) * scale ^ k then h.choose else (hcov k w).choose
  refine
    { centers := centers
      pairwise_le_dist := hsep
      exists_mem_dist_lt := hcov
      parent := parent
      parent_mem := fun k w _ ↦ by
        dsimp only [parent]; split_ifs with h
        · exact h.choose_spec.1
        · exact (hcov k w).choose_spec.1
      dist_parent_lt := fun k w _ ↦ by
        dsimp only [parent]; split_ifs with h
        · linarith [h.choose_spec.2, zpow_scale_pos k]
        · exact (hcov k w).choose_spec.2
      parent_eq_of_dist_lt := fun k w z _ hz hlt ↦ by
        have hex : ∃ z' ∈ centers k, dist w z' < (1 / 2) * scale ^ k := ⟨z, hz, hlt⟩
        dsimp only [parent]; rw [dite_eq_left hex]; by_contra hne
        linarith [hsep k hex.choose_spec.1 hz hne, dist_triangle hex.choose w z,
          dist_comm hex.choose w, hex.choose_spec.2]
      finite_inter_ball := fun k x R ↦
        hD.finite_of_le_dist_of_subset_closedBall (f := id) (zpow_scale_pos k)
          ((hsep k).mono inter_subset_left) fun _ hz ↦ ball_subset_closedBall hz.2 }

end TauCeti.DyadicSystem.Construction
