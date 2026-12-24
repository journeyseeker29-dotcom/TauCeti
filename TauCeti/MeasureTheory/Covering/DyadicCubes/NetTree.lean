/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.NNReal.Defs
public import TauCeti.MeasureTheory.Covering.DyadicCubes.Basic
public import TauCeti.MeasureTheory.Measure.Doubling
import Mathlib.Order.Zorn
import Mathlib.Order.Preorder.PairwiseChain

/-!
# Nets with parents for the construction of a dyadic system

The construction of a dyadic system on a space of homogeneous type starts from maximal
`scale ^ k`-separated nets `Z k`, with `scale = 1 / 8`, together with a parent map from
`Z (k + 1)` to `Z k`. This file builds them.

## Main definitions

* `TauCeti.DyadicSystem.Construction.scale`: the scale parameter `1 / 8`.
* `TauCeti.DyadicSystem.Construction.NetTree`: maximal separated nets at every level, with
  parents.
* `TauCeti.DyadicSystem.Construction.buildNetTree`: a `NetTree` on a space of homogeneous type.

## References

* M. Christ, *A `T(b)` theorem with remarks on analytic capacity and the Cauchy integral*,
  Colloq. Math. 60/61 (1990), 601–628, Theorem 11.
* T. Hytönen and A. Kairema, *Systems of dyadic cubes in a doubling metric space*,
  Colloq. Math. 126 (2012), 1–33.
-/

public section

open MeasureTheory Metric Set Filter
open scoped NNReal

namespace TauCeti.DyadicSystem.Construction

variable {X : Type*} [PseudoMetricSpace X]

/-- Fixed scale parameter `1 / 8`. -/
noncomputable abbrev scale : ℝ := 1 / 8

theorem scale_pos : (0 : ℝ) < scale := by norm_num

theorem scale_lt_one : scale < (1 : ℝ) := by norm_num

theorem zpow_scale_pos (k : ℤ) : (0 : ℝ) < scale ^ k := zpow_pos scale_pos k

/-- Zorn's lemma produces a maximal `r`-separated subset of any pseudometric space for
`r > 0`. -/
theorem exists_maximal_separated {r : ℝ} (hr : 0 < r) :
    ∃ Z : Set X, (Z.Pairwise fun a b ↦ r ≤ dist a b) ∧ ∀ x : X, ∃ z ∈ Z, dist x z < r := by
  let S : Set (Set X) := {s | s.Pairwise fun a b ↦ r ≤ dist a b}
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub :=
    fun c hc hch ↦ ⟨⋃₀ c, hch.pairwise_sUnion.2 hc, fun s hs ↦ subset_sUnion_of_mem hs⟩
  obtain ⟨Z, hZS, hmax⟩ := zorn_subset S hchain
  refine ⟨Z, hZS, fun x ↦ by_contra fun hfar ↦ ?_⟩
  push Not at hfar
  have hmem : insert x Z ∈ S := fun a ha b hb hab ↦ by
    rcases mem_insert_iff.1 ha with rfl | haZ <;> rcases mem_insert_iff.1 hb with rfl | hbZ
    · exact absurd rfl hab
    · exact hfar b hbZ
    · rw [dist_comm]; exact hfar a haZ
    · exact hZS haZ hbZ hab
  have := hfar x (hmax hmem (subset_insert x Z) (mem_insert x Z))
  rw [dist_self] at this; linarith

/-- A tree of maximal `scale ^ k`-separated nets with parent assignments and local finiteness. -/
structure NetTree (X : Type*) [PseudoMetricSpace X] where
  /-- The maximal `scale ^ k`-separated net at level `k`. -/
  Z : ℤ → Set X
  /-- Points in `Z k` are at distance at least `scale ^ k`. -/
  sep : ∀ k, (Z k).Pairwise fun a b ↦ scale ^ k ≤ dist a b
  /-- Every point of `X` lies within `scale ^ k` of some point of `Z k`. -/
  cover : ∀ k x, ∃ z ∈ Z k, dist x z < scale ^ k
  /-- Parent map from level `k + 1` to level `k`. -/
  parent : ℤ → X → X
  /-- Parents of level-`(k + 1)` points lie in `Z k`. -/
  parent_mem : ∀ k {w}, w ∈ Z (k + 1) → parent k w ∈ Z k
  /-- Every level-`(k + 1)` point lies within `scale ^ k` of its parent. -/
  dist_parent_lt : ∀ k {w}, w ∈ Z (k + 1) → dist w (parent k w) < scale ^ k
  /-- A level-`k` point within `(1 / 2) * scale ^ k` is necessarily the parent. -/
  parent_eq_of_dist_lt : ∀ k {w z}, w ∈ Z (k + 1) → z ∈ Z k →
    dist w z < (1 / 2) * scale ^ k → parent k w = z
  /-- Every ball meets `Z k` in a finite set. -/
  finite_inter_ball : ∀ k x R, (Z k ∩ ball x R).Finite
  /-- Each net `Z k` is countable. -/
  countable_Z : ∀ k, (Z k).Countable

/-- Build a `NetTree` on any space of homogeneous type. -/
noncomputable def buildNetTree [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} {D : ℝ≥0} [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hD : IsDoubling μ D) : NetTree X := by
  classical
  let hnet := fun k : ℤ ↦ exists_maximal_separated (X := X) (zpow_scale_pos k)
  let Z : ℤ → Set X := fun k ↦ (hnet k).choose
  have hsep : ∀ k, (Z k).Pairwise fun a b ↦ scale ^ k ≤ dist a b :=
    fun k ↦ (hnet k).choose_spec.1
  have hcov : ∀ k x, ∃ z ∈ Z k, dist x z < scale ^ k := fun k ↦ (hnet k).choose_spec.2
  let parent : ℤ → X → X := fun k w ↦
    if h : ∃ z ∈ Z k, dist w z < (1 / 2) * scale ^ k then h.choose else (hcov k w).choose
  have hfin : ∀ k x R, (Z k ∩ ball x R).Finite := fun k x R ↦
    (hD.finite_of_le_dist_of_subset_closedBall (f := id) (zpow_scale_pos k)
      ((hsep k).mono inter_subset_left) fun _ hz ↦ ball_subset_closedBall hz.2)
  refine
    { Z := Z
      sep := hsep
      cover := hcov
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
        have hex : ∃ z' ∈ Z k, dist w z' < (1 / 2) * scale ^ k := ⟨z, hz, hlt⟩
        dsimp only [parent]; rw [dite_eq_left hex]; by_contra hne
        linarith [hsep k hex.choose_spec.1 hz hne, dist_triangle hex.choose w z,
          dist_comm hex.choose w, hex.choose_spec.2]
      finite_inter_ball := hfin
      countable_Z := fun k ↦ by
        rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
        · exact (Set.eq_empty_of_isEmpty (Z k)).symm ▸ countable_empty
        · rw [show Z k = ⋃ n : ℕ, (Z k ∩ ball x₀ n) by
            rw [← inter_iUnion, iUnion_ball_nat, inter_univ]]
          exact countable_iUnion fun n ↦ (hfin k x₀ n).countable }

end TauCeti.DyadicSystem.Construction
