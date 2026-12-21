/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Zorn
import Mathlib.Order.Preorder.PairwiseChain

/-!
# Existence of dyadic systems: maximal separated nets

Foundational ingredients for constructing dyadic systems on spaces of homogeneous type in the
sense of Christ (1990) and Hytönen–Kairema (2012): the fixed scale parameter `scale = 1 / 8`
and the existence, via Zorn's lemma, of maximal `r`-separated subsets of a pseudometric space.

## Main results

* `TauCeti.DyadicSystem.Construction.exists_maximal_separated`: every pseudometric space has an
  `r`-separated subset `Z` (for `r > 0`) such that every point lies within distance `< r`
  of `Z`.
* `TauCeti.DyadicSystem.Construction.tendsto_zpow_scale`: `scale ^ (k + n) → 0` as `n → ∞`.

## References

* M. Christ, *A `T(b)` theorem with remarks on analytic capacity and the Cauchy integral*,
  Colloq. Math. 60/61 (1990), 601–628, Theorem 11.
* T. Hytönen and A. Kairema, *Systems of dyadic cubes in a doubling metric space*,
  Colloq. Math. 126 (2012), 1–33, Theorem 2.2.
-/

@[expose] public section

namespace TauCeti

open Metric Set Filter

namespace DyadicSystem.Construction

variable {X : Type*} [PseudoMetricSpace X]

/-- Fixed scale parameter `1 / 8`. -/
noncomputable abbrev scale : ℝ := 1 / 8

lemma scale_pos : (0 : ℝ) < scale := by norm_num
lemma scale_lt_one : scale < (1 : ℝ) := by norm_num
lemma zpow_scale_pos (k : ℤ) : (0 : ℝ) < scale ^ k := zpow_pos scale_pos k

lemma tendsto_zpow_scale (k : ℤ) :
    Tendsto (fun n : ℕ ↦ scale ^ (k + (n : ℕ))) atTop (nhds 0) := by
  have h0 : Tendsto (fun n : ℕ ↦ scale ^ k * scale ^ n) atTop (nhds (scale ^ k * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one scale_pos.le scale_lt_one).const_mul _
  simpa only [mul_zero, ← zpow_natCast, ← zpow_add₀ scale_pos.ne'] using h0

/-- Zorn's lemma produces a maximal `r`-separated subset of any pseudometric space for `r > 0`. -/
lemma exists_maximal_separated {r : ℝ} (hr : 0 < r) :
    ∃ Z : Set X, (Z.Pairwise fun a b ↦ r ≤ dist a b) ∧ ∀ x : X, ∃ z ∈ Z, dist x z < r := by
  let S : Set (Set X) := {s | s.Pairwise fun a b ↦ r ≤ dist a b}
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hch
    exact ⟨⋃₀ c, hch.pairwise_sUnion.2 hc, fun s hs ↦ subset_sUnion_of_mem hs⟩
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


end DyadicSystem.Construction

end TauCeti
