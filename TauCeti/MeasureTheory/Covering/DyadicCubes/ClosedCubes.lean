/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Covering.DyadicCubes.Ancestors

/-!
# Preliminary closed cubes in a net tree

For a net tree `T`, `T.qbar k z` is the closure of all descendants of the level-`k` point `z`.

## Main results

* `TauCeti.DyadicSystem.Construction.NetTree.ball_subset_qbar`:
  `B(z, scale ^ k / 3) ⊆ T.qbar k z`.
* `TauCeti.DyadicSystem.Construction.NetTree.qbar_eq_biUnion_children`: `T.qbar k z` is the union
  of `T.qbar (k + 1) w` over the children `w` of `z`.
-/

public section

open Metric Set Filter

namespace TauCeti.DyadicSystem.Construction.NetTree

variable {X : Type*} [PseudoMetricSpace X] (T : NetTree X)

/-- Preliminary closed cube: closure of all descendants of `(k, z)`. -/
def qbar (k : ℤ) (z : X) : Set X :=
  closure (⋃ n : ℕ, {w ∈ T.Z (k + n) | T.anc k n w = z})

theorem qbar_subset_closedBall (k : ℤ) (z : X) :
    T.qbar k z ⊆ closedBall z ((8 / 7 : ℝ) * scale ^ k) := by
  refine closure_minimal ?_ isClosed_closedBall
  refine iUnion_subset fun n w hw ↦ ?_
  rw [mem_closedBall, ← hw.2]
  exact (T.dist_anc_lt k n hw.1).le

theorem qbar_subset_ball (k : ℤ) (z : X) : T.qbar k z ⊆ ball z (2 * scale ^ k) :=
  (T.qbar_subset_closedBall k z).trans
    (closedBall_subset_ball (by linarith [zpow_scale_pos k]))

theorem disjoint_ball_qbar {k : ℤ} {z z' : X} (hz : z ∈ T.Z k) (hz' : z' ∈ T.Z k)
    (hne : z' ≠ z) : Disjoint (ball z ((1 / 3) * scale ^ k)) (T.qbar k z') := by
  rw [Set.disjoint_left]; intro x hx hxbar
  obtain ⟨w, hw_ball, hw_desc⟩ := mem_closure_iff_nhds.1 hxbar _ (isOpen_ball.mem_nhds hx)
  obtain ⟨n, hwZ, hwanc⟩ := mem_iUnion.1 hw_desc
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, add_zero, anc] at hwZ hwanc; subst hwanc
    linarith [T.sep k hz' hz hne, mem_ball.1 hw_ball, zpow_scale_pos k]
  · exact hne (hwanc.symm.trans (T.anc_eq_of_dist_lt hn hwZ hz (mem_ball.1 hw_ball)))

theorem finite_mem_qbar (k : ℤ) (x : X) : {z ∈ T.Z k | x ∈ T.qbar k z}.Finite :=
  (T.finite_inter_ball k x (2 * scale ^ k)).subset
    fun z ⟨hzZ, hxq⟩ ↦ ⟨hzZ, by simpa [mem_ball, dist_comm] using T.qbar_subset_ball k z hxq⟩

theorem exists_mem_qbar (k : ℤ) (x : X) : ∃ z ∈ T.Z k, x ∈ T.qbar k z := by
  classical
  let w : ℕ → X := fun n ↦ (T.cover (k + n) x).choose
  have hwZ : ∀ n : ℕ, w n ∈ T.Z (k + (n : ℤ)) := fun n ↦ (T.cover (k + n) x).choose_spec.1
  have hwd : ∀ n : ℕ, dist x (w n) < scale ^ (k + (n : ℤ)) :=
    fun n ↦ (T.cover (k + n) x).choose_spec.2
  let a : ℕ → X := fun n ↦ T.anc k n (w n)
  have ha_sub : ∀ n, a n ∈ T.Z k ∩ ball x (3 * scale ^ k) := fun n ↦ by
    refine ⟨T.anc_mem k n (hwZ n), ?_⟩
    have hpow : scale ^ (k + (n : ℕ)) ≤ scale ^ k := by
      rw [zpow_add₀ scale_pos.ne', zpow_natCast]
      exact mul_le_of_le_one_right (zpow_scale_pos k).le (pow_le_one₀ scale_pos.le scale_lt_one.le)
    rw [mem_ball, dist_comm]
    linarith [hwd n, T.dist_anc_lt k n (hwZ n), dist_triangle x (w n) (a n), zpow_scale_pos k]
  have : Finite ↥(T.Z k ∩ ball x (3 * scale ^ k)) :=
    (T.finite_inter_ball k x (3 * scale ^ k)).to_subtype
  obtain ⟨z, hinf⟩ := Finite.exists_infinite_fiber
    (f := fun n : ℕ ↦ (⟨a n, ha_sub n⟩ : ↥(T.Z k ∩ ball x (3 * scale ^ k))))
  refine ⟨z.val, z.property.1, Metric.mem_closure_iff.2 fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (tendsto_zpow_scale k) ε hε
  obtain ⟨n, hn_eq, hnN⟩ :=
    ((Set.infinite_coe_iff.1 hinf).mono (t := {n : ℕ | a n = z.val})
      fun _ hn ↦ congrArg Subtype.val hn).exists_gt N
  refine ⟨w n, mem_iUnion.2 ⟨n, hwZ n, hn_eq⟩, (hwd n).trans ?_⟩
  simpa [Real.dist_eq, abs_of_pos (zpow_scale_pos _)] using hN n hnN.le

theorem ball_subset_qbar {k : ℤ} {z : X} (hz : z ∈ T.Z k) :
    ball z ((1 / 3) * scale ^ k) ⊆ T.qbar k z := by
  intro x hx
  obtain ⟨z', hz', hxq⟩ := T.exists_mem_qbar k x
  by_cases h : z' = z
  · rwa [← h]
  · exact absurd hxq (Set.disjoint_left.1 (T.disjoint_ball_qbar hz hz' h) hx)

/-- Every `z ∈ Z k` lies in the closure of the descendants of its children at level `k + 1`. -/
theorem mem_closure_children_descendants {k : ℤ} {z : X} (hz : z ∈ T.Z k) :
    z ∈ closure (⋃ w ∈ {w ∈ T.Z (k + 1) | T.parent k w = z},
      ⋃ m : ℕ, {u ∈ T.Z ((k + 1) + m) | T.anc (k + 1) m u = w}) := by
  refine Metric.mem_closure_iff.2 fun ε hε ↦ ?_
  obtain ⟨m, hm⟩ := Metric.tendsto_atTop.1 (tendsto_zpow_scale (k + 1))
    (min ε ((1 / 3) * scale ^ k)) (lt_min hε (by linarith [zpow_scale_pos k]))
  have hδm : scale ^ ((k + 1) + (m : ℕ)) < min ε ((1 / 3) * scale ^ k) := by
    have := hm m le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_pos (zpow_scale_pos _)] at this
    exact this
  obtain ⟨v, hvZ, hvd⟩ := T.cover ((k + 1) + m) z
  have hvZ' : v ∈ T.Z (k + (1 + m : ℕ)) := by
    have heq : k + ((1 + m : ℕ) : ℤ) = (k + 1) + (m : ℤ) := by omega
    rwa [heq]
  have hdist_vz : dist v z < (1 / 3) * scale ^ k := by
    rw [dist_comm]; exact hvd.trans (hδm.trans_le (min_le_right _ _))
  have hanc : T.anc k (1 + m) v = z := T.anc_eq_of_dist_lt (by omega) hvZ' hz hdist_vz
  rw [T.anc_add k 1 m v] at hanc
  simp only [anc, Nat.cast_one, Nat.cast_zero, add_zero] at hanc
  refine ⟨v, mem_biUnion ⟨T.anc_mem (k + 1) m hvZ, hanc⟩ (mem_iUnion.2 ⟨m, hvZ, rfl⟩),
    hvd.trans (hδm.trans_le (min_le_left _ _))⟩

/-- Every `qbar k z` is the finite union of its children `qbar (k + 1) w`. -/
theorem qbar_eq_biUnion_children {k : ℤ} {z : X} (hz : z ∈ T.Z k) :
    T.qbar k z = ⋃ w ∈ {w ∈ T.Z (k + 1) | T.parent k w = z}, T.qbar (k + 1) w := by
  set C : Set X := {w ∈ T.Z (k + 1) | T.parent k w = z}
  have hC_fin : C.Finite :=
    (T.finite_inter_ball (k + 1) z (scale ^ k)).subset
      fun w ⟨hwZ, hpw⟩ ↦ ⟨hwZ, by simpa [mem_ball, ← hpw] using T.dist_parent_lt k hwZ⟩
  have hcl : (⋃ w ∈ C, T.qbar (k + 1) w) =
      closure (⋃ w ∈ C, ⋃ m : ℕ, {u ∈ T.Z ((k + 1) + m) | T.anc (k + 1) m u = w}) :=
    (hC_fin.closure_biUnion
      (f := fun w ↦ ⋃ m : ℕ, {u ∈ T.Z ((k + 1) + m) | T.anc (k + 1) m u = w})).symm
  rw [hcl]
  refine subset_antisymm (closure_minimal ?_ isClosed_closure) (closure_mono ?_)
  · refine iUnion_subset fun n u hu ↦ ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Nat.cast_zero, add_zero, anc] at hu
      exact hu.2 ▸ T.mem_closure_children_descendants hz
    · obtain ⟨m, rfl⟩ : ∃ m, n = 1 + m := ⟨n - 1, by omega⟩
      have huZ : u ∈ T.Z ((k + 1) + m) := by
        rw [show (k + 1) + (m : ℤ) = k + ((1 + m : ℕ) : ℤ) by omega]; exact hu.1
      have hanc : T.parent k (T.anc (k + 1) m u) = z := by
        simpa [anc, T.anc_add k 1 m u] using hu.2
      exact subset_closure (mem_biUnion ⟨T.anc_mem (k + 1) m huZ, hanc⟩
        (mem_iUnion.2 ⟨m, huZ, rfl⟩))
  · refine iUnion₂_subset fun w hw ↦ iUnion_subset fun m u hu ↦ mem_iUnion.2 ⟨1 + m, ?_, ?_⟩
    · rw [show k + ((1 + m : ℕ) : ℤ) = (k + 1) + (m : ℤ) by omega]; exact hu.1
    · simpa [anc, T.anc_add k 1 m u, hu.2] using hw.2

end TauCeti.DyadicSystem.Construction.NetTree
