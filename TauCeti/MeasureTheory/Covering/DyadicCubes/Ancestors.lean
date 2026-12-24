/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Covering.DyadicCubes.NetTree

/-!
# Ancestors in a net tree

For a net tree `T`, `T.ancestor k n w` is the `n`-step ancestor of `w` at level `k`, obtained
by applying the parent map `n` times. Ancestors determine the cube each net point belongs to at
coarser levels.

## Main results

* `TauCeti.DyadicSystem.Construction.NetTree.dist_ancestor_lt`:
  `dist w (T.ancestor k n w) < (8 / 7) * scale ^ k` for `w ∈ centers (k + n)`.
* `TauCeti.DyadicSystem.Construction.NetTree.dist_ancestor_le`: the geometric bound
  `dist w (T.ancestor k n w) ≤ (8 / 7) * (1 - scale ^ n) * scale ^ k`.
* `TauCeti.DyadicSystem.Construction.NetTree.ancestor_eq_of_dist_lt`: a point of
  `centers (k + n)` within `(1 / 3) * scale ^ k` of `z ∈ centers k` has ancestor `z`.
-/

public section

open Metric Set

namespace TauCeti.DyadicSystem.Construction.NetTree

variable {X : Type*} [PseudoMetricSpace X]

/-- `n`-step ancestor from level `k + n` to level `k`. -/
@[expose] noncomputable def ancestor (T : NetTree X) (k : ℤ) : ℕ → X → X
  | 0, x => x
  | n + 1, x => ancestor T k n (parentPt T (k + n) x)

/-- The `0`-step ancestor of `x` is `x`. -/
@[simp] theorem ancestor_zero (T : NetTree X) (k : ℤ) (x : X) : ancestor T k 0 x = x := rfl

/-- The successor step of the ancestor map: the `(n + 1)`-step ancestor is the `n`-step ancestor
of the parent. -/
theorem ancestor_succ (T : NetTree X) (k : ℤ) (n : ℕ) (x : X) :
    ancestor T k (n + 1) x = ancestor T k n (parentPt T (k + n) x) := rfl

/-- The `1`-step ancestor of `x` is its parent. -/
@[simp] theorem ancestor_one (T : NetTree X) (k : ℤ) (x : X) :
    ancestor T k 1 x = parentPt T k x := by
  rw [ancestor_succ, ancestor_zero, Nat.cast_zero, add_zero]

/-- The successor step of the ancestor map, taking the parent first: the `(n + 1)`-step ancestor
at level `k` is the parent of the `n`-step ancestor at level `k + 1`. -/
theorem ancestor_succ' (T : NetTree X) (k : ℤ) (n : ℕ) (x : X) :
    ancestor T k (n + 1) x = parentPt T k (ancestor T (k + 1) n x) := by
  induction n generalizing k x with
  | zero => simp
  | succ n ih =>
    rw [ancestor_succ, ancestor_succ T (k + 1) n x, ← ih,
      show k + ((n + 1 : ℕ) : ℤ) = (k + 1) + (n : ℕ) by omega]

/-- Ancestors of points of `centers (k + n)` lie in `centers k`. -/
theorem ancestor_mem (T : NetTree X) (k : ℤ) :
    ∀ (n : ℕ) {w : X}, w ∈ centers T (k + n) → ancestor T k n w ∈ centers T k
  | 0, _, hw => by simpa using hw
  | n + 1, w, hw => ancestor_mem T k n (parent_mem T (k + n)
      (by rwa [show (k + (n : ℕ)) + 1 = k + ((n + 1 : ℕ) : ℤ) by omega]))

/-- The `(m + n)`-step ancestor at level `k` is the `m`-step ancestor, at level `k + m`, of the
`n`-step ancestor at level `k + m`. -/
theorem ancestor_add (T : NetTree X) (k : ℤ) (m : ℕ) :
    ∀ (n : ℕ) (w : X), ancestor T k (m + n) w = ancestor T k m (ancestor T (k + m) n w)
  | 0, _ => rfl
  | n + 1, w => by
    rw [← Nat.add_assoc, ancestor_succ, ancestor_succ,
      show k + ((m + n : ℕ) : ℤ) = (k + (m : ℕ)) + (n : ℕ) by omega]
    exact ancestor_add T k m n _

/-- The `(1 + m)`-step ancestor at level `k` is the parent of the `m`-step ancestor at level
`k + 1`. -/
theorem ancestor_one_add (T : NetTree X) (k : ℤ) (m : ℕ) (w : X) :
    ancestor T k (1 + m) w = parentPt T k (ancestor T (k + 1) m w) := by
  rw [ancestor_add, ancestor_one, Nat.cast_one]

/-- Geometric distance bound along ancestor chains:
`dist w (T.ancestor k n w) ≤ (8 / 7) * (1 - scale ^ n) * scale ^ k`. -/
theorem dist_ancestor_le (T : NetTree X) (k : ℤ) :
    ∀ (n : ℕ) {w : X}, w ∈ centers T (k + n) →
      dist w (T.ancestor k n w) ≤ (8 / 7 : ℝ) * (1 - scale ^ n) * scale ^ k
  | 0, _, _ => by simp
  | n + 1, w, hw => by
    rw [show k + ((n + 1 : ℕ) : ℤ) = (k + (n : ℕ)) + 1 by omega] at hw
    have hd1 := dist_parentPt_lt T (k + n) hw
    have hd2 := dist_ancestor_le T k n (parent_mem T (k + n) hw)
    calc dist w (ancestor T k (n + 1) w)
        ≤ dist w (parentPt T (k + n) w) +
            dist (parentPt T (k + n) w) (ancestor T k n (parentPt T (k + n) w)) :=
          dist_triangle _ _ _
      _ ≤ scale ^ (k + (n : ℕ)) + (8 / 7 : ℝ) * (1 - scale ^ n) * scale ^ k := by linarith
      _ = (8 / 7 : ℝ) * (1 - scale ^ (n + 1)) * scale ^ k := by
          rw [zpow_add₀ scale_pos.ne', zpow_natCast, pow_succ]; norm_num [scale]; ring

/-- For `w ∈ centers (k + n)`, the ancestor `T.ancestor k n w` lies at distance less than
`(8 / 7) * scale ^ k` from `w`, uniformly in `n`. -/
theorem dist_ancestor_lt (T : NetTree X) (k : ℤ) (n : ℕ) {w : X}
    (hw : w ∈ centers T (k + n)) :
    dist w (T.ancestor k n w) < (8 / 7 : ℝ) * scale ^ k := by
  have hle := dist_ancestor_le T k n hw
  have hpos : 0 < scale ^ n * scale ^ k := mul_pos (pow_pos scale_pos n) (scale_zpow_pos k)
  linarith

/-- Points in `centers (k + n)` within `(1 / 3) * scale ^ k` of `z ∈ centers k` have
ancestor `z`. -/
theorem ancestor_eq_of_dist_lt (T : NetTree X) {k : ℤ} {n : ℕ} {w z : X}
    (hw : w ∈ centers T (k + n)) (hz : z ∈ centers T k)
    (hdist : dist w z < (1 / 3) * scale ^ k) :
    ancestor T k n w = z := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, add_zero, ancestor_zero] at hw ⊢
    by_contra hne
    linarith [T.pairwise_le_dist k hw hz hne, scale_zpow_pos k]
  obtain ⟨m, rfl⟩ : ∃ m, n = 1 + m := ⟨n - 1, by omega⟩
  have hw' : w ∈ centers T ((k + 1) + m) := by
    rwa [show (k + 1) + (m : ℤ) = k + ((1 + m : ℕ) : ℤ) by omega]
  have hwu := dist_ancestor_lt T (k + 1) m hw'
  rw [zpow_add_one₀ scale_pos.ne' k] at hwu
  have huz : dist (ancestor T (k + 1) m w) z < (1 / 2) * scale ^ k := by
    linarith [dist_triangle (ancestor T (k + 1) m w) w z,
      dist_comm (ancestor T (k + 1) m w) w, scale_zpow_pos k]
  rw [ancestor_one_add]
  exact parentPt_eq_of_dist_lt T k (ancestor_mem T (k + 1) m hw') hz huz

end TauCeti.DyadicSystem.Construction.NetTree
