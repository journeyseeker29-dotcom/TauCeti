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
by applying the parent map `n` times. In the construction of a dyadic system the cube of
`z ∈ centers k` is built from the net points at finer levels whose ancestor at level `k` is `z`; the
bounds here give the outer and the inner ball of that cube.

The parent map moves a point of level `k + 1` by at most `δ ^ k`, so an ancestor lies within the sum
of a geometric series. The bounds are proved for the scale `δ = 1 / 8`, for which this sum is small
enough to keep the ancestors of nearby points together.

## Main results

* `TauCeti.DyadicSystem.Construction.NetTree.ancestor`: the ancestor map.
* `TauCeti.DyadicSystem.Construction.NetTree.dist_ancestor_lt`:
  `dist w (T.ancestor k n w) < (8 / 7) * scale ^ k`.
* `TauCeti.DyadicSystem.Construction.NetTree.dist_ancestor_le`: the geometric bound
  `dist w (T.ancestor k n w) ≤ (8 / 7) * (1 - scale ^ n) * scale ^ k`.
* `TauCeti.DyadicSystem.Construction.NetTree.ancestor_eq_of_dist_lt`: a point of
  `centers (k + n)` within `(1 / 3) * scale ^ k` of `z ∈ centers k` has ancestor `z`.

## References

* M. Christ, *A `T(b)` theorem with remarks on analytic capacity and the Cauchy integral*,
  Colloq. Math. 60/61 (1990), 601–628, Theorem 11.
* T. Hytönen and A. Kairema, *Systems of dyadic cubes in a doubling metric space*,
  Colloq. Math. 126 (2012), 1–33, Theorem 2.2.
-/

public section

open Filter Metric Set

namespace TauCeti.DyadicSystem.Construction

/-- The scale `1 / 8` of the nets from which the dyadic cubes are built. -/
noncomputable abbrev scale : ℝ := 1 / 8

/-- The scale is positive. -/
theorem scale_pos : (0 : ℝ) < scale := by norm_num

/-- The scale is less than `1`. -/
theorem scale_lt_one : scale < (1 : ℝ) := by norm_num

/-- Every integer power of the scale is positive. -/
theorem scale_zpow_pos (k : ℤ) : (0 : ℝ) < scale ^ k := zpow_pos scale_pos k

/-- `scale ^ (k + n) → 0` as `n → ∞`. -/
theorem tendsto_scale_zpow_add (k : ℤ) :
    Tendsto (fun n : ℕ ↦ scale ^ (k + (n : ℤ))) atTop (nhds 0) := by
  have h0 : Tendsto (fun n : ℕ ↦ scale ^ k * scale ^ n) atTop (nhds (scale ^ k * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one scale_pos.le scale_lt_one).const_mul _
  simpa only [mul_zero, ← zpow_natCast, ← zpow_add₀ scale_pos.ne'] using h0

namespace NetTree

variable {X : Type*} [PseudoMetricSpace X] {δ : ℝ}

/-- `n`-step ancestor from level `k + n` to level `k`. -/
noncomputable def ancestor (T : NetTree X δ) (k : ℤ) : ℕ → X → X
  | 0, x => x
  | n + 1, x => ancestor T k n (parentPt T (k + n) x)

/-- The `0`-step ancestor of `x` is `x`. -/
@[simp] theorem ancestor_zero (T : NetTree X δ) (k : ℤ) (x : X) : ancestor T k 0 x = x := (rfl)

/-- The successor step of the ancestor map: the `(n + 1)`-step ancestor is the `n`-step ancestor
of the parent. -/
theorem ancestor_succ (T : NetTree X δ) (k : ℤ) (n : ℕ) (x : X) :
    ancestor T k (n + 1) x = ancestor T k n (parentPt T (k + n) x) := (rfl)

/-- The `1`-step ancestor of `x` is its parent. -/
@[simp] theorem ancestor_one (T : NetTree X δ) (k : ℤ) (x : X) :
    ancestor T k 1 x = parentPt T k x := by
  rw [ancestor_succ, ancestor_zero, Nat.cast_zero, add_zero]

/-- The `(m + n)`-step ancestor at level `k` is the `m`-step ancestor at level `k` of the
`n`-step ancestor at level `k + m`. -/
theorem ancestor_add (T : NetTree X δ) (k : ℤ) (m : ℕ) :
    ∀ (n : ℕ) (w : X), ancestor T k (m + n) w = ancestor T k m (ancestor T (k + m) n w)
  | 0, _ => rfl
  | n + 1, w => by
    rw [← Nat.add_assoc, ancestor_succ, ancestor_succ,
      show k + ((m + n : ℕ) : ℤ) = (k + (m : ℕ)) + (n : ℕ) by omega]
    exact ancestor_add T k m n _

/-- The successor step of the ancestor map, taking the parent first: the `(n + 1)`-step ancestor
at level `k` is the parent of the `n`-step ancestor at level `k + 1`. -/
theorem ancestor_succ' (T : NetTree X δ) (k : ℤ) (n : ℕ) (x : X) :
    ancestor T k (n + 1) x = parentPt T k (ancestor T (k + 1) n x) := by
  rw [Nat.add_comm, ancestor_add, ancestor_one, Nat.cast_one]

/-- Ancestors of points of `centers (k + n)` lie in `centers k`. -/
theorem ancestor_mem (T : NetTree X δ) (k : ℤ) :
    ∀ (n : ℕ) {w : X}, w ∈ centers T (k + n) → ancestor T k n w ∈ centers T k
  | 0, _, hw => by simpa using hw
  | n + 1, w, hw => ancestor_mem T k n (parentPt_mem T (k + n)
      (by rwa [show (k + (n : ℕ)) + 1 = k + ((n + 1 : ℕ) : ℤ) by omega]))

/-- Geometric distance bound along ancestor chains:
`dist w (T.ancestor k n w) ≤ (8 / 7) * (1 - scale ^ n) * scale ^ k`. -/
theorem dist_ancestor_le (T : NetTree X scale) (k : ℤ) :
    ∀ (n : ℕ) (w : X),
      dist w (T.ancestor k n w) ≤ (8 / 7 : ℝ) * (1 - scale ^ n) * scale ^ k
  | 0, _ => by simp
  | n + 1, w => by
    have hd1 := dist_parentPt_lt T (k + n) w
    have hd2 := dist_ancestor_le T k n (parentPt T (k + n) w)
    calc dist w (ancestor T k (n + 1) w)
        ≤ dist w (parentPt T (k + n) w) +
            dist (parentPt T (k + n) w) (ancestor T k n (parentPt T (k + n) w)) :=
          dist_triangle _ _ _
      _ ≤ scale ^ (k + (n : ℕ)) + (8 / 7 : ℝ) * (1 - scale ^ n) * scale ^ k := by linarith
      _ = (8 / 7 : ℝ) * (1 - scale ^ (n + 1)) * scale ^ k := by
          rw [zpow_add₀ scale_pos.ne', zpow_natCast, pow_succ]; norm_num [scale]; ring

/-- The ancestor `T.ancestor k n w` lies at distance less than `(8 / 7) * scale ^ k` from `w`,
uniformly in `n`. -/
theorem dist_ancestor_lt (T : NetTree X scale) (k : ℤ) (n : ℕ) (w : X) :
    dist w (T.ancestor k n w) < (8 / 7 : ℝ) * scale ^ k := by
  have hle := dist_ancestor_le T k n w
  have hpos : 0 < scale ^ n * scale ^ k := mul_pos (pow_pos scale_pos n) (scale_zpow_pos k)
  linarith

/-- Points in `centers (k + n)` within `(1 / 3) * scale ^ k` of `z ∈ centers k` have
ancestor `z`. -/
theorem ancestor_eq_of_dist_lt (T : NetTree X scale) {k : ℤ} {n : ℕ} {w z : X}
    (hw : w ∈ centers T (k + n)) (hz : z ∈ centers T k)
    (hdist : dist w z < (1 / 3) * scale ^ k) :
    ancestor T k n w = z := by
  rcases n with _ | m
  · simp only [Nat.cast_zero, add_zero, ancestor_zero] at hw ⊢
    by_contra hne
    linarith [T.pairwise_le_dist k hw hz hne, scale_zpow_pos k]
  have hwu := dist_ancestor_lt T (k + 1) m w
  have hs : scale ^ (k + 1) = scale ^ k / 8 := by
    rw [zpow_add_one₀ scale_pos.ne', div_eq_mul_one_div]
  rw [hs] at hwu
  have huz : dist (ancestor T (k + 1) m w) z < (1 / 2) * scale ^ k := by
    linarith [dist_triangle (ancestor T (k + 1) m w) w z,
      dist_comm (ancestor T (k + 1) m w) w, scale_zpow_pos k]
  rw [show k + ((m + 1 : ℕ) : ℤ) = k + 1 + (m : ℤ) by omega] at hw
  rw [ancestor_succ']
  exact parentPt_eq_of_dist_lt T k (ancestor_mem T (k + 1) m hw) hz huz

end NetTree

end TauCeti.DyadicSystem.Construction
