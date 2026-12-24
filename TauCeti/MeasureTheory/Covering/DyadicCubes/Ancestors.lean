/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Covering.DyadicCubes.NetTree

/-!
# Ancestors in a net tree

For a net tree `T`, `T.anc k n w` is the `n`-step ancestor of `w` at level `k`.

## Main results

* `TauCeti.DyadicSystem.Construction.NetTree.dist_anc_lt`:
  `dist w (T.anc k n w) < (8 / 7) scale ^ k`.
-/

public section

open Metric Set Filter

namespace TauCeti.DyadicSystem.Construction

variable {X : Type*} [PseudoMetricSpace X]

theorem tendsto_zpow_scale (k : ℤ) :
    Tendsto (fun n : ℕ ↦ scale ^ (k + (n : ℕ))) atTop (nhds 0) := by
  have h0 : Tendsto (fun n : ℕ ↦ scale ^ k * scale ^ n) atTop (nhds (scale ^ k * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one scale_pos.le scale_lt_one).const_mul _
  simpa only [mul_zero, ← zpow_natCast, ← zpow_add₀ scale_pos.ne'] using h0

namespace NetTree


/-- `n`-step ancestor from level `k + n` to level `k`. -/
def anc (T : NetTree X) (k : ℤ) : ℕ → X → X
  | 0, x => x
  | n + 1, x => anc T k n (parent T (k + n) x)

@[simp] theorem anc_zero (T : NetTree X) (k : ℤ) (x : X) : anc T k 0 x = x := by
  with_unfolding_all rfl

theorem anc_one (T : NetTree X) (k : ℤ) (x : X) : anc T k 1 x = parent T k x := by
  have h : anc T k 1 x = parent T (k + ((0 : ℕ) : ℤ)) x := by with_unfolding_all rfl
  rw [h, Nat.cast_zero, add_zero]

theorem anc_mem (T : NetTree X) (k : ℤ) :
    ∀ (n : ℕ) {w : X}, w ∈ Z T (k + n) → anc T k n w ∈ Z T k
  | 0, _, hw => by simpa [anc] using hw
  | n + 1, w, hw => anc_mem T k n (parent_mem T (k + n)
      (by rwa [show (k + (n : ℕ)) + 1 = k + ((n + 1 : ℕ) : ℤ) by omega]))

theorem anc_add (T : NetTree X) (k : ℤ) (m : ℕ) :
    ∀ (n : ℕ) (w : X), anc T k (m + n) w = anc T k m (anc T (k + m) n w)
  | 0, _ => rfl
  | n + 1, w => by
    rw [← Nat.add_assoc, anc, anc,
      show k + ((m + n : ℕ) : ℤ) = (k + (m : ℕ)) + (n : ℕ) by omega]
    exact anc_add T k m n _

/-- Geometric distance bound along ancestor chains:
`dist w (T.anc k n w) ≤ (8 / 7) * (1 - scale ^ n) * scale ^ k`. -/
theorem dist_anc_le (T : NetTree X) (k : ℤ) :
    ∀ (n : ℕ) {w : X}, w ∈ Z T (k + n) →
      dist w (T.anc k n w) ≤ (8 / 7 : ℝ) * (1 - scale ^ n) * scale ^ k
  | 0, _, _ => by simp [anc]
  | n + 1, w, hw => by
    rw [show k + ((n + 1 : ℕ) : ℤ) = (k + (n : ℕ)) + 1 by omega] at hw
    have hd1 := dist_parent_lt T (k + n) hw
    have hd2 := dist_anc_le T k n (parent_mem T (k + n) hw)
    calc dist w (anc T k (n + 1) w)
        ≤ dist w (parent T (k + n) w) +
            dist (parent T (k + n) w) (anc T k n (parent T (k + n) w)) := dist_triangle _ _ _
      _ ≤ scale ^ (k + (n : ℕ)) + (8 / 7 : ℝ) * (1 - scale ^ n) * scale ^ k := by linarith
      _ = (8 / 7 : ℝ) * (1 - scale ^ (n + 1)) * scale ^ k := by
          rw [zpow_add₀ scale_pos.ne', zpow_natCast, pow_succ]; norm_num [scale]; ring

theorem dist_anc_lt (T : NetTree X) (k : ℤ) (n : ℕ) {w : X} (hw : w ∈ Z T (k + n)) :
    dist w (T.anc k n w) < (8 / 7 : ℝ) * scale ^ k := by
  have hle := dist_anc_le T k n hw
  have hpos : 0 < scale ^ n * scale ^ k := mul_pos (pow_pos scale_pos n) (zpow_scale_pos k)
  linarith

/-- Points in `Z (k + n)` (`n ≥ 1`) within `(1 / 3) * scale ^ k` of `z ∈ Z k` have
ancestor `z`. -/
theorem anc_eq_of_dist_lt (T : NetTree X) {k : ℤ} {n : ℕ} (hn : 1 ≤ n) {w z : X}
    (hw : w ∈ Z T (k + n)) (hz : z ∈ Z T k) (hdist : dist w z < (1 / 3) * scale ^ k) :
    anc T k n w = z := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 1 + m := ⟨n - 1, by omega⟩
  rw [anc_add T k 1 m w]
  have hw' : w ∈ Z T ((k + 1) + m) := by
    rwa [show (k + 1) + (m : ℤ) = k + ((1 + m : ℕ) : ℤ) by omega]
  have hwu := dist_anc_lt T (k + 1) m hw'
  rw [zpow_add_one₀ scale_pos.ne' k] at hwu
  have huz : dist (anc T (k + 1) m w) z < (1 / 2) * scale ^ k := by
    linarith [dist_triangle (anc T (k + 1) m w) w z,
      dist_comm (anc T (k + 1) m w) w, zpow_scale_pos k]
  simpa [anc] using parent_eq_of_dist_lt T k (anc_mem T (k + 1) m hw') hz huz

end NetTree

end TauCeti.DyadicSystem.Construction
