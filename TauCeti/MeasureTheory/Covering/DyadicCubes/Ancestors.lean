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

* `TauCeti.DyadicSystem.Construction.NetTree.dist_anc_lt`: `dist w (T.anc k n w) < (8 / 7) scale ^ k`.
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

variable (T : NetTree X)

/-- `n`-step ancestor from level `k + n` to level `k`. -/
def anc (k : ℤ) : ℕ → X → X
  | 0, x => x
  | n + 1, x => T.anc k n (T.parent (k + n) x)

theorem anc_mem (k : ℤ) : ∀ (n : ℕ) {w : X}, w ∈ T.Z (k + n) → T.anc k n w ∈ T.Z k
  | 0, _, hw => by simpa [anc] using hw
  | n + 1, w, hw => T.anc_mem k n (T.parent_mem (k + n)
      (by rwa [show (k + (n : ℕ)) + 1 = k + ((n + 1 : ℕ) : ℤ) by omega]))

theorem anc_add (k : ℤ) (m : ℕ) :
    ∀ (n : ℕ) (w : X), T.anc k (m + n) w = T.anc k m (T.anc (k + m) n w)
  | 0, _ => rfl
  | n + 1, w => by
    rw [← Nat.add_assoc, anc, anc,
      show k + ((m + n : ℕ) : ℤ) = (k + (m : ℕ)) + (n : ℕ) by omega]
    exact T.anc_add k m n _

/-- Geometric distance bound along ancestor chains:
`dist w (T.anc k n w) ≤ (8 / 7) * (1 - scale ^ n) * scale ^ k`. -/
theorem dist_anc_le (k : ℤ) :
    ∀ (n : ℕ) {w : X}, w ∈ T.Z (k + n) →
      dist w (T.anc k n w) ≤ (8 / 7 : ℝ) * (1 - scale ^ n) * scale ^ k
  | 0, _, _ => by simp [anc]
  | n + 1, w, hw => by
    rw [show k + ((n + 1 : ℕ) : ℤ) = (k + (n : ℕ)) + 1 by omega] at hw
    have hd1 := T.dist_parent_lt (k + n) hw
    have hd2 := T.dist_anc_le k n (T.parent_mem (k + n) hw)
    calc dist w (T.anc k (n + 1) w)
        ≤ dist w (T.parent (k + n) w) +
            dist (T.parent (k + n) w) (T.anc k n (T.parent (k + n) w)) := dist_triangle _ _ _
      _ ≤ scale ^ (k + (n : ℕ)) + (8 / 7 : ℝ) * (1 - scale ^ n) * scale ^ k := by linarith
      _ = (8 / 7 : ℝ) * (1 - scale ^ (n + 1)) * scale ^ k := by
          rw [zpow_add₀ scale_pos.ne', zpow_natCast, pow_succ]; norm_num [scale]; ring

theorem dist_anc_lt (k : ℤ) (n : ℕ) {w : X} (hw : w ∈ T.Z (k + n)) :
    dist w (T.anc k n w) < (8 / 7 : ℝ) * scale ^ k := by
  have hle := T.dist_anc_le k n hw
  have hpos : 0 < scale ^ n * scale ^ k := mul_pos (pow_pos scale_pos n) (zpow_scale_pos k)
  linarith

/-- Points in `Z (k + n)` (`n ≥ 1`) within `(1 / 3) * scale ^ k` of `z ∈ Z k` have
ancestor `z`. -/
theorem anc_eq_of_dist_lt {k : ℤ} {n : ℕ} (hn : 1 ≤ n) {w z : X}
    (hw : w ∈ T.Z (k + n)) (hz : z ∈ T.Z k) (hdist : dist w z < (1 / 3) * scale ^ k) :
    T.anc k n w = z := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 1 + m := ⟨n - 1, by omega⟩
  rw [T.anc_add k 1 m w]
  have hw' : w ∈ T.Z ((k + 1) + m) := by
    rwa [show (k + 1) + (m : ℤ) = k + ((1 + m : ℕ) : ℤ) by omega]
  have hwu := T.dist_anc_lt (k + 1) m hw'
  rw [zpow_add_one₀ scale_pos.ne' k] at hwu
  have huz : dist (T.anc (k + 1) m w) z < (1 / 2) * scale ^ k := by
    linarith [dist_triangle (T.anc (k + 1) m w) w z,
      dist_comm (T.anc (k + 1) m w) w, zpow_scale_pos k]
  simpa [anc] using T.parent_eq_of_dist_lt k (T.anc_mem (k + 1) m hw') hz huz

end NetTree

end TauCeti.DyadicSystem.Construction
