/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Carleson.Poisson

/-! # Use test -/

public section

open MeasureTheory Metric Set TauCeti TauCeti.Carleson
open scoped ENNReal NNReal

variable {n : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin n) × ℝ)}

/-- quotient form of the norm bound -/
theorem use_quotient {p : ℝ≥0} {C : ℝ≥0∞} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hc : c₀ = ∫ w in ball (0 : EuclideanSpace ℝ (Fin n)) 1, euclideanPoissonKernel 1 w)
    (h : ∀ (x : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r →
      ∫⁻ q, ‖∫ z in ball x r, euclideanPoissonKernel q.2 (q.1 - z)‖ₑ ^ (p : ℝ) ∂ν ≤
        C * volume (ball x r)) :
    ν.carlesonNorm volume ≤ 2 ^ n * C / ENNReal.ofReal c₀ ^ (p : ℝ) := by
  have := Measure.ofReal_rpow_mul_carlesonNorm_le_of_forall_ball h
  rw [← hc, mul_comm] at this
  exact (ENNReal.le_div_iff_mul_le
    (Or.inl (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hc₀) ENNReal.ofReal_ne_top).ne')
    (Or.inl (ENNReal.rpow_ne_top_of_nonneg p.coe_nonneg ENNReal.ofReal_ne_top))).2 this

/-- a measure that is not a Carleson measure fails the `L²` test -/
theorem use_fail (hν : ¬ ν.IsCarlesonMeasure volume) (C : ℝ≥0) :
    ∃ f : EuclideanSpace ℝ (Fin n) → ℝ, MemLp f 2 volume ∧
      C * ∫⁻ z, ‖f z‖ₑ ^ (2 : ℝ) <
        ∫⁻ q, ‖∫ z, euclideanPoissonKernel q.2 (q.1 - z) * f z‖ₑ ^ (2 : ℝ) ∂ν := by
  by_contra! h
  exact hν (Measure.isCarlesonMeasure_of_forall_memLp_lintegral_poisson_le (p := 2) two_ne_zero
    ENNReal.coe_ne_top fun f hf => by simpa using h f (by simpa using hf))

/-- the kernel lemma at height `t` over the ball of radius `t` -/
theorem use_kernel {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin n)) :
    ∫ z in ball x t, euclideanPoissonKernel t (x - z) =
      ∫ w in ball (0 : EuclideanSpace ℝ (Fin n)) 1, euclideanPoissonKernel 1 w := by
  simpa using setIntegral_ball_euclideanPoissonKernel_sub ht x 1
