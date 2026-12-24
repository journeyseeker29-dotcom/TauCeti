/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompensatedCompactness.Jacobian
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Topology.Instances.Matrix

/-! # Use test (throwaway) -/

public section

open MeasureTheory Matrix TopologicalSpace TauCeti
open scoped ENNReal Gradient ContDiff

variable {n : ℕ}

namespace TauCeti

/-- **Integrability of the cofactor rows.** For every map `u : ℝⁿ → ℝⁿ`, every measure and every
exponent `q`, `‖fderivCofactorRow u i‖_{q/(n-1)} ≤ ‖fderiv ℝ u‖_q ^ (n - 1)`. For `q = n` the
exponent on the left is `n / (n - 1)`, the one conjugate to `n`; in dimension `n = 1` it is `∞`
unless `q = 0`. -/
theorem useTest_eLpNorm_fderivCofactorRow_le (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (i : Fin n) (q : ℝ≥0∞) (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    eLpNorm (fderivCofactorRow u i) (q / (n - 1 : ℕ)) μ ≤ eLpNorm (fderiv ℝ u) q μ ^ (n - 1) := by
  have hdu : AEStronglyMeasurable (fderiv ℝ u) μ := (measurable_fderiv ℝ u).aestronglyMeasurable
  have hσ : AEStronglyMeasurable (fderivCofactorRow u i) μ := by
    have hcont : Continuous fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) ↦
        WithLp.toLp 2 fun j ↦
          (Matrix.of fun k l ↦ L (EuclideanSpace.single l 1) k).adjugate j i := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
      exact (Continuous.matrix_adjugate (by fun_prop)).matrix_elem j i
    have hmat (x) : Matrix.of (derivMatrix u x) =
        Matrix.of fun k l ↦ fderiv ℝ u x (EuclideanSpace.single l 1) k := by
      ext k l; simp [derivMatrix_apply]
    refine (hcont.comp_aestronglyMeasurable hdu).congr (.of_forall fun x ↦ ?_)
    ext j
    rw [fderivCofactorRow_apply, hmat]
  rcases Nat.eq_zero_or_pos (n - 1) with h | h
  · rcases eq_or_ne q 0 with rfl | hq
    · simp [eLpNorm_exponent_zero hσ]
    · rw [h, Nat.cast_zero, ENNReal.div_zero hq, eLpNorm_exponent_top hσ, pow_zero]
      simpa using eLpNormEssSup_le_of_ae_bound (μ := μ) (C := 1)
        (.of_forall fun x ↦ by simpa [h] using norm_fderivCofactorRow_le_pow u i x)
  · calc eLpNorm (fderivCofactorRow u i) (q / (n - 1 : ℕ)) μ
        ≤ eLpNorm (fun x ↦ ‖fderiv ℝ u x‖ ^ ((n - 1 : ℕ) : ℝ)) (q / (n - 1 : ℕ)) μ :=
          eLpNorm_mono_real hσ fun x ↦ by
            simpa only [Real.rpow_natCast] using norm_fderivCofactorRow_le_pow u i x
      _ = eLpNorm (fderiv ℝ u) q μ ^ (n - 1) := by
          rw [eLpNorm_norm_rpow _ hdu (by exact_mod_cast h), ENNReal.ofReal_natCast,
            ENNReal.div_mul_cancel (by exact_mod_cast h.ne') (ENNReal.natCast_ne_top _),
            ENNReal.rpow_natCast]

/-- The planar case of the product bound. -/
theorem useTest_two (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : ‖fderivCofactorRow u 0 x‖ ≤ ‖∇ (fun y ↦ u y 1) x‖ := by
  have h : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  simpa [h] using norm_fderivCofactorRow_le u 0 x

/-- The solenoidal field of a smooth map on the whole space. -/
theorem useTest_smooth {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu : ContDiff ℝ ∞ u) (i : Fin n) : IsSolenoidalOn volume ⊤ (fderivCofactorRow u i) :=
  (hu.of_le (by exact_mod_cast le_top)).contDiffOn.isSolenoidalOn_fderivCofactorRow i

end TauCeti
