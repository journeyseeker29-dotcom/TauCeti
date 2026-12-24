/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompensatedCompactness.Jacobian
import TauCeti.Analysis.Calculus.Gradient

/-! # Use test (throwaway) -/

public section

open MeasureTheory Metric TauCeti
open scoped ENNReal NNReal Gradient

#check @TauCeti.measurable_fderivCofactorRow
#check @TauCeti.eLpNorm_fderivCofactorRow_le
#check @MeasureTheory.Measure.exists_forall_lintegral_smoothMaximalFunction_det_fderiv_le

/-- Integrability of the maximal function of the Jacobian. -/
theorem useTest_lt_top {n : ℕ} (hn : 2 ≤ n)
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hu : ContDiff ℝ 2 u)
    (hDu : eLpNorm (fderiv ℝ u) n volume ≠ ∞) {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hc : tsupport φ ⊆ ball 0 1) {M : ℝ} (hM : ∀ y, ‖∇ φ y‖ ≤ M) :
    ∫⁻ x, smoothMaximalFunction volume φ (fun y ↦ (fderiv ℝ u y).det) x < ∞ := by
  obtain ⟨C, hC⟩ :=
    (volume : Measure (EuclideanSpace ℝ (Fin n)))
      |>.exists_forall_lintegral_smoothMaximalFunction_det_fderiv_le hn
  exact (hC hu hφ hc hM).trans_lt (by finiteness [hDu])

/-- The planar case, with the exponent `2` (the datum of Wente's inequality). -/
theorem useTest_planar : ∃ C : ℝ≥0, ∀ ⦃u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)⦄
    ⦃φ : EuclideanSpace ℝ (Fin 2) → ℝ⦄ ⦃M : ℝ⦄, ContDiff ℝ 2 u → ContDiff ℝ 1 φ →
      tsupport φ ⊆ ball 0 1 → (∀ y, ‖∇ φ y‖ ≤ M) →
        ∫⁻ x, smoothMaximalFunction volume φ (fun y ↦ (fderiv ℝ u y).det) x ≤
          C * ENNReal.ofReal M * eLpNorm (fderiv ℝ u) 2 volume ^ 2 := by
  simpa using (volume : Measure (EuclideanSpace ℝ (Fin 2)))
    |>.exists_forall_lintegral_smoothMaximalFunction_det_fderiv_le le_rfl

/-- The cofactor rows lie in the conjugate space. -/
theorem useTest_memLp {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu : MemLp (fderiv ℝ u) n μ) (i : Fin n) :
    MemLp (fderivCofactorRow u i) (n / (n - 1 : ℕ)) μ := by
  have hn : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Fin.pos i).ne'
  rw [memLp_iff_eLpNorm_of_ne_zero (ENNReal.div_ne_zero.2 ⟨hn, ENNReal.natCast_ne_top _⟩)]
  exact (eLpNorm_fderivCofactorRow_le u i n μ).trans_lt (ENNReal.pow_lt_top hu.eLpNorm_lt_top)

example {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    Measurable fun x ↦ ‖fderivCofactorRow u i x‖ := by fun_prop
