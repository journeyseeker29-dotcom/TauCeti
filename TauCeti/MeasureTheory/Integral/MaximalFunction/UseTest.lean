/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.MaximalFunction.Poisson

/-! # Use test -/

public section

open MeasureTheory Metric Set TauCeti TauCeti.Carleson
open scoped ENNReal

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- the radial case has constant one -/
theorem use_radial (f : EuclideanSpace ℝ (Fin n) → F) (x : EuclideanSpace ℝ (Fin n)) {t : ℝ}
    (ht : 0 ≤ t) :
    ‖∫ z, euclideanPoissonKernel t (x - z) • f z‖ₑ ≤ maximalFunction volume f x := by
  simpa using eNorm_integral_euclideanPoissonKernel_smul_le f (x := x) (y := x) (α := 0) ht
    (by simp)

/-- the nontangential maximal function of the Poisson integral is bounded on `Lᵖ` -/
theorem use_Lp {f : EuclideanSpace ℝ (Fin n) → F} (hf : AEMeasurable (fun x => ‖f x‖ₑ) volume)
    {p : ℝ} (hp : 1 < p) :
    ∫⁻ x, (⨆ q ∈ coneAt 1 x, ‖∫ z, euclideanPoissonKernel q.2 (q.1 - z) • f z‖ₑ) ^ p ≤
      ((2 : ℝ≥0∞) ^ (n + 1)) ^ p * (maximalFunctionConst n p * ∫⁻ x, ‖f x‖ₑ ^ p) := by
  have hp0 : 0 ≤ p := by linarith
  calc ∫⁻ x, (⨆ q ∈ coneAt 1 x, ‖∫ z, euclideanPoissonKernel q.2 (q.1 - z) • f z‖ₑ) ^ p
      ≤ ∫⁻ x, ((2 : ℝ≥0∞) ^ (n + 1)) ^ p * maximalFunction volume f x ^ p := by
        refine lintegral_mono fun x => ?_
        rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0]
        refine ENNReal.rpow_le_rpow ?_ hp0
        simpa [one_add_one_eq_two] using
          iSup_coneAt_eNorm_integral_euclideanPoissonKernel_smul_le f zero_le_one x
    _ ≤ _ := by
        rw [lintegral_const_mul' _ _ (by finiteness)]
        gcongr
        simpa using lintegral_rpow_maximalFunction_le volume hf hp
