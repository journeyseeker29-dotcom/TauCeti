/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.FDeriv.Cofactor
public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Basic
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Analysis.Calculus.FDeriv.Pi.Lp
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Distribution.TestFunction.Divergence

/-!
# The cofactor rows of a Jacobian matrix as solenoidal `L^{n/(n-1)}` fields

By Laplace expansion (`TauCeti.det_fderiv_eq_inner_fderivCofactorRow_gradient`) the Jacobian
determinant of `u : ℝⁿ → ℝⁿ` is the inner product of the `i`-th cofactor row
`TauCeti.fderivCofactorRow u i` with the gradient of the `i`-th component of `u`. This file proves
the two properties of the cofactor row which put this product into the setting of the div–curl
lemma: it is divergence free in the sense of distributions, and it is as integrable as the
`(n - 1)`-st power of `fderiv ℝ u`.

## Main results

* `ContDiffOn.isSolenoidalOn_fderivCofactorRow`: the cofactor rows of a map that is `C²` on an open
  set are solenoidal there.
* `TauCeti.eLpNorm_fderivCofactorRow_le`:
  `‖fderivCofactorRow u i‖_{q/(n-1)} ≤ ‖fderiv ℝ u‖_q ^ (n - 1)`, for every map `u`.

## References

* R. Coifman, P.-L. Lions, Y. Meyer and S. Semmes, *Compensated compactness and Hardy spaces*,
  J. Math. Pures Appl. (9) 72 (1993), 247–286.
-/

public section

open MeasureTheory Matrix TopologicalSpace TauCeti
open scoped ENNReal Gradient

variable {n : ℕ}

/-- **The Piola identity in the sense of distributions.** If `u : ℝⁿ → ℝⁿ` is `C²` on an open set
`Ω`, then each of its cofactor rows is a solenoidal field on `Ω`, for every additive Haar
measure. -/
theorem ContDiffOn.isSolenoidalOn_fderivCofactorRow {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [μ.IsAddHaarMeasure] {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hu : ContDiffOn ℝ 2 u Ω)
    (i : Fin n) : IsSolenoidalOn μ Ω (fderivCofactorRow u i) := by
  have hdu : ContDiffOn ℝ 1 (fderiv ℝ u) Ω := hu.fderiv_of_isOpen Ω.isOpen (by norm_num)
  have hσ : ContDiffOn ℝ 1 (fderivCofactorRow u i) Ω := by
    refine contDiffOn_euclidean.2 fun j ↦ ?_
    simp only [fderivCofactorRow_apply]
    refine ContDiffOn.matrix_adjugate (fun k l ↦ ?_) j i
    simp only [Matrix.of_apply, derivMatrix_apply]
    exact contDiffOn_euclidean.1 (hdu.clm_apply contDiffOn_const) k
  refine hσ.isSolenoidalOn_iff.2 fun x hx ↦ ?_
  have hx' := Ω.isOpen.mem_nhds hx
  rw [trace_fderiv_eq_sum_fderiv_apply_single ((hσ.contDiffAt hx').differentiableAt one_ne_zero)]
  exact sum_fderiv_fderivCofactorRow_eq_zero
    ((Ω.isOpen.eventually_mem hx).mono fun y hy ↦
      (hu.contDiffAt (Ω.isOpen.mem_nhds hy)).differentiableAt two_ne_zero)
    ((hdu.contDiffAt hx').differentiableAt one_ne_zero) i

namespace TauCeti

/-- For every map `u : ℝⁿ → ℝⁿ`, the operator norm of `fderiv ℝ u x` bounds the cofactor rows by
its `(n - 1)`-st power. -/
private theorem norm_fderivCofactorRow_le
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) : ‖fderivCofactorRow u i x‖ ≤ ‖fderiv ℝ u x‖ ^ (n - 1) := by
  have hrow (k : Fin n) : ‖WithLp.toLp 2 (Matrix.of (derivMatrix u x) k)‖ ≤ ‖fderiv ℝ u x‖ := by
    by_cases hx : DifferentiableAt ℝ u x
    · convert norm_gradient_piLp_apply_le_norm_fderiv hx k using 2
      ext j
      simp [gradient_apply_eq_fderiv_apply_single, hx.fderiv_piLp_apply, derivMatrix_apply]
    · have h : Matrix.of (derivMatrix u x) k = 0 := by
        ext j; simp [derivMatrix_apply, fderiv_zero_of_not_differentiableAt hx]
      simp [h]
  have hcol : fderivCofactorRow u i x = (Matrix.of (derivMatrix u x)).adjugate.designCol i := by
    ext j; simp
  rw [hcol]
  calc ‖(Matrix.of (derivMatrix u x)).adjugate.designCol i‖
      ≤ ∏ k ∈ Finset.univ.erase i, ‖WithLp.toLp 2 (Matrix.of (derivMatrix u x) k)‖ :=
        Matrix.norm_designCol_adjugate_le _ i
    _ ≤ ∏ _k ∈ Finset.univ.erase i, ‖fderiv ℝ u x‖ :=
        Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦ hrow k
    _ = ‖fderiv ℝ u x‖ ^ (n - 1) := by simp

/-- **Integrability of the cofactor rows.** For every map `u : ℝⁿ → ℝⁿ`, every measure and every
exponent `q`, `‖fderivCofactorRow u i‖_{q/(n-1)} ≤ ‖fderiv ℝ u‖_q ^ (n - 1)`. For `q = n` the
exponent on the left is `n / (n - 1)`, the one conjugate to `n`; in dimension `n = 1` it is `∞`
unless `q = 0`. -/
theorem eLpNorm_fderivCofactorRow_le (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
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
  have hle := norm_fderivCofactorRow_le u i
  rcases Nat.eq_zero_or_pos (n - 1) with h | h
  · rcases eq_or_ne q 0 with rfl | hq
    · simp [eLpNorm_exponent_zero hσ]
    · rw [h, Nat.cast_zero, ENNReal.div_zero hq, eLpNorm_exponent_top hσ, pow_zero]
      simpa using eLpNormEssSup_le_of_ae_bound (μ := μ) (C := 1)
        (.of_forall fun x ↦ by simpa [h] using hle x)
  · calc eLpNorm (fderivCofactorRow u i) (q / (n - 1 : ℕ)) μ
        ≤ eLpNorm (fun x ↦ ‖fderiv ℝ u x‖ ^ ((n - 1 : ℕ) : ℝ)) (q / (n - 1 : ℕ)) μ :=
          eLpNorm_mono_real hσ fun x ↦ by simpa only [Real.rpow_natCast] using hle x
      _ = eLpNorm (fderiv ℝ u) q μ ^ (n - 1) := by
          rw [eLpNorm_norm_rpow _ hdu (by exact_mod_cast h), ENNReal.ofReal_natCast,
            ENNReal.div_mul_cancel (by exact_mod_cast h.ne') (ENNReal.natCast_ne_top _),
            ENNReal.rpow_natCast]

end TauCeti
