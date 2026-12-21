/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.CalderonZygmund.T1.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Compactly supported radial dyadic wavelets for the `T(1)` theorem

On a finite-dimensional real inner product space `V` of dimension `n = Module.finrank ℝ V`,
we construct a smooth compactly supported radial bump and its associated mean-zero dyadic
wavelet `ψ = φ₁ - 2⁻ⁿ φ₁(· / 2)`:

* `TauCeti.normalizedRadialBump`: `φ₁ ∈ 𝓢(V, ℂ)` with `∫ φ₁ = 1`,
  `tsupport φ₁ ⊆ closedBall 0 (1 / 2)`, and `φ₁ (-x) = φ₁ x`.
* `TauCeti.dyadicWavelet`: `ψ ∈ 𝓢(V, ℂ)` with `∫ ψ = 0`, `tsupport ψ ⊆ closedBall 0 1`, and
  `ψ (-x) = ψ x`.

## References

* G. David and J.-L. Journé, *A boundedness criterion for generalized Calderón–Zygmund operators*,
  Ann. of Math. **120** (1984), 371–397.
* E. M. Stein, *Harmonic Analysis*, Chapter VII, §3.
-/

public section

open MeasureTheory Metric Set SchwartzMap
open scoped ENNReal NNReal

namespace TauCeti

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The base smooth radial bump on `V` equal to `1` on `closedBall 0 (1 / 4)` and
supported in `closedBall 0 (1 / 2)`. -/
private noncomputable def t1BaseBump : ContDiffBump (0 : V) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- A smooth compactly supported radial bump `φ₁ ∈ 𝓢(V, ℂ)` with `∫ φ₁ = 1` and
`tsupport φ₁ ⊆ closedBall 0 (1 / 2)`. -/
noncomputable def normalizedRadialBump : 𝓢(V, ℂ) :=
  (((t1BaseBump V).hasCompactSupport_normed (μ := volume)).comp_left
    Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (t1BaseBump V).contDiff_normed)

variable {V}

/-- `normalizedRadialBump V` is even. -/
@[simp]
theorem normalizedRadialBump_neg (x : V) :
    normalizedRadialBump V (-x) = normalizedRadialBump V x := by
  have h : ∀ z : V, normalizedRadialBump V z = ((t1BaseBump V).normed volume z : ℂ) := fun _ ↦ rfl
  simp only [h, (t1BaseBump V).normed_neg]

/-- `normalizedRadialBump V` has support contained in `closedBall 0 (1 / 2)`. -/
theorem tsupport_normalizedRadialBump_subset :
    tsupport (normalizedRadialBump V) ⊆ closedBall (0 : V) (1 / 2) :=
  (tsupport_comp_subset Complex.ofReal_zero _).trans ((t1BaseBump V).tsupport_normed_eq).subset

/-- `normalizedRadialBump V` has compact support. -/
theorem hasCompactSupport_normalizedRadialBump : HasCompactSupport (normalizedRadialBump V) :=
  ((t1BaseBump V).hasCompactSupport_normed (μ := volume)).comp_left Complex.ofReal_zero

/-- `normalizedRadialBump V` has integral `1`. -/
theorem integral_normalizedRadialBump : ∫ x : V, normalizedRadialBump V x = 1 := by
  have happly : ∀ x : V, normalizedRadialBump V x = ((t1BaseBump V).normed volume x : ℂ) :=
    fun _ ↦ rfl
  have h := Complex.ofRealCLM.integral_comp_comm ((t1BaseBump V).integrable_normed (μ := volume))
  simpa only [happly, Complex.ofRealCLM_apply, (t1BaseBump V).integral_normed,
    Complex.ofReal_one] using h

variable (V) in
/-- The smooth compactly supported radial dyadic wavelet
`ψ(x) = φ₁(x) - 2⁻ⁿ φ₁(2⁻¹ • x)` in `𝓢(V, ℂ)`. -/
noncomputable def dyadicWavelet : 𝓢(V, ℂ) :=
  let f : V → ℂ := fun x ↦
    normalizedRadialBump V x -
      (((2 : ℝ) ^ (-(Module.finrank ℝ V : ℤ)) : ℝ) : ℂ) *
        normalizedRadialBump V ((2 : ℝ)⁻¹ • x)
  have hcomp_half : HasCompactSupport (fun x : V ↦ normalizedRadialBump V ((2 : ℝ)⁻¹ • x)) :=
    hasCompactSupport_normalizedRadialBump.comp_homeomorph
      (Homeomorph.smulOfNeZero (2 : ℝ)⁻¹ (by norm_num))
  have hc : HasCompactSupport f := hasCompactSupport_normalizedRadialBump.sub hcomp_half.mul_left
  have hcd : ContDiff ℝ (⊤ : ℕ∞) f :=
    (normalizedRadialBump V).smooth ⊤ |>.sub
      (contDiff_const.mul (((normalizedRadialBump V).smooth ⊤).comp
        (contDiff_const.smul contDiff_id)))
  hc.toSchwartzMap hcd

/-- Evaluating `dyadicWavelet V`. -/
theorem dyadicWavelet_apply (x : V) :
    dyadicWavelet V x = normalizedRadialBump V x -
      (((2 : ℝ) ^ (-(Module.finrank ℝ V : ℤ)) : ℝ) : ℂ) *
        normalizedRadialBump V ((2 : ℝ)⁻¹ • x) :=
  (rfl)

/-- `dyadicWavelet V` is even. -/
@[simp]
theorem dyadicWavelet_neg (x : V) : dyadicWavelet V (-x) = dyadicWavelet V x := by
  simp only [dyadicWavelet_apply, normalizedRadialBump_neg, smul_neg]

/-- `dyadicWavelet V` has topological support contained in `closedBall 0 1`. -/
theorem tsupport_dyadicWavelet_subset_closedBall :
    tsupport (dyadicWavelet V) ⊆ closedBall (0 : V) 1 := by
  refine closure_minimal (fun x hx ↦ ?_) isClosed_closedBall
  by_contra hnot
  rw [mem_closedBall, dist_zero_right, not_le] at hnot
  have h1 : normalizedRadialBump V x = 0 := by
    by_contra hne
    have hm := tsupport_normalizedRadialBump_subset (subset_tsupport _ hne)
    rw [mem_closedBall, dist_zero_right] at hm; linarith
  have h2 : normalizedRadialBump V ((2 : ℝ)⁻¹ • x) = 0 := by
    by_contra hne
    have hm := tsupport_normalizedRadialBump_subset (subset_tsupport _ hne)
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num)] at hm
    linarith
  exact hx (by simp [dyadicWavelet_apply, h1, h2])

/-- `dyadicWavelet V` has compact support. -/
theorem hasCompactSupport_dyadicWavelet : HasCompactSupport (dyadicWavelet V) :=
  (isCompact_closedBall (0 : V) 1).of_isClosed_subset (isClosed_tsupport _)
    tsupport_dyadicWavelet_subset_closedBall

/-- `dyadicWavelet V` has integral `0`. -/
theorem integral_dyadicWavelet : ∫ x : V, dyadicWavelet V x = 0 := by
  have hcomp : HasCompactSupport (fun x : V ↦ normalizedRadialBump V ((2 : ℝ)⁻¹ • x)) :=
    hasCompactSupport_normalizedRadialBump.comp_homeomorph
      (Homeomorph.smulOfNeZero (2 : ℝ)⁻¹ (by norm_num))
  have hhalf_int : Integrable (fun x : V ↦
      (((2 : ℝ) ^ (-(Module.finrank ℝ V : ℤ)) : ℝ) : ℂ) *
        normalizedRadialBump V ((2 : ℝ)⁻¹ • x)) volume :=
    (((normalizedRadialBump V).continuous.comp
      (continuous_const.smul continuous_id)).integrable_of_hasCompactSupport hcomp).const_mul _
  simp_rw [dyadicWavelet_apply]
  rw [integral_sub (normalizedRadialBump V).integrable hhalf_int, integral_const_mul,
    Measure.integral_comp_smul_of_nonneg volume (normalizedRadialBump V) (2 : ℝ)⁻¹
      (hR := by norm_num), integral_normalizedRadialBump]
  simp only [Complex.real_smul, mul_one, zpow_neg, zpow_natCast, inv_pow, inv_inv]
  norm_cast; field_simp; ring

end TauCeti
