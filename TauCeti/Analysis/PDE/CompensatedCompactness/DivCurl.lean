/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Leibniz
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Foundational estimates for the Coifman–Lions–Meyer–Semmes div–curl lemma

Dilated-profile support and gradient estimates and the integration-by-parts bound against a
globally solenoidal vector field underlying the Coifman–Lions–Meyer–Semmes (1993) div–curl lemma
(J. Math. Pures Appl. (9) 72 (1993), 247–286).
-/

public section

namespace TauCeti

open _root_.MeasureTheory Metric Module Set
open scoped ENNReal Gradient RealInnerProductSpace

/-- Rescaling a profile with `tsupport φ ⊆ ball 0 1` by `y ↦ c * φ (t⁻¹ • (x - y))` places its
topological support inside `ball x t`. -/
theorem tsupport_const_mul_dilate_subset {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} (hsupp : tsupport φ ⊆ ball 0 1) (c : ℝ) (x : E) {t : ℝ} (ht : 0 < t) :
    tsupport (fun y => c * φ (t⁻¹ • (x - y))) ⊆ ball x t := by
  have hpre : tsupport (fun y => c * φ (t⁻¹ • (x - y))) ⊆
      (fun y : E => t⁻¹ • (x - y)) ⁻¹' tsupport φ :=
    (tsupport_mul_subset_right (f := fun _ : E => c) (g := fun y => φ (t⁻¹ • (x - y)))).trans
      (tsupport_comp_subset_preimage φ
        (continuous_const.smul (continuous_const.sub continuous_id)))
  intro y hy
  have hmem := hsupp (hpre hy)
  rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht.le),
    inv_mul_lt_iff₀ ht, mul_one] at hmem
  rwa [mem_ball, dist_comm, dist_eq_norm]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Pointwise gradient bound for the `L¹`-normalized dilated profile
`z ↦ t ^ (-n) * φ (t⁻¹ • (x - z))`. -/
theorem norm_gradient_dilate_profile_le {φ : E → ℝ} (x : E) {t : ℝ} (ht : 0 < t) (y : E) :
    ‖∇ (fun z => t ^ (-(finrank ℝ E : ℝ)) * φ (t⁻¹ • (x - z))) y‖ ≤
      t ^ (-((finrank ℝ E : ℝ) + 1)) * ‖∇ φ (t⁻¹ • (x - y))‖ := by
  by_cases hφ : DifferentiableAt ℝ φ (t⁻¹ • (x - y))
  · rw [norm_gradient_eq_norm_fderiv, norm_gradient_eq_norm_fderiv]
    have h1 : HasFDerivAt (fun z : E => t⁻¹ • (x - z)) ((-t⁻¹) • ContinuousLinearMap.id ℝ E) y := by
      have hsub : HasFDerivAt (fun z : E => x - z) (-ContinuousLinearMap.id ℝ E) y := by
        simpa using (hasFDerivAt_const x y).fun_sub (hasFDerivAt_id y)
      simpa [Pi.smul_def, neg_smul, smul_neg] using hsub.const_smul t⁻¹
    have hfd : HasFDerivAt (fun z => t ^ (-(finrank ℝ E : ℝ)) * φ (t⁻¹ • (x - z)))
        (t ^ (-(finrank ℝ E : ℝ)) • ((fderiv ℝ φ (t⁻¹ • (x - y))).comp
          ((-t⁻¹) • ContinuousLinearMap.id ℝ E))) y := (hφ.hasFDerivAt.comp y h1).const_mul _
    rw [hfd.fderiv, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
    have hid : ‖(-t⁻¹) • ContinuousLinearMap.id ℝ E‖ ≤ t⁻¹ := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.2 ht)]
      exact mul_le_of_le_one_right (inv_nonneg.2 ht.le) ContinuousLinearMap.norm_id_le
    calc t ^ (-(finrank ℝ E : ℝ)) *
            ‖(fderiv ℝ φ (t⁻¹ • (x - y))).comp ((-t⁻¹) • ContinuousLinearMap.id ℝ E)‖
        ≤ t ^ (-(finrank ℝ E : ℝ)) * (‖fderiv ℝ φ (t⁻¹ • (x - y))‖ * t⁻¹) := by
          gcongr; exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr)
      _ = t ^ (-((finrank ℝ E : ℝ) + 1)) * ‖fderiv ℝ φ (t⁻¹ • (x - y))‖ := by
          rw [← Real.rpow_neg_one, mul_left_comm, ← Real.rpow_add ht, mul_comm]; ring_nf
  · have hnd : ¬ DifferentiableAt ℝ
        (fun z => t ^ (-(finrank ℝ E : ℝ)) * φ (t⁻¹ • (x - z))) y := fun hd => hφ <| by
      have hy : x - t • (t⁻¹ • (x - y)) = y := by simp [smul_smul, ht.ne']
      refine (((hy ▸ hd).comp (t⁻¹ • (x - y))
        ((differentiableAt_const x).sub (differentiableAt_id.const_smul t))).const_mul
        (t ^ (finrank ℝ E : ℝ))).congr_of_eventuallyEq (.of_forall fun w => ?_)
      simp [smul_smul, ht.ne']
    rw [norm_gradient_eq_norm_fderiv, fderiv_zero_of_not_differentiableAt hnd, norm_zero]
    exact mul_nonneg (Real.rpow_nonneg ht.le _) (norm_nonneg _)

/-- Integration by parts for a globally solenoidal vector field `V` paired with a `C¹` potential
`π` and a `C¹` compactly supported test function `ψ`, subtracting any constant `c : ℝ`. -/
theorem integral_mul_inner_gradient_eq_neg_of_isSolenoidalOn [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) {V : E → E} (hVdiv : IsSolenoidalOn μ ⊤ V) {π ψ : E → ℝ}
    (hπ : ContDiff ℝ 1 π) (hψ : ContDiff ℝ 1 ψ) (hψ_cs : HasCompactSupport ψ) (c : ℝ) :
    ∫ y, ψ y * ⟪V y, ∇ π y⟫ ∂μ = -∫ y, (π y - c) * ⟪V y, ∇ ψ y⟫ ∂μ := by
  have hVdiv' := isSolenoidalOn_iff_hasWeakDivergenceOn.1 hVdiv
  have hVloc : LocallyIntegrable V μ := locallyIntegrableOn_univ.1 hVdiv'.locallyIntegrableOn
  have hdiv0 : ∫ y, ⟪V y, ∇ (fun z => ψ z * (π z - c)) y⟫ ∂μ = 0 := by
    simpa only [Pi.zero_apply, mul_zero, integral_zero, neg_zero] using
      hVdiv'.integral_inner_gradient_eq_neg_integral_mul_of_contDiff
        (hψ.mul (hπ.sub contDiff_const)) hψ_cs.mul_right (subset_univ _)
  have hsplit : (fun y => ⟪V y, ∇ (fun z => ψ z * (π z - c)) y⟫) =
      fun y => ⟪V y, ψ y • ∇ π y⟫ + ⟪V y, (π y - c) • ∇ ψ y⟫ := funext fun y => by
    have h1 := gradient_fun_mul (g := fun z => π z - c) (hψ.differentiable one_ne_zero y)
      ((hπ.differentiable one_ne_zero y).sub (differentiableAt_const c))
    rw [show ∇ (fun z => π z - c) y = ∇ π y by
      simpa only [sub_eq_add_neg] using gradient_add_const (-c) (f := π) (x := y)] at h1
    simp only [h1, inner_add_right, starRingEnd_apply, star_trivial]
  have hint1 : Integrable (fun y => ⟪V y, ψ y • ∇ π y⟫) μ :=
    hVloc.integrable_inner_right_of_hasCompactSupport (𝕜 := ℝ)
      (hψ.continuous.smul (hπ.continuous_gradient one_ne_zero)) hψ_cs.smul_right
  have hint2 : Integrable (fun y => ⟪V y, (π y - c) • ∇ ψ y⟫) μ :=
    hVloc.integrable_inner_right_of_hasCompactSupport (𝕜 := ℝ)
      ((hπ.continuous.sub continuous_const).smul (hψ.continuous_gradient one_ne_zero))
      hψ_cs.gradient.smul_left
  rw [hsplit, integral_add hint1 hint2] at hdiv0
  simp only [inner_smul_right] at hdiv0; linarith

/-- Ball-integral estimate obtained by integrating a dilated `C¹` profile against `⟪V, ∇ π⟫` by
parts for a globally solenoidal vector field `V` and subtracting any constant `c : ℝ`. -/
theorem eNorm_integral_dilate_inner_gradient_le [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    {V : E → E} (hVdiv : IsSolenoidalOn μ ⊤ V) {π : E → ℝ} (hπ : ContDiff ℝ 1 π)
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hsupp : tsupport φ ⊆ ball 0 1)
    {M : ℝ} (hM : ∀ y, ‖∇ φ y‖ ≤ M) (x : E) {t : ℝ} (ht : 0 < t) (c : ℝ) :
    ‖∫ y, (t ^ (-(finrank ℝ E : ℝ)) * φ (t⁻¹ • (x - y))) • ⟪V y, ∇ π y⟫ ∂μ‖ₑ ≤
      ENNReal.ofReal (t ^ (-((finrank ℝ E : ℝ) + 1)) * M) *
        ∫⁻ y in ball x t, ‖V y‖ₑ * ‖π y - c‖ₑ ∂μ := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set φt : E → ℝ := fun y => t ^ (-(finrank ℝ E : ℝ)) * φ (t⁻¹ • (x - y))
  have hφt_cd : ContDiff ℝ 1 φt :=
    contDiff_const.mul (hφ.comp (contDiff_const.smul (contDiff_const.sub contDiff_id)))
  have hφt_supp : tsupport φt ⊆ ball x t := tsupport_const_mul_dilate_subset hsupp _ x ht
  have hφt_cs : HasCompactSupport φt := (isCompact_closedBall x t).of_isClosed_subset
    (isClosed_tsupport φt) (hφt_supp.trans ball_subset_closedBall)
  have hset_eq : ∫ y, (π y - c) * ⟪V y, ∇ φt y⟫ ∂μ =
      ∫ y in ball x t, (π y - c) * ⟪V y, ∇ φt y⟫ ∂μ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      rw [gradient_of_notMem_tsupport (fun h => hy (hφt_supp h)), inner_zero_right, mul_zero]).symm
  simp_rw [smul_eq_mul]
  rw [integral_mul_inner_gradient_eq_neg_of_isSolenoidalOn μ hVdiv hπ hφt_cd hφt_cs c,
    eNorm_neg, hset_eq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y => ?_)
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
    ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg ht.le _) hM0), norm_mul, Real.norm_eq_abs]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ‖π y - c‖ * |⟪V y, ∇ φt y⟫|
      ≤ ‖π y - c‖ * (‖V y‖ * (t ^ (-((finrank ℝ E : ℝ) + 1)) * M)) := by
        gcongr
        exact (abs_real_inner_le_norm _ _).trans
          (by gcongr; exact (norm_gradient_dilate_profile_le x ht y).trans (by gcongr; exact hM _))
    _ = t ^ (-((finrank ℝ E : ℝ) + 1)) * M * (‖V y‖ * ‖π y - c‖) := by ring

end TauCeti
