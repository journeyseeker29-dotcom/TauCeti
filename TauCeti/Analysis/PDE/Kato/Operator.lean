/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ClosedForm.Accretive
public import TauCeti.Analysis.PDE.Ellipticity.Complex
public import TauCeti.Analysis.PDE.Kato.Form
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint
import TauCeti.Analysis.Normed.Operator.Resolvent.LowerBound

/-!
# The operator `-div A∇` with complex coefficients
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace Matrix
open scoped ENNReal InnerProductSpace

namespace TauCeti.PDE

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure (EuclideanSpace ℝ ι)}
  [μ.IsAddHaarMeasure] {Ω : Opens (EuclideanSpace ℝ ι)} {A : EuclideanSpace ℝ ι → Matrix ι ι ℂ}
  {lam Lam : ℝ}

/-- The operator `L = -div A∇` in `L²(Ω; ℂ)` -/
abbrev katoOperator (hA : MemLp (fun x => toEuclideanCLM (𝕜 := ℂ) (A x)) ∞ (μ.restrict Ω)) :
    Lp ℂ 2 (μ.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (μ.restrict Ω) :=
  ComplexW12.value.closedFormOperator ComplexW12.value_injective ComplexW12.denseRange_value
    (katoForm hA)

namespace IsUniformlyEllipticComplex

private theorem re_katoForm_nonneg (hA : IsUniformlyEllipticComplex (μ.restrict Ω) A lam Lam)
    (u : ComplexW12 μ Ω) : 0 ≤ RCLike.re (katoForm hA.memLp_top_toEuclideanCLM u u) :=
  (mul_nonneg hA.pos.le (sq_nonneg _)).trans
    (mul_norm_gradient_sq_le_re_katoForm _ hA.accretive u)

/-- Gårding's inequality -/
private theorem mul_norm_sq_le_re_katoForm_add
    (hA : IsUniformlyEllipticComplex (μ.restrict Ω) A lam Lam) (u : ComplexW12 μ Ω) :
    lam * ‖u‖ ^ 2 ≤ RCLike.re (katoForm hA.memLp_top_toEuclideanCLM u u) +
      lam * ‖ComplexW12.value u‖ ^ 2 := by
  rw [ComplexW12.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, mul_add, add_comm]
  gcongr
  exact mul_norm_gradient_sq_le_re_katoForm _ hA.accretive u

private theorem isUnit_scalarShiftedForm_katoForm
    (hA : IsUniformlyEllipticComplex (μ.restrict Ω) A lam Lam) {z : ℂ} (hz : 0 < RCLike.re z) :
    IsUnit (InnerProductSpace.continuousLinearMapOfBilin (ContinuousLinearMap.scalarShiftedForm
      ComplexW12.value (katoForm (Ω := Ω) hA.memLp_top_toEuclideanCLM) z)) :=
  ContinuousLinearMap.isUnit_continuousLinearMapOfBilin_scalarShiftedForm_of_neg_lt_re _ (γ := 0)
    hA.pos hA.mul_norm_sq_le_re_katoForm_add (by simpa only [zero_mul] using hA.re_katoForm_nonneg)
    (by rwa [neg_zero])

/-- maximal accretive -/
theorem isMaximalAccretive_katoOperator
    (hA : IsUniformlyEllipticComplex (μ.restrict Ω) A lam Lam) :
    (katoOperator (Ω := Ω) hA.memLp_top_toEuclideanCLM).IsMaximalAccretive :=
  ContinuousLinearMap.isMaximalAccretive_closedFormOperator _ _ _ _ hA.re_katoForm_nonneg hA.pos
    hA.mul_norm_sq_le_re_katoForm_add

/-- adjoint -/
theorem adjoint_katoOperator (hA : IsUniformlyEllipticComplex (μ.restrict Ω) A lam Lam) :
    (katoOperator (Ω := Ω) hA.memLp_top_toEuclideanCLM).adjoint =
      katoOperator hA.conjTranspose.memLp_top_toEuclideanCLM :=
  ContinuousLinearMap.adjoint_closedFormOperator _ _ _ _ _ (katoForm_conjTranspose _ _)
    (hA.isUnit_scalarShiftedForm_katoForm (z := 1) (by simp))

/-- sector -/
theorem div_mul_norm_inner_katoOperator_le_re
    (hA : IsUniformlyEllipticComplex (μ.restrict Ω) A lam Lam)
    (x : (katoOperator (Ω := Ω) hA.memLp_top_toEuclideanCLM).domain) :
    lam / Lam * ‖⟪katoOperator _ x, (x : Lp ℂ 2 (μ.restrict Ω))⟫_ℂ‖ ≤
      (⟪katoOperator _ x, (x : Lp ℂ 2 (μ.restrict Ω))⟫_ℂ).re := by
  obtain ⟨u, hu, -⟩ := (ContinuousLinearMap.mem_domain_closedFormOperator_iff _ _ _ _).1 x.property
  rw [← hu, ContinuousLinearMap.inner_closedFormOperator _ _ _ _ hu u]
  calc lam / Lam * ‖katoForm hA.memLp_top_toEuclideanCLM u u‖
    _ ≤ lam / Lam * (Lam * ‖ComplexW12.gradient u‖ * ‖ComplexW12.gradient u‖) :=
      mul_le_mul_of_nonneg_left (norm_katoForm_apply_le _ hA.ae_norm_toEuclideanCLM_le u u)
        (div_nonneg hA.pos.le hA.upper_pos.le)
    _ = lam * ‖ComplexW12.gradient u‖ ^ 2 := by
      rw [mul_assoc Lam, ← mul_assoc (lam / Lam), div_mul_cancel₀ _ hA.upper_pos.ne', ← sq]
    _ ≤ _ := mul_norm_gradient_sq_le_re_katoForm _ hA.accretive u

/-- resolvent set -/
theorem neg_mem_continuousResolventSet_katoOperator
    (hA : IsUniformlyEllipticComplex (μ.restrict Ω) A lam Lam) {z : ℂ} (hz : 0 < z.re) :
    -z ∈ (katoOperator (Ω := Ω) hA.memLp_top_toEuclideanCLM).continuousResolventSet :=
  ContinuousLinearMap.neg_mem_continuousResolventSet_closedFormOperator _ _ _ _
    (hA.isUnit_scalarShiftedForm_katoForm hz)

/-- resolvent bound -/
theorem norm_resolvent_katoOperator_neg_ofReal_le
    (hA : IsUniformlyEllipticComplex (μ.restrict Ω) A lam Lam) {s : ℝ} (hs : 0 < s) :
    ‖(katoOperator (Ω := Ω) hA.memLp_top_toEuclideanCLM).resolvent (-(s : ℂ))‖ ≤ s⁻¹ := by
  refine (LinearPMap.isResolventAt_resolvent
    (hA.neg_mem_continuousResolventSet_katoOperator (by simpa using hs))).norm_le_inv hs
    fun x => ?_
  simpa using LinearPMap.sub_mul_norm_le_norm_smul_sub (γ := 0)
    (by simpa only [zero_mul] using hA.isMaximalAccretive_katoOperator.re_inner_nonneg) (-s) x

end IsUniformlyEllipticComplex

end TauCeti.PDE
