/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ClosedForm.Accretive
public import TauCeti.Analysis.PDE.Ellipticity.Complex
public import TauCeti.Analysis.PDE.Kato.Form

/-!
# The operator `-div A∇` with complex coefficients

Let `Ω ⊆ ℝ^ι` be open, `μ` an additive Haar measure and `A` a field of complex matrices, essentially
bounded on `Ω`. This file defines the operator `L = -div A∇` in `L²(Ω; ℂ)` as the operator of the
form `J(u, v) = ∫_Ω ⟪A ∇u, ∇v⟫` (`TauCeti.PDE.katoForm`) on `W^{1,2}(Ω; ℂ)`: a function `u` is in its
domain if `u ∈ W^{1,2}(Ω; ℂ)` and `J(u, v) = ⟪L u, v⟫` for some `L u ∈ L²(Ω; ℂ)` and all
`v ∈ W^{1,2}(Ω; ℂ)`. No symmetry of `A` is assumed. If `Ω` is not the whole space, this is the
operator with Neumann boundary conditions.

## Main declarations

* `TauCeti.PDE.katoOperator`: the operator, an instance of
  `ContinuousLinearMap.closedFormOperator`, whose lemmas apply to it.
* `TauCeti.PDE.IsUniformlyEllipticComplex.isMaximalAccretive_katoOperator`: if `A` is uniformly
  elliptic on `Ω`, then `L` is maximal accretive.
* `TauCeti.PDE.IsUniformlyEllipticComplex.adjoint_katoOperator`: if `A` is uniformly elliptic on
  `Ω`, then the adjoint of `L` is the operator of the conjugate transpose field `Aᴴ`.
* `TauCeti.PDE.IsUniformlyEllipticComplex.div_mul_norm_inner_katoOperator_le_re`: if `A` is
  uniformly elliptic on `Ω` with constants `λ ≤ Λ`, then the numerical range of `L` lies in the
  sector of half-angle `arccos (λ / Λ) < π / 2`.

## References

* P. Auscher, S. Hofmann, M. Lacey, A. McIntosh, Ph. Tchamitchian, *The solution of the Kato square
  root problem for second order elliptic operators on `ℝⁿ`*, Ann. of Math. (2) 156 (2002), 633–654.
* T. Kato, *Perturbation Theory for Linear Operators*, Springer (1995), Chapter VI.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace Matrix
open scoped ENNReal InnerProductSpace

namespace TauCeti.PDE

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure (EuclideanSpace ℝ ι)}
  [μ.IsAddHaarMeasure] {Ω : Opens (EuclideanSpace ℝ ι)} {A : EuclideanSpace ℝ ι → Matrix ι ι ℂ}
  {lam Lam : ℝ}

/-- The operator `L = -div A∇` in `L²(Ω; ℂ)` of a field `A` of complex matrices that is essentially
bounded on `Ω`: the operator of the form `TauCeti.PDE.katoForm` on `W^{1,2}(Ω; ℂ)`. -/
abbrev katoOperator (hA : MemLp (fun x => toEuclideanCLM (𝕜 := ℂ) (A x)) ∞ (μ.restrict Ω)) :
    Lp ℂ 2 (μ.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (μ.restrict Ω) :=
  ComplexW12.value.closedFormOperator ComplexW12.value_injective ComplexW12.denseRange_value
    (katoForm hA)

namespace IsUniformlyEllipticComplex

private theorem re_katoForm_nonneg (hA : IsUniformlyEllipticComplex (μ.restrict Ω) A lam Lam)
    (u : ComplexW12 μ Ω) : 0 ≤ RCLike.re (katoForm hA.memLp_top_toEuclideanCLM u u) :=
  (mul_nonneg hA.pos.le (sq_nonneg _)).trans
    (mul_norm_gradient_sq_le_re_katoForm _ hA.accretive u)

/-- Gårding's inequality `λ ‖u‖²_{W^{1,2}} ≤ Re J(u, u) + λ ‖u‖²_{L²}`. -/
private theorem mul_norm_sq_le_re_katoForm_add
    (hA : IsUniformlyEllipticComplex (μ.restrict Ω) A lam Lam) (u : ComplexW12 μ Ω) :
    lam * ‖u‖ ^ 2 ≤ RCLike.re (katoForm hA.memLp_top_toEuclideanCLM u u) +
      lam * ‖ComplexW12.value u‖ ^ 2 := by
  rw [ComplexW12.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, mul_add, add_comm]
  gcongr
  exact mul_norm_gradient_sq_le_re_katoForm _ hA.accretive u

/-- If `A` is uniformly elliptic on `Ω`, then the operator `-div A∇` in `L²(Ω; ℂ)` is maximal
accretive. -/
theorem isMaximalAccretive_katoOperator
    (hA : IsUniformlyEllipticComplex (μ.restrict Ω) A lam Lam) :
    (katoOperator (Ω := Ω) hA.memLp_top_toEuclideanCLM).IsMaximalAccretive :=
  ContinuousLinearMap.isMaximalAccretive_closedFormOperator _ _ _ _ hA.re_katoForm_nonneg hA.pos
    hA.mul_norm_sq_le_re_katoForm_add

/-- If `A` is uniformly elliptic on `Ω`, then the adjoint of the operator `-div A∇` in `L²(Ω; ℂ)` is
the operator `-div Aᴴ∇` of the conjugate transpose field. -/
theorem adjoint_katoOperator (hA : IsUniformlyEllipticComplex (μ.restrict Ω) A lam Lam) :
    (katoOperator (Ω := Ω) hA.memLp_top_toEuclideanCLM).adjoint =
      katoOperator hA.conjTranspose.memLp_top_toEuclideanCLM :=
  ContinuousLinearMap.adjoint_closedFormOperator _ _ _ _ _ (katoForm_conjTranspose _ _)
    (ContinuousLinearMap.isUnit_continuousLinearMapOfBilin_scalarShiftedForm_of_neg_lt_re _ (z := 1)
      (γ := 0) hA.pos hA.mul_norm_sq_le_re_katoForm_add
      (by simpa only [zero_mul] using hA.re_katoForm_nonneg) (by simp))

/-- If `A` is uniformly elliptic on `Ω` with constants `λ ≤ Λ`, then the numerical range of the
operator `L = -div A∇` in `L²(Ω; ℂ)` lies in the sector of half-angle `arccos (λ / Λ)`:
`(λ / Λ) ‖⟪L x, x⟫‖ ≤ Re ⟪L x, x⟫` for every `x` in the domain of `L`. -/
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

end IsUniformlyEllipticComplex

end TauCeti.PDE
