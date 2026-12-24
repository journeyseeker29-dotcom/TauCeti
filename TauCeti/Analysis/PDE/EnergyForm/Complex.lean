/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Ellipticity.Complex
public import TauCeti.Analysis.Sobolev.W1p.Complex

/-!
# The sesquilinear form of a complex divergence-form operator

Let `Ω ⊆ ℝ^ι` be open, `μ` an additive Haar measure and `A` a field of complex matrices, essentially
bounded on `Ω`. This file defines the sesquilinear form `J(u, v) = ∫_Ω ⟪A ∇u, ∇v⟫` of the operator
`-div A∇` on the complex Sobolev space `W^{1,2}(Ω; ℂ)`. No symmetry of `A` is assumed. For real
coefficients see `TauCeti.PDE.energyFormH1L`.

## Main declarations

* `TauCeti.PDE.energyFormComplexW12L`: the form, as a continuous sesquilinear map. It is the inner
  product `⟪A ∇u, ∇v⟫` of `L²(Ω; ℂ^ι)` (`TauCeti.PDE.energyFormComplexW12L_apply_eq_inner`), which
  is the integral above (`TauCeti.PDE.energyFormComplexW12L_apply`), with an integrable integrand
  (`TauCeti.PDE.integrable_inner_toEuclideanCLM_gradient`).
* `TauCeti.PDE.norm_energyFormComplexW12L_apply_le`: `‖J(u, v)‖ ≤ ‖A‖_∞ ‖∇u‖ ‖∇v‖`, where `‖A‖_∞`
  is the norm of `A` in `L^∞(Ω)`.
* `TauCeti.PDE.mul_norm_gradient_sq_le_re_energyFormComplexW12L_self`: if
  `c ‖ξ‖² ≤ Re ⟪A(x) ξ, ξ⟫` for almost every `x ∈ Ω` and all `ξ`, then `c ‖∇u‖² ≤ Re J(u, u)`. For a
  uniformly elliptic field, `c` may be the lower ellipticity constant.

## References

* P. Auscher, S. Hofmann, M. Lacey, A. McIntosh, Ph. Tchamitchian, *The solution of the Kato square
  root problem for second order elliptic operators on `ℝⁿ`*, Ann. of Math. (2) 156 (2002), 633–654.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace Matrix
open scoped ENNReal InnerProductSpace

namespace TauCeti.PDE

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure (EuclideanSpace ℝ ι)}
  [μ.IsAddHaarMeasure] {Ω : Opens (EuclideanSpace ℝ ι)} {A : EuclideanSpace ℝ ι → Matrix ι ι ℂ}

/-- The sesquilinear form `J(u, v) = ∫_Ω ⟪A ∇u, ∇v⟫` on `W^{1,2}(Ω; ℂ)` of a field `A` of complex
matrices that is essentially bounded on `Ω`, conjugate-linear in `u` and linear in `v`. It is the
complex conjugate of `∫_Ω A ∇u · conj ∇v`. -/
def energyFormComplexW12L
    (hA : MemLp (fun x => toEuclideanCLM (𝕜 := ℂ) (A x)) ∞ (μ.restrict Ω)) :
    ComplexW12 μ Ω →L⋆[ℂ] ComplexW12 μ Ω →L[ℂ] ℂ :=
  (innerSL ℂ).bilinearComp (Lp.operatorMultiplication 2 (hA.toLp _) ∘L ComplexW12.gradient)
    ComplexW12.gradient

/-- For `A` essentially bounded on `Ω`, the form is the inner product `J(u, v) = ⟪A ∇u, ∇v⟫` of
`L²(Ω; ℂ^ι)`, where `A` acts as the multiplication operator `Lp.operatorMultiplication`. -/
theorem energyFormComplexW12L_apply_eq_inner
    (hA : MemLp (fun x => toEuclideanCLM (𝕜 := ℂ) (A x)) ∞ (μ.restrict Ω)) (u v : ComplexW12 μ Ω) :
    energyFormComplexW12L hA u v =
      ⟪Lp.operatorMultiplication 2 (hA.toLp _) (ComplexW12.gradient u),
        ComplexW12.gradient v⟫_ℂ := by
  rw [energyFormComplexW12L, ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply]

private theorem inner_operatorMultiplication_gradient_ae_eq
    (hA : MemLp (fun x => toEuclideanCLM (𝕜 := ℂ) (A x)) ∞ (μ.restrict Ω)) (u v : ComplexW12 μ Ω) :
    (fun x => ⟪(Lp.operatorMultiplication 2 (hA.toLp _) (ComplexW12.gradient u)) x,
      ComplexW12.gradient v x⟫_ℂ) =ᵐ[μ.restrict Ω]
      fun x => ⟪toEuclideanCLM (𝕜 := ℂ) (A x) (ComplexW12.gradient u x),
        ComplexW12.gradient v x⟫_ℂ := by
  filter_upwards [Lp.operatorMultiplication_ae (hA.toLp _) (ComplexW12.gradient u),
    hA.coeFn_toLp] with x hx hT
  rw [hx, hT]

/-- For `A` essentially bounded on `Ω` and `u, v ∈ W^{1,2}(Ω; ℂ)`, the integrand
`⟪A(x) ∇u(x), ∇v(x)⟫` of `J(u, v)` is integrable on `Ω`. -/
theorem integrable_inner_toEuclideanCLM_gradient
    (hA : MemLp (fun x => toEuclideanCLM (𝕜 := ℂ) (A x)) ∞ (μ.restrict Ω)) (u v : ComplexW12 μ Ω) :
    Integrable (fun x => ⟪toEuclideanCLM (𝕜 := ℂ) (A x) (ComplexW12.gradient u x),
      ComplexW12.gradient v x⟫_ℂ) (μ.restrict Ω) :=
  (L2.integrable_inner _ _).congr (inner_operatorMultiplication_gradient_ae_eq hA u v)

/-- The integral formula `J(u, v) = ∫_Ω ⟪A(x) ∇u(x), ∇v(x)⟫ dμ(x)`, for `A` essentially bounded on
`Ω`. -/
@[simp]
theorem energyFormComplexW12L_apply
    (hA : MemLp (fun x => toEuclideanCLM (𝕜 := ℂ) (A x)) ∞ (μ.restrict Ω)) (u v : ComplexW12 μ Ω) :
    energyFormComplexW12L hA u v =
      ∫ x in Ω, ⟪toEuclideanCLM (𝕜 := ℂ) (A x) (ComplexW12.gradient u x),
        ComplexW12.gradient v x⟫_ℂ ∂μ := by
  rw [energyFormComplexW12L_apply_eq_inner, L2.inner_def]
  exact integral_congr_ae (inner_operatorMultiplication_gradient_ae_eq hA u v)

/-- For `A` essentially bounded on `Ω`, `‖J(u, v)‖ ≤ ‖A‖_∞ ‖∇u‖ ‖∇v‖`, where `‖A‖_∞` is the norm of
`A` in `L^∞(Ω)`, for the operator norm of the matrices. -/
theorem norm_energyFormComplexW12L_apply_le
    (hA : MemLp (fun x => toEuclideanCLM (𝕜 := ℂ) (A x)) ∞ (μ.restrict Ω)) (u v : ComplexW12 μ Ω) :
    ‖energyFormComplexW12L hA u v‖ ≤
      ‖hA.toLp _‖ * ‖ComplexW12.gradient u‖ * ‖ComplexW12.gradient v‖ := by
  rw [energyFormComplexW12L_apply_eq_inner]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (Lp.norm_operatorMultiplication_apply_le _ _) (norm_nonneg _))

/-- If `A` is essentially bounded on `Ω` and `c ‖ξ‖² ≤ Re ⟪A(x) ξ, ξ⟫` for almost every `x ∈ Ω` and
all `ξ`, then `c ‖∇u‖² ≤ Re J(u, u)`. For a uniformly elliptic field, `c` may be the lower
ellipticity constant, by `TauCeti.PDE.IsUniformlyEllipticComplex.accretive`. -/
theorem mul_norm_gradient_sq_le_re_energyFormComplexW12L_self
    (hA : MemLp (fun x => toEuclideanCLM (𝕜 := ℂ) (A x)) ∞ (μ.restrict Ω)) {c : ℝ}
    (hc : ∀ᵐ x ∂μ.restrict Ω, ∀ ξ : EuclideanSpace ℂ ι,
      c * ‖ξ‖ ^ 2 ≤ (⟪toEuclideanCLM (𝕜 := ℂ) (A x) ξ, ξ⟫_ℂ).re) (u : ComplexW12 μ Ω) :
    c * ‖ComplexW12.gradient u‖ ^ 2 ≤ (energyFormComplexW12L hA u u).re := by
  rw [energyFormComplexW12L_apply_eq_inner]
  exact mul_norm_sq_le_re_inner_operatorMultiplication_of_ae hA hc _

end TauCeti.PDE
