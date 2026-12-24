/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.Sobolev.W1p.Complex
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Function.L2Space.Integral
import TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication

/-!
# The sesquilinear form of a complex divergence-form operator

Let `Ω ⊆ ℝ^ι` be open, `μ` an additive Haar measure and `A` a field of complex matrices, essentially
bounded on `Ω`. This file defines the sesquilinear form `J(u, v) = ∫_Ω ⟪A ∇u, ∇v⟫` of the operator
`-div A∇` on the complex Sobolev space `W^{1,2}(Ω; ℂ)`. No symmetry of `A` is assumed.

## Main declarations

* `TauCeti.PDE.katoForm`: the form, as a continuous sesquilinear map, with the integral formula
  `TauCeti.PDE.katoForm_apply`.
* `TauCeti.PDE.norm_katoForm_apply_le`: if `‖A(x)‖ ≤ C` for almost every `x ∈ Ω`, then
  `‖J(u, v)‖ ≤ C ‖∇u‖ ‖∇v‖`.
* `TauCeti.PDE.mul_norm_gradient_sq_le_re_katoForm`: if `c ‖ξ‖² ≤ Re ⟪A(x) ξ, ξ⟫` for almost every
  `x ∈ Ω` and all `ξ`, then `c ‖∇u‖² ≤ Re J(u, u)`.
* `TauCeti.PDE.katoForm_conjTranspose`: the form of the conjugate transpose field `Aᴴ` is the
  adjoint form `(u, v) ↦ conj J(v, u)`.

For a uniformly elliptic field (`TauCeti.PDE.IsUniformlyEllipticComplex`) with constants `λ ≤ Λ`,
the two bounds hold with `C = Λ` and `c = λ`.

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
def katoForm (hA : MemLp (fun x => toEuclideanCLM (𝕜 := ℂ) (A x)) ∞ (μ.restrict Ω)) :
    ComplexW12 μ Ω →L⋆[ℂ] ComplexW12 μ Ω →L[ℂ] ℂ :=
  (innerSL ℂ).bilinearComp (Lp.operatorMultiplication 2 (hA.toLp _) ∘L ComplexW12.gradient)
    ComplexW12.gradient

private theorem katoForm_eq_inner
    (hA : MemLp (fun x => toEuclideanCLM (𝕜 := ℂ) (A x)) ∞ (μ.restrict Ω)) (u v : ComplexW12 μ Ω) :
    katoForm hA u v = ⟪Lp.operatorMultiplication 2 (hA.toLp _) (ComplexW12.gradient u),
      ComplexW12.gradient v⟫_ℂ := by
  rw [katoForm, ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply]

private theorem operatorMultiplication_toLp_ae
    (hA : MemLp (fun x => toEuclideanCLM (𝕜 := ℂ) (A x)) ∞ (μ.restrict Ω))
    (F : Lp (EuclideanSpace ℂ ι) 2 (μ.restrict Ω)) :
    ∀ᵐ x ∂μ.restrict Ω,
      Lp.operatorMultiplication 2 (hA.toLp _) F x = toEuclideanCLM (𝕜 := ℂ) (A x) (F x) := by
  filter_upwards [Lp.operatorMultiplication_ae (hA.toLp _) F, hA.coeFn_toLp] with x hF hT
  rw [hF, hT]

/-- The integral formula `J(u, v) = ∫_Ω ⟪A(x) ∇u(x), ∇v(x)⟫ dμ(x)`. -/
theorem katoForm_apply (hA : MemLp (fun x => toEuclideanCLM (𝕜 := ℂ) (A x)) ∞ (μ.restrict Ω))
    (u v : ComplexW12 μ Ω) :
    katoForm hA u v = ∫ x in Ω, ⟪toEuclideanCLM (𝕜 := ℂ) (A x) (ComplexW12.gradient u x),
      ComplexW12.gradient v x⟫_ℂ ∂μ := by
  rw [katoForm_eq_inner, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [operatorMultiplication_toLp_ae hA (ComplexW12.gradient u)] with x hx
  rw [hx]

/-- If `‖A(x)‖ ≤ C` for almost every `x ∈ Ω`, then `‖J(u, v)‖ ≤ C ‖∇u‖ ‖∇v‖`. For a uniformly
elliptic field, `C` may be the upper ellipticity constant, by
`TauCeti.PDE.IsUniformlyEllipticComplex.ae_norm_toEuclideanCLM_le`. -/
theorem norm_katoForm_apply_le
    (hA : MemLp (fun x => toEuclideanCLM (𝕜 := ℂ) (A x)) ∞ (μ.restrict Ω)) {C : ℝ}
    (hC : ∀ᵐ x ∂μ.restrict Ω, ‖toEuclideanCLM (𝕜 := ℂ) (A x)‖ ≤ C) (u v : ComplexW12 μ Ω) :
    ‖katoForm hA u v‖ ≤ C * ‖ComplexW12.gradient u‖ * ‖ComplexW12.gradient v‖ := by
  rw [katoForm_eq_inner]
  refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [operatorMultiplication_toLp_ae hA (ComplexW12.gradient u), hC] with x hx hCx
  rw [hx]
  exact ContinuousLinearMap.le_of_opNorm_le _ hCx _

/-- If `c ‖ξ‖² ≤ Re ⟪A(x) ξ, ξ⟫` for almost every `x ∈ Ω` and all `ξ`, then
`c ‖∇u‖² ≤ Re J(u, u)`. For a uniformly elliptic field, `c` may be the lower ellipticity constant,
by `TauCeti.PDE.IsUniformlyEllipticComplex.accretive`. -/
theorem mul_norm_gradient_sq_le_re_katoForm
    (hA : MemLp (fun x => toEuclideanCLM (𝕜 := ℂ) (A x)) ∞ (μ.restrict Ω)) {c : ℝ}
    (hc : ∀ᵐ x ∂μ.restrict Ω, ∀ ξ : EuclideanSpace ℂ ι,
      c * ‖ξ‖ ^ 2 ≤ (⟪toEuclideanCLM (𝕜 := ℂ) (A x) ξ, ξ⟫_ℂ).re) (u : ComplexW12 μ Ω) :
    c * ‖ComplexW12.gradient u‖ ^ 2 ≤ (katoForm hA u u).re := by
  rw [katoForm_eq_inner, ← RCLike.re_eq_complex_re]
  refine L2.mul_norm_sq_le_re_inner_of_ae ?_
  filter_upwards [operatorMultiplication_toLp_ae hA (ComplexW12.gradient u), hc] with x hx hcx
  rw [hx, RCLike.re_eq_complex_re]
  exact hcx _

/-- The form of the conjugate transpose field `Aᴴ` is the adjoint form of the form `J` of `A`: its
value at `(u, v)` is the complex conjugate of `J(v, u)`. -/
theorem katoForm_conjTranspose
    (hA : MemLp (fun x => toEuclideanCLM (𝕜 := ℂ) (A x)) ∞ (μ.restrict Ω))
    (hA' : MemLp (fun x => toEuclideanCLM (𝕜 := ℂ) (A x)ᴴ) ∞ (μ.restrict Ω))
    (u v : ComplexW12 μ Ω) : katoForm hA' u v = star (katoForm hA v u) := by
  rw [katoForm_apply, katoForm_apply, RCLike.star_def, ← integral_conj]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [inner_conj_symm, ← adjoint_toEuclideanCLM, ContinuousLinearMap.adjoint_inner_left]

end TauCeti.PDE
