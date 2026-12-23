/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Ellipticity.Complex
public import TauCeti.Analysis.Sobolev.W1p.Complex
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Sesquilinear form for complex divergence-form elliptic operators

Let `ι` be a finite index type and `A : ℝ^ι → Matrix ι ι ℂ` a uniformly elliptic complex
matrix-valued coefficient field (`TauCeti.PDE.IsUniformlyEllipticComplex volume A lam Lam`,
`0 < λ ≤ Λ`).
This file defines the bounded accretive sesquilinear form
`J_A(u, v) = ∫ ⟪A(x) ∇u(x), ∇v(x)⟫_ℂ dx` on `ComplexW12 volume ⊤` (README §12.1 of the
`RealVariableHarmonicAnalysis` roadmap) and proves its evaluation lemma, boundedness, operator
norm bound, adjoint identity, and accretivity.

The roadmap writes `J(u, v) = ∫ A∇u·∇v̄ dx`, linear in `u` and conjugate-linear in `v`. Mathlib's
inner product is conjugate-linear in its first argument, so `katoForm u v` is the complex
conjugate `star (J(u, v))` of the roadmap's `J`; it has the same real part and the same norm.

## Main declarations

* `TauCeti.PDE.IsUniformlyEllipticComplex.katoForm`: bounded sesquilinear form
  `J_A(u, v) = ⟪A ∇u, ∇v⟫_{L²}`.
* `TauCeti.PDE.IsUniformlyEllipticComplex.katoForm_apply`: `@[simp]` evaluation lemma.
* `TauCeti.PDE.IsUniformlyEllipticComplex.katoForm_eq_integral`: integral formula.
* `TauCeti.PDE.IsUniformlyEllipticComplex.norm_katoForm_le`: `‖J_A(u, v)‖ ≤ Λ ‖∇u‖ ‖∇v‖`.
* `TauCeti.PDE.IsUniformlyEllipticComplex.opNorm_katoForm_le`: `‖hA.katoForm‖ ≤ Lam`.
* `TauCeti.PDE.IsUniformlyEllipticComplex.katoForm_conjTranspose_apply`:
  `hA.conjTranspose.katoForm v u = star (hA.katoForm u v)`.
* `TauCeti.PDE.IsUniformlyEllipticComplex.mul_norm_gradient_sq_le_re_katoForm`:
  accretivity `λ ‖∇u‖² ≤ Re J_A(u, u)`.

## References

* P. Auscher, S. Hofmann, M. Lacey, A. McIntosh, Ph. Tchamitchian, *The solution of the Kato
  square root problem for second order elliptic operators on `ℝⁿ`*, Ann. of Math. 156 (2002),
  633–654.
* T. Kato, *Perturbation Theory for Linear Operators*, Springer (1995), Chapter VI.
-/

public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace TauCeti.PDE.IsUniformlyEllipticComplex

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : EuclideanSpace ℝ ι → Matrix ι ι ℂ} {lam Lam : ℝ}

/-- The sesquilinear form `J_A(u, v) = ⟪A ∇u, ∇v⟫_{L²}` on `ComplexW12 volume ⊤`,
conjugate-linear in `u` and linear in `v`; it is the complex conjugate of the roadmap's
`J(u, v) = ∫ A∇u·∇v̄ dx`. It is built with `ContinuousLinearMap.bilinearComp`, as
`energyFormH1L` is in `EnergyForm/Sobolev.lean`. -/
def katoForm (hA : IsUniformlyEllipticComplex volume A lam Lam) :
    ComplexW12 (volume : Measure (EuclideanSpace ℝ ι)) ⊤ →L⋆[ℂ]
      ComplexW12 (volume : Measure (EuclideanSpace ℝ ι)) ⊤ →L[ℂ] ℂ :=
  (innerSL ℂ (E := Lp (EuclideanSpace ℂ ι) 2 (wholeSpaceMeasure ι))).bilinearComp
    (hA.mulLpL.comp ComplexW12.gradient) ComplexW12.gradient

/-- Evaluation of `hA.katoForm` as the `L²` inner product `⟪A ∇u, ∇v⟫`. -/
@[simp] theorem katoForm_apply (hA : IsUniformlyEllipticComplex volume A lam Lam)
    (u v : ComplexW12 (volume : Measure (EuclideanSpace ℝ ι)) ⊤) :
    hA.katoForm u v = ⟪hA.mulLpL (ComplexW12.gradient u), ComplexW12.gradient v⟫_ℂ :=
  (rfl)

/-- Integral formula `J_A(u, v) = ∫ ⟪A(x) ∇u(x), ∇v(x)⟫_ℂ dx`. -/
theorem katoForm_eq_integral (hA : IsUniformlyEllipticComplex volume A lam Lam)
    (u v : ComplexW12 (volume : Measure (EuclideanSpace ℝ ι)) ⊤) :
    hA.katoForm u v =
      ∫ x, ⟪Matrix.toEuclideanLin (A x) (ComplexW12.gradient u x),
        ComplexW12.gradient v x⟫_ℂ ∂wholeSpaceMeasure ι := by
  rw [katoForm_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hA.mulLpL_apply_ae (ComplexW12.gradient u)] with x hx
  rw [hx]

/-- Boundedness of `hA.katoForm`: `‖J_A(u, v)‖ ≤ Λ ‖∇u‖ ‖∇v‖`. -/
theorem norm_katoForm_le (hA : IsUniformlyEllipticComplex volume A lam Lam)
    (u v : ComplexW12 (volume : Measure (EuclideanSpace ℝ ι)) ⊤) :
    ‖hA.katoForm u v‖ ≤ Lam * ‖ComplexW12.gradient u‖ * ‖ComplexW12.gradient v‖ := by
  rw [katoForm_apply]
  calc ‖⟪hA.mulLpL (ComplexW12.gradient u), ComplexW12.gradient v⟫_ℂ‖
      ≤ ‖hA.mulLpL (ComplexW12.gradient u)‖ * ‖ComplexW12.gradient v‖ := norm_inner_le_norm _ _
    _ ≤ (Lam * ‖ComplexW12.gradient u‖) * ‖ComplexW12.gradient v‖ :=
        mul_le_mul_of_nonneg_right (hA.norm_mulLpL_le _) (norm_nonneg _)

/-- Operator norm bound `‖hA.katoForm‖ ≤ Lam`, from `norm_katoForm_le` and
`‖∇u‖ ≤ ‖u‖` on `ComplexW12 volume ⊤`. -/
theorem opNorm_katoForm_le (hA : IsUniformlyEllipticComplex volume A lam Lam) :
    ‖hA.katoForm‖ ≤ Lam := by
  have hg (u : ComplexW12 (volume : Measure (EuclideanSpace ℝ ι)) ⊤) :
      ‖ComplexW12.gradient u‖ ≤ ‖u‖ :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp <| by
      rw [ComplexW12.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
      exact le_add_of_nonneg_left (sq_nonneg _)
  refine ContinuousLinearMap.opNorm_le_bound₂ _ hA.Lam_pos.le fun u v => ?_
  exact (hA.norm_katoForm_le u v).trans <| mul_le_mul
    (mul_le_mul_of_nonneg_left (hg u) hA.Lam_pos.le) (hg v) (norm_nonneg _)
    (mul_nonneg hA.Lam_pos.le (norm_nonneg _))

/-- Adjoint form identity: `J_{Aᴴ}(v, u) = star (J_A(u, v))`. -/
theorem katoForm_conjTranspose_apply (hA : IsUniformlyEllipticComplex volume A lam Lam)
    (u v : ComplexW12 (volume : Measure (EuclideanSpace ℝ ι)) ⊤) :
    hA.conjTranspose.katoForm v u = star (hA.katoForm u v) := by
  rw [katoForm_apply, katoForm_apply, ← inner_conj_symm, hA.inner_mulLpL]
  simp only [Complex.star_def]

/-- Accretivity lower bound: `λ ‖∇u‖² ≤ Re J_A(u, u)`. -/
theorem mul_norm_gradient_sq_le_re_katoForm (hA : IsUniformlyEllipticComplex volume A lam Lam)
    (u : ComplexW12 (volume : Measure (EuclideanSpace ℝ ι)) ⊤) :
    lam * ‖ComplexW12.gradient u‖ ^ 2 ≤ (hA.katoForm u u).re := by
  have h1 : lam * ‖ComplexW12.gradient u‖ ^ 2 =
      ∫ x, lam * ‖ComplexW12.gradient u x‖ ^ 2 ∂wholeSpaceMeasure ι := by
    rw [integral_const_mul, Lp.integral_norm_sq_eq_norm_sq]
  have hint_lhs : Integrable (fun x => lam * ‖ComplexW12.gradient u x‖ ^ 2) (wholeSpaceMeasure ι) :=
    (Lp.memLp (ComplexW12.gradient u)).norm.integrable_sq.const_mul lam
  have hint_rhs : Integrable
      (fun x => (⟪hA.mulLpL (ComplexW12.gradient u) x, ComplexW12.gradient u x⟫_ℂ).re)
      (wholeSpaceMeasure ι) :=
    (L2.integrable_inner (𝕜 := ℂ) (hA.mulLpL (ComplexW12.gradient u)) (ComplexW12.gradient u)).re
  have hre_eq : (hA.katoForm u u).re =
      ∫ x, (⟪hA.mulLpL (ComplexW12.gradient u) x, ComplexW12.gradient u x⟫_ℂ).re
        ∂wholeSpaceMeasure ι := by
    rw [katoForm_apply, L2.inner_def]
    exact (Complex.reCLM.integral_comp_comm
      (L2.integrable_inner (hA.mulLpL (ComplexW12.gradient u)) (ComplexW12.gradient u))).symm
  rw [h1, hre_eq]
  refine integral_mono_ae hint_lhs hint_rhs ?_
  have hacc : ∀ᵐ x ∂wholeSpaceMeasure ι,
      ∀ ξ : EuclideanSpace ℂ ι, lam * ‖ξ‖ ^ 2 ≤ (⟪Matrix.toEuclideanLin (A x) ξ, ξ⟫_ℂ).re := by
    simpa only [wholeSpaceMeasure_eq_volume] using hA.accretive
  filter_upwards [hacc, hA.mulLpL_apply_ae (ComplexW12.gradient u)] with x hx hmul
  rw [hmul]
  exact hx (ComplexW12.gradient u x)

end TauCeti.PDE.IsUniformlyEllipticComplex
