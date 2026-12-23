/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.PDE.Ellipticity.Complex
public import TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.EuclideanLin.Measurable
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplicationCoercive
import TauCeti.MeasureTheory.Function.Lp.Star.ToLp

/-!
# Multiplication by a uniformly elliptic complex coefficient field on `L²`

A uniformly elliptic complex coefficient field `A` with constants `λ ≤ Λ` is essentially bounded,
so `F ↦ A F` is a bounded operator on `L²(μ; ℂ^ι)`. This file defines that operator, the middle
factor of the divergence-form operator `-div A∇` in Kato's square root problem (P. Auscher,
S. Hofmann, M. Lacey, A. McIntosh, Ph. Tchamitchian, Ann. of Math. (2) 156 (2002), 633–654), as an
instance of `MeasureTheory.Lp.operatorMultiplication`, and carries the pointwise bounds over to it.

## Main declarations

* `TauCeti.PDE.IsUniformlyEllipticComplex.memLp_top_toEuclideanCLM`: the operators `A(x)` form an
  essentially bounded field.
* `TauCeti.PDE.IsUniformlyEllipticComplex.mulLpL`: the operator `F ↦ A F` on `L²(μ; ℂ^ι)`, with
  its expression through `MeasureTheory.Lp.operatorMultiplication` (`mulLpL_def`), its pointwise
  formula `mulLpL_apply_ae` and the bound `‖A‖ ≤ Λ` (`norm_mulLpL_le`), hence `‖A F‖ ≤ Λ ‖F‖`
  (`norm_mulLpL_apply_le`).
* `TauCeti.PDE.IsUniformlyEllipticComplex.mulLpL_congr_ae`: fields that agree almost everywhere
  define the same operator, whatever their ellipticity constants.
* `TauCeti.PDE.IsUniformlyEllipticComplex.adjoint_mulLpL`: its adjoint is multiplication by `Aᴴ`;
  `inner_mulLpL` is the same fact for the inner product.
* `TauCeti.PDE.IsUniformlyEllipticComplex.mul_norm_sq_le_re_inner_mulLpL`: it is coercive, with
  `λ ‖F‖² ≤ Re ⟪A F, F⟫`.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal InnerProductSpace

namespace TauCeti.PDE.IsUniformlyEllipticComplex

variable {X ι : Type*} [MeasurableSpace X] [Fintype ι] [DecidableEq ι]
  {μ : Measure X} {A : X → Matrix ι ι ℂ} {lam Lam : ℝ}

/-- The operators `A(x)` of a uniformly elliptic field form an essentially bounded field. -/
theorem memLp_top_toEuclideanCLM (hA : IsUniformlyEllipticComplex μ A lam Lam) :
    MemLp (fun x ↦ toEuclideanCLM (𝕜 := ℂ) (A x)) ∞ μ :=
  memLp_top_of_bound (aestronglyMeasurable_toEuclideanCLM_iff.2 hA.aestronglyMeasurable) Lam
    hA.ae_norm_toEuclideanCLM_le

/-- Multiplication `F ↦ A F` by a uniformly elliptic field `A`, as a bounded operator on
`L²(μ; ℂ^ι)`. -/
noncomputable def mulLpL (hA : IsUniformlyEllipticComplex μ A lam Lam) :
    Lp (EuclideanSpace ℂ ι) 2 μ →L[ℂ] Lp (EuclideanSpace ℂ ι) 2 μ :=
  Lp.operatorMultiplication 2 (hA.memLp_top_toEuclideanCLM.toLp _)

/-- The operator `hA.mulLpL` is `MeasureTheory.Lp.operatorMultiplication` applied to the class in
`L^∞` of the field of operators `A(x)`. -/
theorem mulLpL_def (hA : IsUniformlyEllipticComplex μ A lam Lam) :
    hA.mulLpL = Lp.operatorMultiplication 2 (hA.memLp_top_toEuclideanCLM.toLp _) := (rfl)

/-- Uniformly elliptic fields that agree almost everywhere define the same operator on `L²`, also
if they come with different ellipticity constants. -/
theorem mulLpL_congr_ae {B : X → Matrix ι ι ℂ} {lam' Lam' : ℝ}
    (hA : IsUniformlyEllipticComplex μ A lam Lam) (hB : IsUniformlyEllipticComplex μ B lam' Lam')
    (h : A =ᵐ[μ] B) : hA.mulLpL = hB.mulLpL := by
  rw [mulLpL_def, mulLpL_def]
  exact congrArg (Lp.operatorMultiplication 2)
    (MemLp.toLp_congr _ _ (h.mono fun x hx ↦ by simp only [hx]))

/-- The operator `hA.mulLpL` acts by `F ↦ A(x) F(x)` almost everywhere. -/
theorem mulLpL_apply_ae (hA : IsUniformlyEllipticComplex μ A lam Lam)
    (F : Lp (EuclideanSpace ℂ ι) 2 μ) :
    hA.mulLpL F =ᵐ[μ] fun x ↦ toEuclideanCLM (𝕜 := ℂ) (A x) (F x) := by
  filter_upwards [Lp.operatorMultiplication_ae (hA.memLp_top_toEuclideanCLM.toLp _) F,
    hA.memLp_top_toEuclideanCLM.coeFn_toLp] with x hF hx
  rw [mulLpL, hF, hx]

/-- The operator norm of multiplication by `A` is at most the upper ellipticity constant `Λ`. -/
theorem norm_mulLpL_le (hA : IsUniformlyEllipticComplex μ A lam Lam) : ‖hA.mulLpL‖ ≤ Lam := by
  rw [mulLpL]
  refine (Lp.norm_operatorMultiplication_le _).trans
    (Lp.norm_le_of_ae_bound_top hA.upper_pos.le ?_)
  filter_upwards [hA.memLp_top_toEuclideanCLM.coeFn_toLp, hA.ae_norm_toEuclideanCLM_le]
    with x hx hle
  rwa [hx]

/-- The `L²` norm of `A F` is at most `Λ ‖F‖`. -/
theorem norm_mulLpL_apply_le (hA : IsUniformlyEllipticComplex μ A lam Lam)
    (F : Lp (EuclideanSpace ℂ ι) 2 μ) : ‖hA.mulLpL F‖ ≤ Lam * ‖F‖ :=
  hA.mulLpL.le_of_opNorm_le hA.norm_mulLpL_le F

/-- The adjoint of multiplication by `A` is multiplication by `Aᴴ`. -/
@[simp]
theorem adjoint_mulLpL (hA : IsUniformlyEllipticComplex μ A lam Lam) :
    hA.mulLpL.adjoint = hA.conjTranspose.mulLpL := by
  -- The star of the field of operators `A(x)` is the field of operators of `Aᴴ`.
  have hstar : star (fun x ↦ toEuclideanCLM (𝕜 := ℂ) (A x)) =ᵐ[μ]
      fun x ↦ toEuclideanCLM (𝕜 := ℂ) (A x)ᴴ := by
    filter_upwards with x
    rw [Pi.star_apply, ContinuousLinearMap.star_eq_adjoint, adjoint_toEuclideanCLM]
  rw [mulLpL_def, mulLpL_def, Lp.adjoint_operatorMultiplication, MemLp.star_toLp]
  exact congrArg (Lp.operatorMultiplication 2) (MemLp.toLp_congr _ _ hstar)

/-- Multiplication by `A` moves across the `L²` inner product as multiplication by `Aᴴ`. -/
theorem inner_mulLpL (hA : IsUniformlyEllipticComplex μ A lam Lam)
    (F G : Lp (EuclideanSpace ℂ ι) 2 μ) :
    ⟪hA.mulLpL F, G⟫_ℂ = ⟪F, hA.conjTranspose.mulLpL G⟫_ℂ := by
  rw [← hA.adjoint_mulLpL, ContinuousLinearMap.adjoint_inner_right]

/-- Multiplication by `A` is coercive on `L²`, with the lower ellipticity constant `λ`. -/
theorem mul_norm_sq_le_re_inner_mulLpL (hA : IsUniformlyEllipticComplex μ A lam Lam)
    (F : Lp (EuclideanSpace ℂ ι) 2 μ) : lam * ‖F‖ ^ 2 ≤ (⟪hA.mulLpL F, F⟫_ℂ).re := by
  rw [mulLpL_def, ← RCLike.re_eq_complex_re]
  refine Lp.mul_norm_sq_le_re_inner_operatorMultiplication ?_ F
  filter_upwards [hA.accretive, hA.memLp_top_toEuclideanCLM.coeFn_toLp] with x hx hT
  rw [hT]
  exact hx

end TauCeti.PDE.IsUniformlyEllipticComplex
