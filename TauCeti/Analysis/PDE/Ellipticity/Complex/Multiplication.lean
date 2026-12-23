/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.PDE.Ellipticity.Complex
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.EuclideanLin.Measurable
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication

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
  its pointwise formula `mulLpL_apply_ae` and the bound `‖A F‖ ≤ Λ ‖F‖` (`norm_mulLpL_le`).
* `TauCeti.PDE.IsUniformlyEllipticComplex.adjoint_mulLpL`: its adjoint is multiplication by `Aᴴ`,
  because the star of the symbol of `A` is the symbol of `Aᴴ` (`star_toLp_toEuclideanCLM`).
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

/-- Multiplication by `A` changes the `L²` norm by at most the factor `Λ`. -/
theorem norm_mulLpL_apply_le (hA : IsUniformlyEllipticComplex μ A lam Lam)
    (F : Lp (EuclideanSpace ℂ ι) 2 μ) : ‖hA.mulLpL F‖ ≤ Lam * ‖F‖ :=
  hA.mulLpL.le_of_opNorm_le hA.norm_mulLpL_le F

/-- In `L^∞`, the star of the field of operators `A(x)` is the field of operators of `Aᴴ`. -/
theorem star_toLp_toEuclideanCLM (hA : IsUniformlyEllipticComplex μ A lam Lam) :
    star (hA.memLp_top_toEuclideanCLM.toLp _) =
      hA.conjTranspose.memLp_top_toEuclideanCLM.toLp _ := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (hA.memLp_top_toEuclideanCLM.toLp _),
    hA.memLp_top_toEuclideanCLM.coeFn_toLp,
    hA.conjTranspose.memLp_top_toEuclideanCLM.coeFn_toLp] with x hstar hx hx'
  rw [hstar, Pi.star_apply, hx, hx']
  exact (ContinuousLinearMap.star_eq_adjoint _).trans (adjoint_toEuclideanCLM _)

/-- The adjoint of multiplication by `A` is multiplication by `Aᴴ`. -/
theorem adjoint_mulLpL (hA : IsUniformlyEllipticComplex μ A lam Lam) :
    hA.mulLpL.adjoint = hA.conjTranspose.mulLpL := by
  rw [mulLpL, mulLpL, Lp.adjoint_operatorMultiplication, hA.star_toLp_toEuclideanCLM]

/-- Multiplication by `A` moves across the `L²` inner product as multiplication by `Aᴴ`. -/
theorem inner_mulLpL (hA : IsUniformlyEllipticComplex μ A lam Lam)
    (F G : Lp (EuclideanSpace ℂ ι) 2 μ) :
    ⟪hA.mulLpL F, G⟫_ℂ = ⟪F, hA.conjTranspose.mulLpL G⟫_ℂ := by
  rw [← hA.adjoint_mulLpL, ContinuousLinearMap.adjoint_inner_right]

/-- Multiplication by `A` is coercive on `L²`, with the lower ellipticity constant `λ`. -/
theorem mul_norm_sq_le_re_inner_mulLpL (hA : IsUniformlyEllipticComplex μ A lam Lam)
    (F : Lp (EuclideanSpace ℂ ι) 2 μ) : lam * ‖F‖ ^ 2 ≤ (⟪hA.mulLpL F, F⟫_ℂ).re := by
  have hint := L2.integrable_inner (𝕜 := ℂ) (hA.mulLpL F) F
  -- Write both sides as integrals.
  rw [← Lp.integral_norm_sq_eq_norm_sq, ← integral_const_mul, L2.inner_def]
  rw [← RCLike.re_eq_complex_re, ← integral_re hint]
  -- Compare the integrands by the pointwise lower bound.
  refine integral_mono_ae (((Lp.memLp F).integrable_norm_pow two_ne_zero).const_mul lam)
    hint.re ?_
  filter_upwards [hA.accretive, hA.mulLpL_apply_ae F] with x hx hF
  rw [hF]
  exact hx (F x)

end TauCeti.PDE.IsUniformlyEllipticComplex
