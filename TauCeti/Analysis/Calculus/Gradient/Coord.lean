/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import TauCeti.Analysis.Calculus.Gradient

/-!
# Coordinate derivatives and gradients for Euclidean-valued maps

For a differentiable map `u : E → EuclideanSpace ℝ ι`, this file expresses the Fréchet derivative
of each coordinate `y ↦ u y i` as the composition of `fderiv ℝ u x` with `EuclideanSpace.proj i`
and bounds both the pointwise norm and the `Lᵖ` seminorm of its gradient `∇ (fun y => u y i)` by
those of `fderiv ℝ u`.

## Main statements

* `TauCeti.fderiv_euclideanSpace_comp_apply`: for `u` differentiable at `x`,
  `fderiv ℝ (fun y => u y i) x = (EuclideanSpace.proj i).comp (fderiv ℝ u x)`.
* `TauCeti.norm_gradient_coord_le_norm_fderiv`: for `u` differentiable at `x`,
  `‖∇ (fun y => u y i) x‖ ≤ ‖fderiv ℝ u x‖`.
* `TauCeti.eLpNorm_gradient_coord_le_eLpNorm_fderiv`: for `u` differentiable everywhere,
  `eLpNorm (∇ (fun y => u y i)) p μ ≤ eLpNorm (fderiv ℝ u) p μ`.
-/

public section

open scoped Gradient

namespace TauCeti

/-- The Fréchet derivative of the `i`-th Euclidean coordinate `y ↦ u y i` at a point where `u`
is differentiable is the composition of `fderiv ℝ u x` with the coordinate projection
`EuclideanSpace.proj i`. -/
theorem fderiv_euclideanSpace_comp_apply {E ι : Type*} [Finite ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : E → EuclideanSpace ℝ ι} {x : E} (hu : DifferentiableAt ℝ u x) (i : ι) :
    fderiv ℝ (fun y => u y i) x = (EuclideanSpace.proj i).comp (fderiv ℝ u x) := by
  cases nonempty_fintype ι
  exact ((EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).hasFDerivAt.comp x
    hu.hasFDerivAt).fderiv

/-- The gradient of any Euclidean coordinate `y ↦ u y i` at a point where `u` is differentiable
has norm at most `‖fderiv ℝ u x‖`. -/
theorem norm_gradient_coord_le_norm_fderiv {E ι : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {u : E → EuclideanSpace ℝ ι} {x : E}
    (hu : DifferentiableAt ℝ u x) (i : ι) :
    ‖∇ (fun y => u y i) x‖ ≤ ‖fderiv ℝ u x‖ := by
  rw [norm_gradient_eq_norm_fderiv, fderiv_euclideanSpace_comp_apply hu i]
  calc ‖(EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).comp (fderiv ℝ u x)‖
      ≤ ‖(EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ)‖ * ‖fderiv ℝ u x‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * ‖fderiv ℝ u x‖ := by
        gcongr
        exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
          simpa using PiLp.norm_apply_le v i
    _ = ‖fderiv ℝ u x‖ := one_mul _

/-- The `Lᵖ` seminorm of the gradient of any Euclidean coordinate `y ↦ u y i` of a
differentiable map `u` is at most the `Lᵖ` seminorm of `fderiv ℝ u`. -/
theorem eLpNorm_gradient_coord_le_eLpNorm_fderiv {E ι : Type*} [Fintype ι] [MeasurableSpace E]
    [NormedAddCommGroup E] [BorelSpace E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] (μ : MeasureTheory.Measure E) (p : ENNReal)
    {u : E → EuclideanSpace ℝ ι} (hu : Differentiable ℝ u) (i : ι) :
    MeasureTheory.eLpNorm (∇ (fun y => u y i)) p μ ≤ MeasureTheory.eLpNorm (fderiv ℝ u) p μ :=
  MeasureTheory.eLpNorm_mono (measurable_gradient _).aestronglyMeasurable fun x =>
    norm_gradient_coord_le_norm_fderiv (hu x) i

end TauCeti
