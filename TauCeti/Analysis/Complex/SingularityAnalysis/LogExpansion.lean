/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import TauCeti.Analysis.Complex.SingularityAnalysis.LogFactor
public import TauCeti.Analysis.Contour.StarConvex
public import TauCeti.Analysis.SpecialFunctions.Gamma.HankelLoop
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Contour.Winding.Number.Circle.Basic
import TauCeti.Analysis.Contour.Winding.Number.Homotopy

/-!
# Geometric parameters of the Hankel contour

This file records the angles, radii and endpoints of a Hankel contour around the singularity at
`1`, intended for the logarithmic expansion of the Taylor coefficients `standardCoeff α β n`
of `(1 - z) ^ (-α) * λ(z) ^ β`. That expansion is not proved here.

## References

* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Theorem VI.2 and (21), p. 385.
* R. Pemantle, M. C. Wilson and S. Melczer, *Analytic Combinatorics in Several Variables*,
  Proposition 3.14, p. 71.
-/

public section

open Asymptotics Complex Filter Metric Set
open scoped Real Topology

namespace TauCeti

/-! ### Geometric parameters of the Hankel contour -/

/-- The opening angle of the two rays of the Hankel contour. -/
noncomputable def hankelRayAngle : ℝ := π / 3

/-- The half-opening of the Δ-domain used for the Hankel contour. -/
noncomputable def hankelDeltaAngle : ℝ := π / 4

theorem hankelDeltaAngle_pos : 0 < hankelDeltaAngle := by
  unfold hankelDeltaAngle; positivity

theorem hankelDeltaAngle_lt_ray : hankelDeltaAngle < hankelRayAngle := by
  unfold hankelDeltaAngle hankelRayAngle; linarith [Real.pi_pos]

theorem hankelRayAngle_lt_pi_div_two : hankelRayAngle < π / 2 := by
  unfold hankelRayAngle; linarith [Real.pi_pos]

theorem hankelRayAngle_pos : 0 < hankelRayAngle :=
  hankelDeltaAngle_pos.trans hankelDeltaAngle_lt_ray

/-- The positive distance from `1` to the second intersection of the ray of angle `θ` with the
circle of radius `R > 1`. -/
noncomputable def rayCircleDist (R θ : ℝ) : ℝ :=
  -Real.cos θ + Real.sqrt (Real.cos θ ^ 2 + R ^ 2 - 1)

theorem rayCircleDist_pos {R θ : ℝ} (hR : 1 < R) (hθ : |θ| < π / 2) : 0 < rayCircleDist R θ := by
  have hcos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [abs_lt.mp hθ], (abs_lt.mp hθ).2⟩
  have hdisc : Real.cos θ ^ 2 < Real.cos θ ^ 2 + R ^ 2 - 1 := by nlinarith
  have hsqrt : Real.cos θ < Real.sqrt (Real.cos θ ^ 2 + R ^ 2 - 1) := by
    rw [Real.lt_sqrt hcos.le]
    exact hdisc
  unfold rayCircleDist
  linarith

theorem rayCircleDist_sq {R θ : ℝ} (hR : 1 < R) :
    rayCircleDist R θ ^ 2 + 2 * rayCircleDist R θ * Real.cos θ + 1 = R ^ 2 := by
  have hdisc : 0 ≤ Real.cos θ ^ 2 + R ^ 2 - 1 := by nlinarith [Real.cos_sq_le_one θ]
  unfold rayCircleDist
  have hsqrt := Real.sq_sqrt hdisc
  nlinarith

/-- The outer radius of the Hankel contour, halfway from `1` to the radius of the Δ-domain. -/
noncomputable def hankelOuterRadius (R : ℝ) : ℝ := (1 + R) / 2

theorem one_lt_hankelOuterRadius {R : ℝ} (hR : 1 < R) : 1 < hankelOuterRadius R := by
  unfold hankelOuterRadius; linarith

theorem hankelOuterRadius_lt {R : ℝ} (hR : 1 < R) : hankelOuterRadius R < R := by
  unfold hankelOuterRadius; linarith

/-- The inner radius `1 / n` of the Hankel contour. -/
noncomputable def hankelInnerRadius (n : ℕ) : ℝ := (n : ℝ)⁻¹

theorem hankelInnerRadius_pos {n : ℕ} (hn : 0 < n) : 0 < hankelInnerRadius n :=
  inv_pos.2 (Nat.cast_pos.2 hn)

/-- The outer endpoint of the upper ray. -/
noncomputable def hankelOuterUpper (R : ℝ) : ℂ :=
  1 + rayCircleDist (hankelOuterRadius R) hankelRayAngle * exp (hankelRayAngle * I)

/-- The outer endpoint of the lower ray. -/
noncomputable def hankelOuterLower (R : ℝ) : ℂ :=
  1 + rayCircleDist (hankelOuterRadius R) (-hankelRayAngle) * exp (-hankelRayAngle * I)

/-- The inner endpoint of the upper ray. -/
noncomputable def hankelInnerUpper (n : ℕ) : ℂ :=
  1 + hankelInnerRadius n * exp (hankelRayAngle * I)

/-- The inner endpoint of the lower ray. -/
noncomputable def hankelInnerLower (n : ℕ) : ℂ :=
  1 + hankelInnerRadius n * exp (-hankelRayAngle * I)

theorem norm_hankelOuterUpper {R : ℝ} (hR : 1 < R) :
    ‖hankelOuterUpper R‖ = hankelOuterRadius R := by
  have hR' := one_lt_hankelOuterRadius hR
  have hs := rayCircleDist_sq (θ := hankelRayAngle) hR'
  have hre : (hankelOuterUpper R).re =
      1 + rayCircleDist (hankelOuterRadius R) hankelRayAngle * Real.cos hankelRayAngle := by
    simp [hankelOuterUpper, exp_mul_I, cos_ofReal_re, sin_ofReal_re]
  have him : (hankelOuterUpper R).im =
      rayCircleDist (hankelOuterRadius R) hankelRayAngle * Real.sin hankelRayAngle := by
    simp [hankelOuterUpper, exp_mul_I, cos_ofReal_im, sin_ofReal_im]
  have hsq : ‖hankelOuterUpper R‖ ^ 2 = hankelOuterRadius R ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply, hre, him]
    have := Real.sin_sq_add_cos_sq hankelRayAngle
    nlinarith
  exact (sq_eq_sq₀ (norm_nonneg _) (hankelOuterRadius_lt hR).le.trans' (by linarith)).1 hsq

theorem norm_hankelOuterLower {R : ℝ} (hR : 1 < R) :
    ‖hankelOuterLower R‖ = hankelOuterRadius R := by
  have hR' := one_lt_hankelOuterRadius hR
  have hs := rayCircleDist_sq (θ := -hankelRayAngle) hR'
  have hre : (hankelOuterLower R).re =
      1 + rayCircleDist (hankelOuterRadius R) (-hankelRayAngle) * Real.cos hankelRayAngle := by
    simp [hankelOuterLower, exp_mul_I, cos_ofReal_re, sin_ofReal_re, Real.cos_neg]
  have him : (hankelOuterLower R).im =
      -(rayCircleDist (hankelOuterRadius R) (-hankelRayAngle) * Real.sin hankelRayAngle) := by
    simp [hankelOuterLower, exp_mul_I, cos_ofReal_im, sin_ofReal_im, Real.sin_neg]
  have hsq : ‖hankelOuterLower R‖ ^ 2 = hankelOuterRadius R ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply, hre, him]
    have := Real.sin_sq_add_cos_sq hankelRayAngle
    nlinarith
  exact (sq_eq_sq₀ (norm_nonneg _) (by linarith [one_lt_hankelOuterRadius hR])).1 hsq

end TauCeti
