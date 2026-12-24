/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The power bound for the Haar measure of closed balls, with a real exponent

An additive Haar measure `μ` on a real normed space of finite dimension `n` satisfies
`μ (closedBall x r) ≤ μ (ball 0 1) * r ^ n`. This file states it with `r ^ n` a power with a real
exponent inside `ENNReal.ofReal` (`MeasureTheory.Measure.addHaar_closedBall_le_mul_ofReal_rpow`),
the form in which the estimates of integrals against a standard kernel
(`TauCeti.IsStandardKernel`) assume the growth of the measure.
-/

public section

open Metric Module

namespace MeasureTheory.Measure

/-- An additive Haar measure `μ` on a real normed space of finite dimension `n` satisfies
`μ (closedBall x r) ≤ μ (ball 0 1) * r ^ n` for every centre `x` and every `r > 0`, with `n` as a
real exponent. See `MeasureTheory.Measure.addHaar_closedBall_le_mul_rpow` for the form with
`ENNReal.ofReal r ^ n`, for all real `r`. -/
theorem addHaar_closedBall_le_mul_ofReal_rpow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (x : E) (r : ℝ) (hr : 0 < r) : μ (closedBall x r) ≤
      (μ (ball 0 1)).toNNReal * ENNReal.ofReal (r ^ (finrank ℝ E : ℝ)) := by
  refine (μ.addHaar_closedBall_le_mul_rpow x r).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_pos hr, NNReal.coe_natCast]

end MeasureTheory.Measure
