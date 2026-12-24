/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TauCeti.MeasureTheory.Measure.Doubling

/-!
# Additive Haar measures are doubling

## Main result

* `TauCeti.isDoubling_two_pow_finrank`: an additive Haar measure on a real normed space of finite
  dimension `n` is doubling with constant `2ⁿ`.
-/

public section

open MeasureTheory Module

namespace TauCeti

/-- An additive Haar measure on a real normed space of finite dimension `n` is doubling with
constant `2ⁿ`. -/
theorem isDoubling_two_pow_finrank {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] : IsDoubling μ (2 ^ finrank ℝ E) := by
  refine isDoubling_iff.2 fun x r ↦ ?_
  rw [Measure.addHaar_ball_mul_of_pos μ x two_pos r, Measure.addHaar_ball_center μ x r,
    ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, ENNReal.coe_pow, ENNReal.coe_ofNat]

end TauCeti
