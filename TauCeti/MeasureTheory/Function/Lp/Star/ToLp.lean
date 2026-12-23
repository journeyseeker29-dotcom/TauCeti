/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# The star of the `Lᵖ` class of a function

For a function `f` in `Lᵖ` with values in a normed star group, the pointwise involution on `Lp`
sends the class of `f` to the class of `star f`. To identify the star of the class of `f` with the
class of a given function `g` equal to `star f` almost everywhere, combine this with
`MeasureTheory.MemLp.toLp_congr`.

## Main declarations

* `MeasureTheory.MemLp.star_toLp`: `star (hf.toLp f) = hf.star.toLp (star f)`.
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {α R : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
  [NormedAddCommGroup R] [StarAddMonoid R] [NormedStarGroup R]

/-- The star of the `Lᵖ` class of `f` is the `Lᵖ` class of `star f`. -/
theorem MemLp.star_toLp {f : α → R} (hf : MemLp f p μ) :
    star (hf.toLp f) = hf.star.toLp (star f) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (hf.toLp f), hf.coeFn_toLp, hf.star.coeFn_toLp] with x h₁ h₂ h₃
  rw [h₁, Pi.star_apply, h₂, h₃, Pi.star_apply]

end MeasureTheory
