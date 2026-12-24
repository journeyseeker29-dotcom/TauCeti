/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Topology.Algebra.Group.Order
import TauCeti.Topology.Algebra.Order.Group

/-!
# One-sided derivatives as limits of difference quotients at zero

`HasDerivWithinAt.tendsto_slope_zero_right` and `HasDerivWithinAt.tendsto_slope_zero_left`: a right
(left) derivative at `x` is the limit of `t⁻¹ • (f (x + t) - f x)` as `t → 0⁺` (`t → 0⁻`), for a
function on a nontrivially normed field that is an ordered additive group. Mathlib's
`HasDerivAt.tendsto_slope_zero_right` and `HasDerivAt.tendsto_slope_zero_left` need a derivative
from both sides.
-/

public section

open Filter Set Topology

variable {𝕜 F : Type*} [NontriviallyNormedField 𝕜] [PartialOrder 𝕜] [IsOrderedAddMonoid 𝕜]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : 𝕜 → F} {f' : F} {x : 𝕜}

/-- If `f` has the right derivative `f'` at a point `x` of a nontrivially normed field that is an
ordered additive group, then `t⁻¹ • (f (x + t) - f x)` tends to `f'` as `t → 0⁺`. -/
theorem HasDerivWithinAt.tendsto_slope_zero_right (h : HasDerivWithinAt f f' (Ioi x) x) :
    Tendsto (fun t ↦ t⁻¹ • (f (x + t) - f x)) (𝓝[>] 0) (𝓝 f') := by
  simpa only [Function.comp_def, slope_def_module, add_sub_cancel_left] using
    ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 h).comp
      (TauCeti.tendsto_const_add_nhdsGT_zero x)

/-- If `f` has the left derivative `f'` at a point `x` of a nontrivially normed field that is an
ordered additive group, then `t⁻¹ • (f (x + t) - f x)` tends to `f'` as `t → 0⁻`. -/
theorem HasDerivWithinAt.tendsto_slope_zero_left (h : HasDerivWithinAt f f' (Iio x) x) :
    Tendsto (fun t ↦ t⁻¹ • (f (x + t) - f x)) (𝓝[<] 0) (𝓝 f') := by
  have hx : Tendsto (x + ·) (𝓝[<] 0) (𝓝[<] x) := by
    simpa only [add_zero] using (map_add_left_nhdsLT (c := x) (a := 0)).le
  simpa only [Function.comp_def, slope_def_module, add_sub_cancel_left] using
    ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).1 h).comp hx
