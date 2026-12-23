/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.OperatorMonotone.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import TauCeti.Analysis.Matrix.OperatorMonotone.BendatSherman
import TauCeti.Analysis.Matrix.OperatorMonotone.HalfLine
import TauCeti.Analysis.Matrix.OperatorMonotone.Inverse
import TauCeti.Analysis.Matrix.OperatorMonotone.Rpow
import TauCeti.Analysis.Matrix.OperatorPerspective

/-!
# The operator monotone and the operator convex powers

This file determines the exponents `r` for which `t ↦ t ^ r` is operator monotone, and those for
which it is operator convex, on the positive half-line: the ranges are `[0, 1]` and
`[-1, 0] ∪ [1, 2]`. The scalar function is monotone for every `r ≥ 0` and convex for every
`r ∉ (0, 1)`, so both notions are strictly stronger than their scalar versions.

## Main results

* `TauCeti.isOperatorMonotoneOn_rpow_iff`: `t ↦ t ^ r` is operator monotone on `(0, ∞)` iff
  `r ∈ [0, 1]`.
* `TauCeti.isOperatorConvexOn_rpow`: for `r ∈ [1, 2]`, `t ↦ t ^ r` is operator convex on `[0, ∞)`.
* `TauCeti.isOperatorConvexOn_rpow_iff`: `t ↦ t ^ r` is operator convex on `(0, ∞)` iff
  `r ∈ [-1, 0] ∪ [1, 2]`.

## The argument

An operator monotone function on a half-line is concave, which excludes `r > 1` from the monotone
range. The Bendat–Sherman criterion turns operator monotonicity of `t ^ (r - 1)` into operator
convexity of `t ^ r` for `r ∈ [1, 2]`. The transpose of `t ^ r` is `t ^ (1 - r)`, so the convex
range is symmetric under `r ↦ 1 - r`, and it remains to exclude `r < -1`. There `-t ^ r` is operator
concave and bounded below on `[1, ∞)`, hence operator monotone, and so is its negative inverse
`t ^ (-r)`, although `-r > 1`.

## References

* R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics 169, Springer (1997),
  Theorem V.2.10 and Exercise V.2.11, p. 123, and Problem V.5.4, p. 147.
-/

public section

open Set

namespace TauCeti

variable {r : ℝ}

/-- If `t ↦ t ^ r` is operator monotone on `[1, ∞)`, then `r ≤ 1`. -/
private theorem le_one_of_isOperatorMonotoneOn_rpow
    (h : IsOperatorMonotoneOn (fun x ↦ x ^ r) (Ici 1)) : r ≤ 1 := by
  by_contra! hr
  -- `t ^ r` would be concave on `[1, ∞)`, but it is strictly convex
  have hc := (h.isOperatorConcaveOn (isUpperSet_Ici 1)).concaveOn (convex_Ici 1)
  have h2 : (2 : ℝ) ∈ Ici 1 := one_le_two
  exact ((strictConvexOn_rpow hr).2 zero_le_one zero_le_two one_lt_two.ne one_half_pos one_half_pos
    (add_halves 1)).not_ge (hc.2 self_mem_Ici h2 one_half_pos.le one_half_pos.le (add_halves 1))

/-- **The operator monotone powers.** For real `r`, `t ↦ t ^ r` is operator monotone on `(0, ∞)`
iff `0 ≤ r ≤ 1` (Bhatia, Theorem V.2.10). -/
theorem isOperatorMonotoneOn_rpow_iff :
    IsOperatorMonotoneOn (fun x ↦ x ^ r) (Ioi 0) ↔ r ∈ Icc (0 : ℝ) 1 := by
  refine ⟨fun h ↦ ⟨?_, le_one_of_isOperatorMonotoneOn_rpow
    (h.mono fun x hx ↦ zero_lt_one.trans_le hx)⟩,
    fun hr ↦ (isOperatorMonotoneOn_rpow hr).mono Ioi_subset_Ici_self⟩
  by_contra! hr
  have h12 := h.monotoneOn (mem_Ioi.2 one_pos) (mem_Ioi.2 two_pos) one_le_two
  simp only [Real.one_rpow] at h12
  exact (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hr).not_ge h12

/-- For `1 ≤ r ≤ 2`, the power `t ↦ t ^ r` is operator convex on `[0, ∞)`. -/
theorem isOperatorConvexOn_rpow (hr : r ∈ Icc (1 : ℝ) 2) :
    IsOperatorConvexOn (fun x ↦ x ^ r) (Ici 0) :=
  ((isOperatorConvexOn_Ici_iff
    (Real.continuous_rpow_const (zero_le_one.trans hr.1)).continuousOn).2
    ((isOperatorMonotoneOn_rpow_iff.2 ⟨sub_nonneg.2 hr.1, by linarith [hr.2]⟩).congr
      fun _ hx ↦ Real.rpow_sub_one (ne_of_gt hx) r)).1

/-- If `t ↦ t ^ r` is operator convex on `(0, ∞)`, then so is its transpose `t ↦ t ^ (1 - r)`. -/
private theorem IsOperatorConvexOn.rpow_one_sub
    (h : IsOperatorConvexOn (fun x ↦ x ^ r) (Ioi 0)) :
    IsOperatorConvexOn (fun x ↦ x ^ (1 - r)) (Ioi 0) := by
  rcases eq_or_ne r 1 with rfl | hr
  · simp
  have htr : (fun x : ℝ ↦ x ^ (1 - r)) = fun x ↦ x * x⁻¹ ^ r := by
    ext x
    rcases eq_or_ne x 0 with rfl | hx
    · simp [Real.zero_rpow (sub_ne_zero.2 hr.symm)]
    · rw [← Real.rpow_neg_eq_inv_rpow, sub_eq_neg_add, Real.rpow_add_one hx, mul_comm]
  rw [htr]
  exact isOperatorConvexOn_mul_comp_inv_iff.2 h

/-- If `t ↦ t ^ r` is operator convex on `(0, ∞)`, then `-1 ≤ r`. -/
private theorem neg_one_le_of_isOperatorConvexOn_rpow
    (h : IsOperatorConvexOn (fun x ↦ x ^ r) (Ioi 0)) : -1 ≤ r := by
  by_contra! hr
  have hpos : ∀ x ∈ Ici (1 : ℝ), 0 < x := fun x hx ↦ zero_lt_one.trans_le hx
  -- on `[1, ∞)` the operator concave `-t ^ r` is at least `-1`, hence operator monotone
  have hneg : IsOperatorMonotoneOn (fun x ↦ -x ^ r) (Ici 1) :=
    (isOperatorConcaveOn_neg_iff.2 (h.mono hpos)).isOperatorMonotoneOn (isUpperSet_Ici 1)
      ⟨-1, forall_mem_image.2 fun x hx ↦
        neg_le_neg (Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith))⟩
  -- and so is `t ^ (-r) = -(-t ^ r)⁻¹`
  have hinv := isOperatorMonotoneOn_neg_inv_Ioi.neg_comp_neg.comp hneg
    fun x hx ↦ by simpa using Real.rpow_pos_of_pos (hpos x hx) r
  have := le_one_of_isOperatorMonotoneOn_rpow (r := -r)
    (hinv.congr fun x hx ↦ by simp [Real.rpow_neg (hpos x hx).le])
  linarith

/-- **The operator convex powers.** For real `r`, `t ↦ t ^ r` is operator convex on `(0, ∞)` iff
`-1 ≤ r ≤ 0` or `1 ≤ r ≤ 2` (Bhatia, Exercise V.2.11 and Problem V.5.4). -/
theorem isOperatorConvexOn_rpow_iff :
    IsOperatorConvexOn (fun x ↦ x ^ r) (Ioi 0) ↔ r ∈ Icc (-1 : ℝ) 0 ∪ Icc 1 2 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h1 := neg_one_le_of_isOperatorConvexOn_rpow h
    have h2 := neg_one_le_of_isOperatorConvexOn_rpow h.rpow_one_sub
    rcases le_or_gt r 0 with hr0 | hr0
    · exact .inl ⟨h1, hr0⟩
    refine .inr ⟨?_, by linarith⟩
    by_contra! hr1
    -- for `0 < r < 1` the scalar function is strictly concave
    exact ((Real.strictConcaveOn_rpow hr0 hr1).2 zero_le_one zero_le_two one_lt_two.ne one_half_pos
      one_half_pos (add_halves 1)).not_ge ((h.convexOn (convex_Ioi 0)).2 (mem_Ioi.2 one_pos)
        (mem_Ioi.2 two_pos) one_half_pos.le one_half_pos.le (add_halves 1))
  · rintro (hr | hr)
    · have h : IsOperatorConvexOn (fun x ↦ x ^ (1 - r)) (Ioi 0) :=
        (isOperatorConvexOn_rpow ⟨by linarith [hr.2], by linarith [hr.1]⟩).mono Ioi_subset_Ici_self
      simpa only [sub_sub_cancel] using h.rpow_one_sub
    · exact (isOperatorConvexOn_rpow hr).mono Ioi_subset_Ici_self

end TauCeti
