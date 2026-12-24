/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube.SquareFunction
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

/-! # Use test -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Differences below the level of a cube only see the function on that cube. -/
theorem dyadicDifference_indicator_dyadicCube {k K : ℤ} (hk : k < K) (m : ι → ℤ)
    (f : (ι → ℝ) → E) {x : ι → ℝ} (hx : x ∈ dyadicCube K m) :
    dyadicDifference k ((dyadicCube K m).indicator f) x = dyadicDifference k f x := by
  have h {j : ℤ} (hj : j ≤ K) :
      dyadicExpectation j ((dyadicCube K m).indicator f) x = dyadicExpectation j f x := by
    have hsub := dyadicCube_subset_dyadicCube hj (mem_dyadicCube_dyadicIndex j x)
    rw [mem_dyadicCube.1 hx] at hsub
    rw [dyadicExpectation_def, dyadicExpectation_def, setAverage_eq, setAverage_eq,
      setIntegral_congr_fun (measurableSet_dyadicCube _ _)
        fun y hy ↦ indicator_of_mem (hsub hy) f]
  rw [dyadicDifference_def, dyadicDifference_def, h hk.le, h (Int.add_one_le_iff.2 hk)]

/-- The Carleson packing of the squared differences: the case of a cube. -/
theorem tsum_setLIntegral_dyadicDifference_sq_le (K : ℤ) (m : ι → ℤ) {f : (ι → ℝ) → E}
    (hf : AEStronglyMeasurable f (volume.restrict (dyadicCube K m))) :
    ∑' k : Set.Iio K, ∫⁻ x in dyadicCube K m, ‖dyadicDifference k f x‖ₑ ^ 2 ≤
      ∫⁻ x in dyadicCube K m, ‖f x‖ₑ ^ 2 := by
  have hQ := measurableSet_dyadicCube K m
  set g := (dyadicCube K m).indicator f
  calc ∑' k : Set.Iio K, ∫⁻ x in dyadicCube K m, ‖dyadicDifference k f x‖ₑ ^ 2
      ≤ ∑' k : Set.Iio K, eLpNorm (dyadicDifference k g) 2 volume ^ 2 := by
        refine tsum_le_tsum fun k ↦ ?_
        rw [eLpNorm_two_sq_eq_lintegral
          (stronglyMeasurable_dyadicDifference k.val g).aestronglyMeasurable,
          setLIntegral_congr_fun hQ fun x hx ↦ by
            rw [← dyadicDifference_indicator_dyadicCube k.property m f hx]]
        exact setLIntegral_le_lintegral _ _
    _ ≤ ∑' k : ℤ, eLpNorm (dyadicDifference k g) 2 volume ^ 2 :=
        tsum_comp_le_tsum_of_injective (f := fun k : Set.Iio K ↦ (k : ℤ)) Subtype.val_injective
          fun k ↦ eLpNorm (dyadicDifference k g) 2 volume ^ 2
    _ ≤ eLpNorm g 2 volume ^ 2 := tsum_eLpNorm_dyadicDifference_sq_le g
    _ = ∫⁻ x in dyadicCube K m, ‖f x‖ₑ ^ 2 := by
        rw [eLpNorm_indicator_eq_eLpNorm_restrict hQ.nullMeasurableSet,
          eLpNorm_two_sq_eq_lintegral hf]

/-- Complex-valued functions are covered. -/
example [Nonempty ι] {f : (ι → ℝ) → ℂ} (hf : MemLp f 2 volume) :
    ∑' k : ℤ, eLpNorm (dyadicDifference k f) 2 volume ^ 2 = eLpNorm f 2 volume ^ 2 :=
  hf.tsum_eLpNorm_dyadicDifference_sq

end TauCeti
