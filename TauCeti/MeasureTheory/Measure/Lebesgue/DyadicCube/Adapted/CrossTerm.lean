/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube.Adapted.Pointwise
public import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube.Packing
public import TauCeti.MeasureTheory.Integral.DyadicMaximalFunction.CarlesonEmbedding

/-!
# The cross term in the adapted dyadic square function

For `b, f : (ι → ℝ) → ℂ` with `b` almost everywhere strongly measurable and bounded almost
everywhere, the cross term `∑_k ∫⁻ ‖E_{k+1}(b f)‖ₑ ^ 2 ‖D_k b‖ₑ ^ 2` is controlled by the
dyadic Carleson embedding, applied to the weights
`a(j, m) = ∫⁻ x in dyadicCube j m, ‖D_{j-1} b x‖ₑ ^ 2`, which satisfy the Carleson packing
condition.

## Main results

* `TauCeti.tsum_lintegral_enorm_dyadicExpectation_mul_dyadicDifference_sq_le`: the bound
  `4 M ^ 4 ∫⁻ ‖f‖ₑ ^ 2` for the cross term.

## References

* A. McIntosh and Y. Meyer, *Algèbres d'opérateurs définis par des intégrales singulières*,
  C. R. Acad. Sci. Paris 301 (1985), 395–397.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- On each cube of level `k + 1`, `E_{k+1}(b f)` is the average of `b f` over that cube, so
the integral of `‖E_{k+1}(b f)‖ₑ ^ 2 ‖D_k b‖ₑ ^ 2` over the cube is that squared norm times
the weight `∫⁻ ‖D_k b‖ₑ ^ 2` of the cube. Summing over the cubes of the level gives the bound. -/
private theorem lintegral_enorm_dyadicExpectation_mul_dyadicDifference_sq_le
    (b f : (ι → ℝ) → ℂ) (k : ℤ) :
    ∫⁻ x, ‖dyadicExpectation (k + 1) (fun y ↦ b y * f y) x‖ₑ ^ 2 *
        ‖dyadicDifference k b x‖ₑ ^ 2 ≤
      ∑' m : ι → ℤ, (∫⁻ x in dyadicCube (k + 1) m, ‖dyadicDifference k b x‖ₑ ^ 2) *
        ‖⨍ y in dyadicCube (k + 1) m, b y * f y ∂volume‖ₑ ^ 2 := by
  rw [lintegral_eq_tsum_dyadicCube (k + 1)]
  refine tsum_le_tsum fun m ↦ le_of_eq ?_
  calc ∫⁻ x in dyadicCube (k + 1) m,
        ‖dyadicExpectation (k + 1) (fun y ↦ b y * f y) x‖ₑ ^ 2 *
          ‖dyadicDifference k b x‖ₑ ^ 2
      = ∫⁻ x in dyadicCube (k + 1) m,
          ‖⨍ y in dyadicCube (k + 1) m, b y * f y ∂volume‖ₑ ^ 2 *
            ‖dyadicDifference k b x‖ₑ ^ 2 := by
        refine setLIntegral_congr_fun (measurableSet_dyadicCube (k + 1) m) fun x hx ↦ ?_
        rw [dyadicExpectation_eq_setAverage hx]
    _ = ‖⨍ y in dyadicCube (k + 1) m, b y * f y ∂volume‖ₑ ^ 2 *
          ∫⁻ x in dyadicCube (k + 1) m, ‖dyadicDifference k b x‖ₑ ^ 2 :=
        lintegral_const_mul' _ _ (ENNReal.pow_ne_top eNorm_ne_top)
    _ = _ := mul_comm _ _

/-- **The cross term in the adapted dyadic square function.** Let `b : (ι → ℝ) → ℂ` be
almost everywhere strongly measurable with `‖b x‖ ≤ M` almost everywhere, and let
`f : (ι → ℝ) → ℂ`. Then
`∑' k, ∫⁻ x, ‖E_{k+1}(b f) x‖ₑ ^ 2 ‖D_k b x‖ₑ ^ 2 ≤ 4 M ^ 4 ∫⁻ x, ‖f x‖ₑ ^ 2`. -/
theorem tsum_lintegral_enorm_dyadicExpectation_mul_dyadicDifference_sq_le
    {b f : (ι → ℝ) → ℂ} (hb : AEStronglyMeasurable b volume)
    {M : ℝ} (hb_norm : ∀ᵐ x, ‖b x‖ ≤ M) :
    ∑' k : ℤ, ∫⁻ x,
        ‖dyadicExpectation (k + 1) (fun y ↦ b y * f y) x‖ₑ ^ 2 *
          ‖dyadicDifference k b x‖ₑ ^ 2 ≤
      4 * ENNReal.ofReal M ^ 4 * ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  let a : ℤ × (ι → ℤ) → ℝ≥0∞ := fun q ↦
    ∫⁻ x in dyadicCube q.1 q.2, ‖dyadicDifference (q.1 - 1) b x‖ₑ ^ 2
  -- The weights `a` satisfy the Carleson packing condition, so the `L²` embedding applies.
  have hcarleson : ∑' q : ℤ × (ι → ℤ),
      a q * ‖⨍ x in dyadicCube q.1 q.2, b x * f x ∂volume‖ₑ ^ 2 ≤
      4 * ENNReal.ofReal M ^ 2 * ∫⁻ x, ‖b x * f x‖ₑ ^ 2 :=
    tsum_mul_enorm_setAverage_sq_le (a := a) (A := ENNReal.ofReal M ^ 2)
      (fun k m ↦ tsum_setLIntegral_enorm_dyadicDifference_sq_le_mul_volume hb hb_norm k m)
      (fun x ↦ b x * f x)
  -- Split each level into its cubes, reindex `j = k + 1`, and combine the two sums.
  have hrewrite : ∑' k : ℤ, ∫⁻ x,
        ‖dyadicExpectation (k + 1) (fun y ↦ b y * f y) x‖ₑ ^ 2 *
          ‖dyadicDifference k b x‖ₑ ^ 2 ≤
      ∑' q : ℤ × (ι → ℤ),
        a q * ‖⨍ x in dyadicCube q.1 q.2, b x * f x ∂volume‖ₑ ^ 2 := by
    calc _ ≤ ∑' k : ℤ, ∑' m : ι → ℤ,
            a (k + 1, m) * ‖⨍ x in dyadicCube (k + 1) m, b x * f x ∂volume‖ₑ ^ 2 := by
          refine tsum_le_tsum fun k ↦
            (lintegral_enorm_dyadicExpectation_mul_dyadicDifference_sq_le b f k).trans_eq
              (tsum_congr fun m ↦ ?_)
          simp [a]
      _ = ∑' j : ℤ, ∑' m : ι → ℤ,
            a (j, m) * ‖⨍ x in dyadicCube j m, b x * f x ∂volume‖ₑ ^ 2 :=
          (Equiv.addRight (1 : ℤ)).tsum_eq fun j ↦
            ∑' m : ι → ℤ,
              a (j, m) * ‖⨍ x in dyadicCube j m, b x * f x ∂volume‖ₑ ^ 2
      _ = ∑' q : ℤ × (ι → ℤ),
            a q * ‖⨍ x in dyadicCube q.1 q.2, b x * f x ∂volume‖ₑ ^ 2 :=
          (tsum_prod' (f := fun q : ℤ × (ι → ℤ) ↦
            a q * ‖⨍ x in dyadicCube q.1 q.2, b x * f x ∂volume‖ₑ ^ 2)).symm
  calc _ ≤ 4 * ENNReal.ofReal M ^ 2 * ∫⁻ x, ‖b x * f x‖ₑ ^ 2 := hrewrite.trans hcarleson
    _ ≤ 4 * ENNReal.ofReal M ^ 2 * (ENNReal.ofReal M ^ 2 * ∫⁻ x, ‖f x‖ₑ ^ 2) :=
        mul_le_mul' le_rfl (lintegral_eNorm_mul_sq_le hb_norm)
    _ = 4 * ENNReal.ofReal M ^ 4 * ∫⁻ x, ‖f x‖ₑ ^ 2 := by ring

end TauCeti
