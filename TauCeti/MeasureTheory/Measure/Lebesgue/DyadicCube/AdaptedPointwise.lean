/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube.AdaptedAverage
public import TauCeti.MeasureTheory.Integral.Lebesgue.Norm

/-!
# Pointwise bound for the adapted dyadic differences

If `b : (ι → ℝ) → ℂ` is locally integrable and `δ ≤ (b x).re` almost everywhere for some
`δ > 0`, the squared size of the adapted difference `D_k^b f` is controlled by the squared
sizes of `D_k(b f)` and of `E_{k+1}(b f) * D_k b`.

This bound is the pointwise step towards the `L²` estimate
`Σ_k ‖D_k^b f‖²₂ ≤ C (‖b‖²_∞ δ⁻² + ‖b‖⁴_∞ δ⁻⁴) ‖f‖²₂` for the adapted square function: after
integration, the first term on the right is handled by the orthogonality of the
dyadic differences, and the second by the dyadic Carleson embedding.

## Main results

* `TauCeti.enorm_adaptedDyadicDifference_sq_le`: the pointwise bound
  `‖D_k^b f x‖ₑ ^ 2` is at most
  `2 δ⁻² ‖D_k(b f) x‖ₑ ^ 2 + 2 δ⁻⁴ ‖E_{k+1}(b f) x‖ₑ ^ 2 ‖D_k b x‖ₑ ^ 2`.

## References

* A. McIntosh and Y. Meyer, *Algèbres d'opérateurs définis par des intégrales singulières*,
  C. R. Acad. Sci. Paris 301 (1985), 395–397.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- **Pointwise bound for `‖D_k^b f‖ₑ²`.** If `b` is locally integrable and `δ ≤ (b x).re`
almost everywhere, for `0 < δ`, then
`‖D_k^b f x‖ₑ ^ 2` is at most
`2 δ⁻² ‖D_k(b f) x‖ₑ ^ 2 +
2 δ⁻⁴ ‖E_{k+1}(b f) x‖ₑ ^ 2 ‖D_k b x‖ₑ ^ 2`. -/
theorem enorm_adaptedDyadicDifference_sq_le {b : (ι → ℝ) → ℂ}
    (hb_loc : LocallyIntegrable b volume) {δ : ℝ} (hδ : 0 < δ)
    (hb_re : ∀ᵐ x, δ ≤ (b x).re)
    (f : (ι → ℝ) → ℂ) (k : ℤ) (x : ι → ℝ) :
    ‖adaptedDyadicDifference b k f x‖ₑ ^ 2 ≤
      2 * ENNReal.ofReal δ⁻¹ ^ 2 * ‖dyadicDifference k (fun y ↦ b y * f y) x‖ₑ ^ 2 +
        2 * ENNReal.ofReal δ⁻¹ ^ 4 *
          (‖dyadicExpectation (k + 1) (fun y ↦ b y * f y) x‖ₑ ^ 2 *
            ‖dyadicDifference k b x‖ₑ ^ 2) := by
  have h1 : δ ≤ ‖dyadicExpectation k b x‖ :=
    le_norm_dyadicExpectation_of_accretive hb_loc hb_re k x
  have h2 : δ ≤ ‖dyadicExpectation (k + 1) b x‖ :=
    le_norm_dyadicExpectation_of_accretive hb_loc hb_re (k + 1) x
  rw [adaptedDyadicDifference_eq_sub (norm_pos_iff.1 (hδ.trans_le h1))
    (norm_pos_iff.1 (hδ.trans_le h2)) f]
  set u := dyadicDifference k (fun y ↦ b y * f y) x
  set v := dyadicExpectation (k + 1) (fun y ↦ b y * f y) x * dyadicDifference k b x
  have hu : ‖u / dyadicExpectation k b x‖ ≤ δ⁻¹ * ‖u‖ := by
    rw [norm_div, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ h1) (norm_nonneg _)
  have hv : ‖v / (dyadicExpectation k b x * dyadicExpectation (k + 1) b x)‖ ≤
      δ⁻¹ ^ 2 * ‖v‖ := by
    rw [norm_div, norm_mul, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [sq, ← mul_inv, norm_mul]
    exact inv_anti₀ (mul_pos hδ hδ) (mul_le_mul h1 h2 hδ.le (norm_nonneg _))
  have hreal : ‖u / dyadicExpectation k b x -
        v / (dyadicExpectation k b x * dyadicExpectation (k + 1) b x)‖ ^ 2 ≤
      2 * δ⁻¹ ^ 2 * ‖u‖ ^ 2 + 2 * δ⁻¹ ^ 4 * ‖v‖ ^ 2 := by
    have htri := (norm_sub_le _ _).trans (add_le_add hu hv)
    calc _ ≤ (δ⁻¹ * ‖u‖ + δ⁻¹ ^ 2 * ‖v‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ 2 * (δ⁻¹ * ‖u‖) ^ 2 + 2 * (δ⁻¹ ^ 2 * ‖v‖) ^ 2 := by
          rw [← mul_add]
          exact add_sq_le
      _ = _ := by ring
  have hofReal :
      ENNReal.ofReal (2 * δ⁻¹ ^ 2 * ‖u‖ ^ 2 + 2 * δ⁻¹ ^ 4 * ‖v‖ ^ 2) =
        2 * ENNReal.ofReal δ⁻¹ ^ 2 * ‖u‖ₑ ^ 2 +
          2 * ENNReal.ofReal δ⁻¹ ^ 4 *
            (‖dyadicExpectation (k + 1) (fun y ↦ b y * f y) x‖ₑ ^ 2 *
              ‖dyadicDifference k b x‖ₑ ^ 2) := by
    simp [ENNReal.ofReal_add, ENNReal.ofReal_mul, ENNReal.ofReal_pow, hδ.le, v, mul_pow,
      ← ofReal_norm, enorm_mul, mul_assoc, mul_left_comm]
  rw [← hofReal, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal hreal

end TauCeti
