/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube.AdaptedAverage

/-!
# Pointwise bound for the adapted dyadic differences

If `b : (ι → ℝ) → ℂ` is locally integrable and `δ ≤ (b x).re` almost everywhere for some
`δ > 0`, the squared size of the adapted difference `D_k^b f` is controlled by the squared
sizes of `D_k(b f)` and of `E_{k+1}(b f) * D_k b`.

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
  have hint (j : ℤ) : IntegrableOn b (dyadicCube j (dyadicIndex j x)) volume :=
    (hb_loc.integrableOn_isCompact (isCompact_closedBall _ _)).mono_set
      (dyadicCube_subset_closedBall _ _)
  have h1 : δ ≤ ‖dyadicExpectation k b x‖ :=
    le_norm_dyadicExpectation_of_accretive (hint k) (ae_restrict_of_ae hb_re)
  have h2 : δ ≤ ‖dyadicExpectation (k + 1) b x‖ :=
    le_norm_dyadicExpectation_of_accretive (hint (k + 1)) (ae_restrict_of_ae hb_re)
  rw [adaptedDyadicDifference_eq_dyadicDifference_div_sub (norm_pos_iff.1 (hδ.trans_le h1))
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
          nlinarith [sq_nonneg (δ⁻¹ * ‖u‖ - δ⁻¹ ^ 2 * ‖v‖)]
      _ = _ := by ring
  rw [← ofReal_norm, ← ofReal_norm u,
    show ‖dyadicExpectation (k + 1) (fun y ↦ b y * f y) x‖ₑ ^ 2 *
      ‖dyadicDifference k b x‖ₑ ^ 2 =
      ENNReal.ofReal ‖v‖ ^ 2 by
        rw [← mul_pow, ← eNorm_mul, ← ofReal_norm],
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (inv_nonneg.2 hδ.le),
    ← ENNReal.ofReal_pow (inv_nonneg.2 hδ.le), ← ENNReal.ofReal_ofNat (n := 2),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal hreal

/-- **Pointwise `L²` multiplication bound**: if `‖b x‖ ≤ M` almost everywhere, then
`∫⁻ x, ‖b x * f x‖ₑ ^ 2 ≤ M ^ 2 * ∫⁻ x, ‖f x‖ₑ ^ 2`. -/
theorem lintegral_eNorm_mul_sq_le {b f : (ι → ℝ) → ℂ} {M : ℝ}
    (hb_norm : ∀ᵐ x, ‖b x‖ ≤ M) :
    ∫⁻ x, ‖b x * f x‖ₑ ^ 2 ≤ ENNReal.ofReal M ^ 2 * ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  calc ∫⁻ x, ‖b x * f x‖ₑ ^ 2
      ≤ ∫⁻ x, ENNReal.ofReal M ^ 2 * ‖f x‖ₑ ^ 2 := by
        refine lintegral_mono_ae ?_
        filter_upwards [hb_norm] with x hx
        rw [eNorm_mul, mul_pow]
        exact mul_le_mul' (pow_le_pow_left₀ (by positivity)
          (ofReal_norm (b x) ▸ ENNReal.ofReal_le_ofReal hx) 2) le_rfl
    _ = ENNReal.ofReal M ^ 2 * ∫⁻ x, ‖f x‖ₑ ^ 2 := lintegral_const_mul' _ _ (by simp)

/-- If `b` is locally integrable with `‖b x‖ ≤ M` almost everywhere and `f` is locally
integrable, then `b * f` is locally integrable. -/
theorem locallyIntegrable_mul_of_ae_norm_le {b f : (ι → ℝ) → ℂ} {M : ℝ}
    (hb_loc : LocallyIntegrable b volume) (hb_norm : ∀ᵐ x, ‖b x‖ ≤ M)
    (hf_loc : LocallyIntegrable f volume) :
    LocallyIntegrable (fun y ↦ b y * f y) volume := fun x ↦ by
  obtain ⟨s, hs, hfs⟩ := hf_loc x
  refine ⟨s, hs, (hfs.norm.const_mul M).mono'
    (hb_loc.aestronglyMeasurable.mul hf_loc.aestronglyMeasurable).restrict ?_⟩
  filter_upwards [ae_restrict_of_ae hb_norm] with y hy
  rw [norm_mul]
  exact mul_le_mul hy le_rfl (norm_nonneg _) ((norm_nonneg _).trans hy)

end TauCeti
