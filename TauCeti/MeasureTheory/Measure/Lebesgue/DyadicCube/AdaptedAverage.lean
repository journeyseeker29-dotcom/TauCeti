/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube.Average

/-!
# Adapted dyadic averages and differences

For `b, f : (ι → ℝ) → ℂ`, the **level-`k` adapted dyadic average** of `f` with respect to
`b` is `E_k^b f = E_k(b f) / E_k b`, and the **level-`k` adapted dyadic difference** is
`D_k^b f = E_k^b f - E_{k+1}^b f`.

## Main results

* `TauCeti.adaptedDyadicAverage`, `TauCeti.adaptedDyadicDifference`: the adapted averages and
  differences.
* `TauCeti.le_re_dyadicExpectation_of_accretive`, `TauCeti.le_norm_dyadicExpectation_of_accretive`:
  if `δ ≤ (b x).re` almost everywhere, then `δ ≤ (E_k b x).re` and `δ ≤ ‖E_k b x‖`.
* `TauCeti.adaptedDyadicDifference_eq_sub`: the splitting
  `D_k^b f = D_k(b f) / E_k b - E_{k+1}(b f) * D_k b / (E_k b * E_{k+1} b)`.
* `TauCeti.eNorm_adaptedDyadicDifference_sq_le`: the pointwise bound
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

/-- The **level-`k` adapted dyadic average** of `f : (ι → ℝ) → ℂ` with respect to `b`:
`E_k^b f = E_k(b f) / E_k b`. -/
noncomputable def adaptedDyadicAverage (b : (ι → ℝ) → ℂ) (k : ℤ) (f : (ι → ℝ) → ℂ)
    (x : ι → ℝ) : ℂ :=
  dyadicExpectation k (fun y ↦ b y * f y) x / dyadicExpectation k b x

/-- The **level-`k` adapted dyadic difference** `D_k^b f = E_k^b f - E_{k+1}^b f`. -/
noncomputable def adaptedDyadicDifference (b : (ι → ℝ) → ℂ) (k : ℤ) (f : (ι → ℝ) → ℂ)
    (x : ι → ℝ) : ℂ :=
  adaptedDyadicAverage b k f x - adaptedDyadicAverage b (k + 1) f x

@[simp]
theorem adaptedDyadicAverage_zero (b : (ι → ℝ) → ℂ) (k : ℤ) (x : ι → ℝ) :
    adaptedDyadicAverage b k 0 x = 0 := by
  simp [adaptedDyadicAverage]

@[simp]
theorem adaptedDyadicDifference_zero (b : (ι → ℝ) → ℂ) (k : ℤ) (x : ι → ℝ) :
    adaptedDyadicDifference b k 0 x = 0 := by
  simp [adaptedDyadicDifference]

/-- If `δ ≤ (b x).re` almost everywhere and `b` is locally integrable, then every dyadic average
of `b` satisfies `δ ≤ (E_k b x).re`. -/
theorem le_re_dyadicExpectation_of_accretive {b : (ι → ℝ) → ℂ}
    (hb_loc : LocallyIntegrable b volume) {δ : ℝ} (hb_re : ∀ᵐ x, δ ≤ (b x).re) (k : ℤ)
    (x : ι → ℝ) :
    δ ≤ (dyadicExpectation k b x).re := by
  let Q := dyadicCube k (dyadicIndex k x)
  have hQ_pos : 0 < volume.real Q :=
    ENNReal.toReal_pos (volume_dyadicCube_pos _ _).ne' (volume_dyadicCube_ne_top _ _)
  have hint : IntegrableOn b Q volume :=
    (hb_loc.integrableOn_isCompact (isCompact_closedBall _ _)).mono_set
      (dyadicCube_subset_closedBall _ _)
  have hre : (dyadicExpectation k b x).re = ⨍ y in Q, (b y).re ∂volume := by
    rw [dyadicExpectation_def, setAverage_eq, setAverage_eq, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, smul_eq_mul,
      show (∫ y in Q, b y).re = ∫ y in Q, (b y).re from
        (Complex.reCLM.integral_comp_comm hint).symm]
  rw [hre, setAverage_eq, smul_eq_mul, Measure.real]
  have hle : volume.real Q * δ ≤ ∫ y in Q, (b y).re := by
    calc volume.real Q * δ = ∫ _ in Q, δ := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ y in Q, (b y).re :=
        setIntegral_mono_ae_restrict
          (integrableOn_const (hs := volume_dyadicCube_ne_top _ _)) hint.re
          (ae_restrict_of_ae hb_re)
  calc δ = (volume.real Q)⁻¹ * (volume.real Q * δ) := by field_simp
    _ ≤ (volume.real Q)⁻¹ * ∫ y in Q, (b y).re := by gcongr

/-- If `δ ≤ (b x).re` almost everywhere and `b` is locally integrable, then
`δ ≤ ‖E_k b x‖`. -/
theorem le_norm_dyadicExpectation_of_accretive {b : (ι → ℝ) → ℂ}
    (hb_loc : LocallyIntegrable b volume) {δ : ℝ} (hb_re : ∀ᵐ x, δ ≤ (b x).re) (k : ℤ)
    (x : ι → ℝ) :
    δ ≤ ‖dyadicExpectation k b x‖ :=
  (le_re_dyadicExpectation_of_accretive hb_loc hb_re k x).trans (Complex.re_le_norm _)

/-- **Algebraic splitting of `D_k^b f`.** Whenever `E_k b x ≠ 0` and `E_{k+1} b x ≠ 0`,
`D_k^b f x = D_k(b f) x / E_k b x - E_{k+1}(b f) x * D_k b x / (E_k b x * E_{k+1} b x)`. -/
theorem adaptedDyadicDifference_eq_sub {b : (ι → ℝ) → ℂ} {k : ℤ} {x : ι → ℝ}
    (h1 : dyadicExpectation k b x ≠ 0) (h2 : dyadicExpectation (k + 1) b x ≠ 0)
    (f : (ι → ℝ) → ℂ) :
    adaptedDyadicDifference b k f x =
      dyadicDifference k (fun y ↦ b y * f y) x / dyadicExpectation k b x -
        dyadicExpectation (k + 1) (fun y ↦ b y * f y) x * dyadicDifference k b x /
          (dyadicExpectation k b x * dyadicExpectation (k + 1) b x) := by
  simp only [adaptedDyadicDifference, adaptedDyadicAverage, dyadicDifference_def]
  field_simp [h1, h2]
  ring


/-- **Pointwise bound for `‖D_k^b f‖ₑ²`.** If `b` is locally integrable and `δ ≤ (b x).re`
almost everywhere, for `0 < δ`, then
`‖D_k^b f x‖ₑ ^ 2` is at most
`2 δ⁻² ‖D_k(b f) x‖ₑ ^ 2 +
2 δ⁻⁴ ‖E_{k+1}(b f) x‖ₑ ^ 2 ‖D_k b x‖ₑ ^ 2`. -/
theorem eNorm_adaptedDyadicDifference_sq_le {b : (ι → ℝ) → ℂ}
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
    have hvn : ‖v‖ₑ =
        ‖dyadicExpectation (k + 1) (fun y ↦ b y * f y) x‖ₑ * ‖dyadicDifference k b x‖ₑ := by
      rw [eNorm_mul]
    rw [← hvn, ← ofReal_norm u, ← ofReal_norm v, v]
    simp only [norm_mul, mul_pow]
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (inv_nonneg.2 hδ.le),
      ENNReal.ofReal_pow (inv_nonneg.2 hδ.le), ENNReal.ofReal_pow (norm_nonneg _),
      ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_ofNat]
    ring
  rw [← hofReal, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hreal

end TauCeti
