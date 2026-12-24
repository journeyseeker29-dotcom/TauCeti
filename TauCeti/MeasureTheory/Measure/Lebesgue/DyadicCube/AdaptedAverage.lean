/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube.Average

/-!
# Adapted dyadic averages and differences

For `b, f : (ι → ℝ) → ℂ`, the **level-`k` adapted dyadic expectation** of `f` with respect to
`b` is `E_k^b f = E_k(b f) / E_k b`, and the **level-`k` adapted dyadic difference** is
`D_k^b f = E_k^b f - E_{k+1}^b f`. They build the `b`-adapted dyadic square function
`∑_k |D_k^b f|²` of the accretive `T(b)` theory: if `b` is locally integrable and `δ ≤ Re b`
almost everywhere for some `δ > 0`, then `δ ≤ ‖E_k b x‖` (`le_norm_dyadicExpectation_of_accretive`),
so `E_k b x ≠ 0` and `E_{k+1} b x ≠ 0`, and the splitting of `D_k^b f` reduces its estimates to
those for the ordinary differences `D_k(b f)` and `D_k b`.

## Main results

* `TauCeti.adaptedDyadicExpectation`, `TauCeti.adaptedDyadicDifference`: the adapted expectations
  and differences.
* `TauCeti.adaptedDyadicDifference_eq_dyadicDifference_div_sub`: whenever `E_k b x ≠ 0` and
  `E_{k+1} b x ≠ 0`, the splitting
  `D_k^b f = D_k(b f) / E_k b - E_{k+1}(b f) * D_k b / (E_k b * E_{k+1} b)`.
* `TauCeti.eNorm_adaptedDyadicDifference_sq_le`: the pointwise bound
  `‖D_k^b f x‖ₑ ^ 2` is at most
  `2 δ⁻² ‖D_k(b f) x‖ₑ ^ 2 + 2 δ⁻⁴ ‖E_{k+1}(b f) x‖ₑ ^ 2 ‖D_k b x‖ₑ ^ 2`.

## References

* A. McIntosh and Y. Meyer, *Algèbres d'opérateurs définis par des intégrales singulières*,
  C. R. Acad. Sci. Paris 301 (1985), 395–397.
* G. David, J.-L. Journé and S. Semmes, *Opérateurs de Calderón–Zygmund, fonctions para-accrétives
  et interpolation*, Rev. Mat. Iberoamericana 1 (1985), no. 4, 1–56.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- The **level-`k` adapted dyadic expectation** of `f : (ι → ℝ) → ℂ` with respect to `b`:
`E_k^b f = E_k(b f) / E_k b` (with value `0` where `E_k b x = 0`; this cannot happen if `b` is
integrable on the cube and `δ ≤ Re b` almost everywhere there for some `δ > 0`, see
`dyadicExpectation_ne_zero_of_accretive`). -/
noncomputable def adaptedDyadicExpectation (b : (ι → ℝ) → ℂ) (k : ℤ) (f : (ι → ℝ) → ℂ)
    (x : ι → ℝ) : ℂ :=
  dyadicExpectation k (fun y ↦ b y * f y) x / dyadicExpectation k b x

theorem adaptedDyadicExpectation_def (b : (ι → ℝ) → ℂ) (k : ℤ) (f : (ι → ℝ) → ℂ) (x : ι → ℝ) :
    adaptedDyadicExpectation b k f x =
      dyadicExpectation k (fun y ↦ b y * f y) x / dyadicExpectation k b x :=
  (rfl)

/-- The **level-`k` adapted dyadic difference** `D_k^b f = E_k^b f - E_{k+1}^b f`. -/
noncomputable def adaptedDyadicDifference (b : (ι → ℝ) → ℂ) (k : ℤ) (f : (ι → ℝ) → ℂ)
    (x : ι → ℝ) : ℂ :=
  adaptedDyadicExpectation b k f x - adaptedDyadicExpectation b (k + 1) f x

theorem adaptedDyadicDifference_def (b : (ι → ℝ) → ℂ) (k : ℤ) (f : (ι → ℝ) → ℂ) (x : ι → ℝ) :
    adaptedDyadicDifference b k f x =
      adaptedDyadicExpectation b k f x - adaptedDyadicExpectation b (k + 1) f x :=
  (rfl)

@[simp]
theorem adaptedDyadicExpectation_zero (b : (ι → ℝ) → ℂ) (k : ℤ) (x : ι → ℝ) :
    adaptedDyadicExpectation b k 0 x = 0 := by
  simp [adaptedDyadicExpectation_def]

@[simp]
theorem adaptedDyadicDifference_zero (b : (ι → ℝ) → ℂ) (k : ℤ) (x : ι → ℝ) :
    adaptedDyadicDifference b k 0 x = 0 := by
  simp [adaptedDyadicDifference_def]

theorem adaptedDyadicExpectation_const {b : (ι → ℝ) → ℂ} {k : ℤ} {x : ι → ℝ}
    (h : dyadicExpectation k b x ≠ 0) (c : ℂ) :
    adaptedDyadicExpectation b k (fun _ ↦ c) x = c := by
  have hmul : (fun y ↦ b y * c) = fun y ↦ c • b y := by
    funext y
    rw [mul_comm, smul_eq_mul]
  rw [adaptedDyadicExpectation_def, hmul, dyadicExpectation_smul, smul_eq_mul,
    mul_div_cancel_right₀ c h]

theorem adaptedDyadicDifference_const {b : (ι → ℝ) → ℂ} {k : ℤ} {x : ι → ℝ}
    (h1 : dyadicExpectation k b x ≠ 0) (h2 : dyadicExpectation (k + 1) b x ≠ 0) (c : ℂ) :
    adaptedDyadicDifference b k (fun _ ↦ c) x = 0 := by
  rw [adaptedDyadicDifference_def, adaptedDyadicExpectation_const h1,
    adaptedDyadicExpectation_const h2, sub_self]

theorem adaptedDyadicExpectation_smul (b : (ι → ℝ) → ℂ) (k : ℤ) (c : ℂ) (f : (ι → ℝ) → ℂ)
    (x : ι → ℝ) :
    adaptedDyadicExpectation b k (fun y ↦ c • f y) x = c • adaptedDyadicExpectation b k f x := by
  have hmul : (fun y ↦ b y * (c • f y)) = fun y ↦ c • (b y * f y) := by
    funext y; simp only [smul_eq_mul]; ring
  rw [adaptedDyadicExpectation_def, adaptedDyadicExpectation_def, hmul, dyadicExpectation_smul,
    smul_div_assoc]

theorem adaptedDyadicExpectation_neg (b : (ι → ℝ) → ℂ) (k : ℤ) (f : (ι → ℝ) → ℂ) (x : ι → ℝ) :
    adaptedDyadicExpectation b k (fun y ↦ -f y) x = -adaptedDyadicExpectation b k f x := by
  simpa only [neg_one_smul] using adaptedDyadicExpectation_smul b k (-1) f x

theorem adaptedDyadicDifference_smul (b : (ι → ℝ) → ℂ) (k : ℤ) (c : ℂ) (f : (ι → ℝ) → ℂ)
    (x : ι → ℝ) :
    adaptedDyadicDifference b k (fun y ↦ c • f y) x = c • adaptedDyadicDifference b k f x := by
  rw [adaptedDyadicDifference_def, adaptedDyadicDifference_def, adaptedDyadicExpectation_smul,
    adaptedDyadicExpectation_smul, smul_sub]

theorem adaptedDyadicDifference_neg (b : (ι → ℝ) → ℂ) (k : ℤ) (f : (ι → ℝ) → ℂ) (x : ι → ℝ) :
    adaptedDyadicDifference b k (fun y ↦ -f y) x = -adaptedDyadicDifference b k f x := by
  simpa only [neg_one_smul] using adaptedDyadicDifference_smul b k (-1) f x

/-- `adaptedDyadicExpectation b k` is additive at `x` when `b * f` and `b * g` are integrable on
the level-`k` dyadic cube containing `x`. -/
theorem adaptedDyadicExpectation_add {b f g : (ι → ℝ) → ℂ} {k : ℤ} {x : ι → ℝ}
    (hf : IntegrableOn (fun y ↦ b y * f y) (dyadicCube k (dyadicIndex k x)))
    (hg : IntegrableOn (fun y ↦ b y * g y) (dyadicCube k (dyadicIndex k x))) :
    adaptedDyadicExpectation b k (fun y ↦ f y + g y) x =
      adaptedDyadicExpectation b k f x + adaptedDyadicExpectation b k g x := by
  have hmul : (fun y ↦ b y * (f y + g y)) = fun y ↦ b y * f y + b y * g y := by funext y; ring
  rw [adaptedDyadicExpectation_def, adaptedDyadicExpectation_def, adaptedDyadicExpectation_def,
    hmul, dyadicExpectation_add hf hg, add_div]

/-- `adaptedDyadicExpectation b k` preserves differences at `x` when `b * f` and `b * g` are
integrable on the level-`k` dyadic cube containing `x`. -/
theorem adaptedDyadicExpectation_sub {b f g : (ι → ℝ) → ℂ} {k : ℤ} {x : ι → ℝ}
    (hf : IntegrableOn (fun y ↦ b y * f y) (dyadicCube k (dyadicIndex k x)))
    (hg : IntegrableOn (fun y ↦ b y * g y) (dyadicCube k (dyadicIndex k x))) :
    adaptedDyadicExpectation b k (fun y ↦ f y - g y) x =
      adaptedDyadicExpectation b k f x - adaptedDyadicExpectation b k g x := by
  have hmul : (fun y ↦ b y * (f y - g y)) = fun y ↦ b y * f y - b y * g y := by funext y; ring
  rw [adaptedDyadicExpectation_def, adaptedDyadicExpectation_def, adaptedDyadicExpectation_def,
    hmul, dyadicExpectation_sub hf hg, sub_div]

/-- `adaptedDyadicDifference b k` is additive at `x` when `b * f` and `b * g` are integrable on
the level-`(k + 1)` dyadic cube containing `x`. -/
theorem adaptedDyadicDifference_add {b f g : (ι → ℝ) → ℂ} {k : ℤ} {x : ι → ℝ}
    (hf : IntegrableOn (fun y ↦ b y * f y) (dyadicCube (k + 1) (dyadicIndex (k + 1) x)))
    (hg : IntegrableOn (fun y ↦ b y * g y) (dyadicCube (k + 1) (dyadicIndex (k + 1) x))) :
    adaptedDyadicDifference b k (fun y ↦ f y + g y) x =
      adaptedDyadicDifference b k f x + adaptedDyadicDifference b k g x := by
  have hsub := dyadicCube_subset_dyadicCube ((lt_add_one k).le) (mem_dyadicCube_dyadicIndex k x)
  rw [adaptedDyadicDifference_def, adaptedDyadicDifference_def, adaptedDyadicDifference_def,
    adaptedDyadicExpectation_add (hf.mono_set hsub) (hg.mono_set hsub),
    adaptedDyadicExpectation_add hf hg, add_sub_add_comm]

/-- `adaptedDyadicDifference b k` preserves differences at `x` when `b * f` and `b * g` are
integrable on the level-`(k + 1)` dyadic cube containing `x`. -/
theorem adaptedDyadicDifference_sub {b f g : (ι → ℝ) → ℂ} {k : ℤ} {x : ι → ℝ}
    (hf : IntegrableOn (fun y ↦ b y * f y) (dyadicCube (k + 1) (dyadicIndex (k + 1) x)))
    (hg : IntegrableOn (fun y ↦ b y * g y) (dyadicCube (k + 1) (dyadicIndex (k + 1) x))) :
    adaptedDyadicDifference b k (fun y ↦ f y - g y) x =
      adaptedDyadicDifference b k f x - adaptedDyadicDifference b k g x := by
  have hsub := dyadicCube_subset_dyadicCube ((lt_add_one k).le) (mem_dyadicCube_dyadicIndex k x)
  rw [adaptedDyadicDifference_def, adaptedDyadicDifference_def, adaptedDyadicDifference_def,
    adaptedDyadicExpectation_sub (hf.mono_set hsub) (hg.mono_set hsub),
    adaptedDyadicExpectation_sub hf hg, sub_sub_sub_comm]

/-- `adaptedDyadicExpectation b k f` is strongly measurable, as a quotient of two strongly
measurable dyadic expectations. -/
@[fun_prop]
theorem stronglyMeasurable_adaptedDyadicExpectation (b : (ι → ℝ) → ℂ) (k : ℤ)
    (f : (ι → ℝ) → ℂ) : StronglyMeasurable (adaptedDyadicExpectation b k f) :=
  (stronglyMeasurable_dyadicExpectation k _).div (stronglyMeasurable_dyadicExpectation k b)

/-- `adaptedDyadicDifference b k f` is strongly measurable, as the difference of two strongly
measurable adapted dyadic expectations. -/
@[fun_prop]
theorem stronglyMeasurable_adaptedDyadicDifference (b : (ι → ℝ) → ℂ) (k : ℤ)
    (f : (ι → ℝ) → ℂ) : StronglyMeasurable (adaptedDyadicDifference b k f) :=
  (stronglyMeasurable_adaptedDyadicExpectation b k f).sub
    (stronglyMeasurable_adaptedDyadicExpectation b (k + 1) f)

/-- `adaptedDyadicExpectation b k f` is measurable. -/
@[fun_prop]
theorem measurable_adaptedDyadicExpectation (b : (ι → ℝ) → ℂ) (k : ℤ) (f : (ι → ℝ) → ℂ) :
    Measurable (adaptedDyadicExpectation b k f) :=
  (stronglyMeasurable_adaptedDyadicExpectation b k f).measurable

/-- `adaptedDyadicDifference b k f` is measurable. -/
@[fun_prop]
theorem measurable_adaptedDyadicDifference (b : (ι → ℝ) → ℂ) (k : ℤ) (f : (ι → ℝ) → ℂ) :
    Measurable (adaptedDyadicDifference b k f) :=
  (stronglyMeasurable_adaptedDyadicDifference b k f).measurable

/-- **Algebraic splitting of `D_k^b f`.** Whenever `E_k b x ≠ 0` and `E_{k+1} b x ≠ 0`,
`D_k^b f x = D_k(b f) x / E_k b x - E_{k+1}(b f) x * D_k b x / (E_k b x * E_{k+1} b x)`. -/
theorem adaptedDyadicDifference_eq_dyadicDifference_div_sub {b : (ι → ℝ) → ℂ} {k : ℤ} {x : ι → ℝ}
    (h1 : dyadicExpectation k b x ≠ 0) (h2 : dyadicExpectation (k + 1) b x ≠ 0)
    (f : (ι → ℝ) → ℂ) :
    adaptedDyadicDifference b k f x =
      dyadicDifference k (fun y ↦ b y * f y) x / dyadicExpectation k b x -
        dyadicExpectation (k + 1) (fun y ↦ b y * f y) x * dyadicDifference k b x /
          (dyadicExpectation k b x * dyadicExpectation (k + 1) b x) := by
  simp only [adaptedDyadicDifference_def, adaptedDyadicExpectation_def, dyadicDifference_def]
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
    rw [norm_div, norm_mul (dyadicExpectation k b x), div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [sq, ← mul_inv]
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
  -- Transfer the real bound to `ℝ≥0∞`.
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  refine (ENNReal.ofReal_le_ofReal hreal).trans_eq ?_
  have hδ' : 0 ≤ δ⁻¹ := inv_nonneg.2 hδ.le
  have hvn : ‖v‖ₑ = ‖dyadicExpectation (k + 1) (fun y ↦ b y * f y) x‖ₑ *
      ‖dyadicDifference k b x‖ₑ := by
    rw [v]
    exact eNorm_mul _ _
  have step (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      ENNReal.ofReal (a * b * c) =
        ENNReal.ofReal a * ENNReal.ofReal b * ENNReal.ofReal c := by
    rw [ENNReal.ofReal_mul (mul_nonneg ha hb), ENNReal.ofReal_mul ha]
  have hu2 : ENNReal.ofReal (‖u‖ ^ 2) = ‖u‖ₑ ^ 2 := by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hv2 : ENNReal.ofReal (‖v‖ ^ 2) = ‖v‖ₑ ^ 2 := by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    step 2 (δ⁻¹ ^ 2) (‖u‖ ^ 2) (by norm_num) (by positivity),
    step 2 (δ⁻¹ ^ 4) (‖v‖ ^ 2) (by norm_num) (by positivity),
    hu2, hv2, hvn, ENNReal.ofReal_pow hδ', ENNReal.ofReal_pow hδ', ENNReal.ofReal_ofNat,
    mul_pow]
  ring

end TauCeti
