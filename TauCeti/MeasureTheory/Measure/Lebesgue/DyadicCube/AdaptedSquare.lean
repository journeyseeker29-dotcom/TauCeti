/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube.AdaptedCrossTerm
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

/-!
# The adapted dyadic square function bound

Let `b : (ι → ℝ) → ℂ` be locally integrable with `δ ≤ (b x).re` and `‖b x‖ ≤ M`
almost everywhere, for `0 < δ`. The adapted dyadic differences `D_k^b f` of an almost
everywhere strongly measurable `f`
satisfy a square function bound with a constant depending only on `M / δ`.

## Main results

* `TauCeti.tsum_lintegral_enorm_adaptedDyadicDifference_sq_le`: the adapted square function
  bound with constant `2 (M / δ) ^ 2 + 8 (M / δ) ^ 4`.

## References

* A. McIntosh and Y. Meyer, *Algèbres d'opérateurs définis par des intégrales singulières*,
  C. R. Acad. Sci. Paris 301 (1985), 395–397.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- **Adapted dyadic square function bound** (McIntosh–Meyer, 1985).
Let `b : (ι → ℝ) → ℂ`
be locally integrable with `δ ≤ (b x).re` and `‖b x‖ ≤ M` almost everywhere, for `0 < δ`.
Then for
every almost everywhere strongly measurable `f : (ι → ℝ) → ℂ`,
`∑' k, ∫⁻ x, ‖D_k^b f x‖ₑ ^ 2` is at most
`(2 (M / δ) ^ 2 + 8 (M / δ) ^ 4) ∫⁻ x, ‖f x‖ₑ ^ 2`. -/
theorem tsum_lintegral_enorm_adaptedDyadicDifference_sq_le {b : (ι → ℝ) → ℂ}
    (hb_loc : LocallyIntegrable b volume) {δ M : ℝ} (hδ : 0 < δ)
    (hb_re : ∀ᵐ x, δ ≤ (b x).re) (hb_norm : ∀ᵐ x, ‖b x‖ ≤ M)
    {f : (ι → ℝ) → ℂ} (hf : AEStronglyMeasurable f volume) :
    ∑' k : ℤ, ∫⁻ x, ‖adaptedDyadicDifference b k f x‖ₑ ^ 2 ≤
      ENNReal.ofReal (2 * (M / δ) ^ 2 + 8 * (M / δ) ^ 4) * ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  have hM : 0 ≤ M := by
    obtain ⟨x, hx1, hx2⟩ := (hb_re.and hb_norm).exists
    exact hδ.le.trans ((hx1.trans (Complex.re_le_norm _)).trans hx2)
  have hbf : AEStronglyMeasurable (fun y ↦ b y * f y) volume :=
    hb_loc.aestronglyMeasurable.mul hf
  -- The `L²` orthogonality of the dyadic differences, written with lower integrals.
  have hterm1 : ∑' k : ℤ, ∫⁻ x, ‖dyadicDifference k (fun y ↦ b y * f y) x‖ₑ ^ 2 ≤
      ENNReal.ofReal M ^ 2 * ∫⁻ x, ‖f x‖ₑ ^ 2 := by
    calc ∑' k : ℤ, ∫⁻ x, ‖dyadicDifference k (fun y ↦ b y * f y) x‖ₑ ^ 2
        = ∑' k : ℤ, eLpNorm (dyadicDifference k fun y ↦ b y * f y) 2 volume ^ 2 :=
          tsum_congr fun k ↦ (eLpNorm_two_sq_eq_lintegral
            (stronglyMeasurable_dyadicDifference k _).aestronglyMeasurable).symm
      _ ≤ eLpNorm (fun y ↦ b y * f y) 2 volume ^ 2 :=
          tsum_eLpNorm_dyadicDifference_sq_le _
      _ = ∫⁻ x, ‖b x * f x‖ₑ ^ 2 := eLpNorm_two_sq_eq_lintegral hbf
      _ ≤ ENNReal.ofReal M ^ 2 * ∫⁻ x, ‖f x‖ₑ ^ 2 := lintegral_eNorm_mul_sq_le hb_norm
  have hterm2 :=
    tsum_lintegral_enorm_dyadicExpectation_mul_dyadicDifference_sq_le
      hb_loc.aestronglyMeasurable hb_norm (f := f)
  have hstep (k : ℤ) : ∫⁻ x, ‖adaptedDyadicDifference b k f x‖ₑ ^ 2 ≤
      (2 * ENNReal.ofReal δ⁻¹ ^ 2 *
          ∫⁻ x, ‖dyadicDifference k (fun y ↦ b y * f y) x‖ₑ ^ 2) +
        (2 * ENNReal.ofReal δ⁻¹ ^ 4 *
          ∫⁻ x, ‖dyadicExpectation (k + 1) (fun y ↦ b y * f y) x‖ₑ ^ 2 *
            ‖dyadicDifference k b x‖ₑ ^ 2) := by
    refine (lintegral_mono (enorm_adaptedDyadicDifference_sq_le hb_loc hδ hb_re f k)).trans ?_
    rw [lintegral_add_left (by fun_prop), lintegral_const_mul' _ _ (by finiteness),
      lintegral_const_mul' _ _ (by finiteness)]
  calc ∑' k : ℤ, ∫⁻ x, ‖adaptedDyadicDifference b k f x‖ₑ ^ 2
      ≤ ∑' k : ℤ, ((2 * ENNReal.ofReal δ⁻¹ ^ 2 *
            ∫⁻ x, ‖dyadicDifference k (fun y ↦ b y * f y) x‖ₑ ^ 2) +
          (2 * ENNReal.ofReal δ⁻¹ ^ 4 *
            ∫⁻ x, ‖dyadicExpectation (k + 1) (fun y ↦ b y * f y) x‖ₑ ^ 2 *
              ‖dyadicDifference k b x‖ₑ ^ 2)) := tsum_le_tsum hstep
    _ = (2 * ENNReal.ofReal δ⁻¹ ^ 2 *
            ∑' k : ℤ, ∫⁻ x, ‖dyadicDifference k (fun y ↦ b y * f y) x‖ₑ ^ 2) +
          (2 * ENNReal.ofReal δ⁻¹ ^ 4 *
            ∑' k : ℤ, ∫⁻ x, ‖dyadicExpectation (k + 1) (fun y ↦ b y * f y) x‖ₑ ^ 2 *
              ‖dyadicDifference k b x‖ₑ ^ 2) := by
        rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    _ ≤ (2 * ENNReal.ofReal δ⁻¹ ^ 2 * (ENNReal.ofReal M ^ 2 * ∫⁻ x, ‖f x‖ₑ ^ 2)) +
          (2 * ENNReal.ofReal δ⁻¹ ^ 4 *
            (4 * ENNReal.ofReal M ^ 4 * ∫⁻ x, ‖f x‖ₑ ^ 2)) :=
        add_le_add (mul_le_mul' le_rfl hterm1) (mul_le_mul' le_rfl hterm2)
    _ = ENNReal.ofReal (2 * (M / δ) ^ 2 + 8 * (M / δ) ^ 4) * ∫⁻ x, ‖f x‖ₑ ^ 2 := by
        have hδ' : 0 ≤ δ⁻¹ := inv_nonneg.2 hδ.le
        have hc (n : ℕ) : ENNReal.ofReal δ⁻¹ ^ n * ENNReal.ofReal M ^ n =
            ENNReal.ofReal ((M / δ) ^ n) := by
          rw [div_eq_mul_inv, mul_comm M, mul_pow, ENNReal.ofReal_mul (pow_nonneg hδ' n),
            ENNReal.ofReal_pow hδ', ENNReal.ofReal_pow hM]
        have key (c : ℝ≥0∞) (n : ℕ) :
            c * ENNReal.ofReal δ⁻¹ ^ n * (ENNReal.ofReal M ^ n * ∫⁻ x, ‖f x‖ₑ ^ 2) =
              c * ENNReal.ofReal ((M / δ) ^ n) * ∫⁻ x, ‖f x‖ₑ ^ 2 := by
          rw [mul_assoc c, ← mul_assoc (ENNReal.ofReal δ⁻¹ ^ n), hc n, mul_assoc]
        rw [key 2 2, show (4 : ℝ≥0∞) = 2 * 2 from by norm_num]
        simp only [mul_assoc, ← mul_assoc]
        rw [key (2 * 2) 4, ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8), ENNReal.ofReal_ofNat, add_mul]
        ring

end TauCeti
