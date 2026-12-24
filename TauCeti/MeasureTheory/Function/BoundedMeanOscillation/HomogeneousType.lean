/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.BoundedMeanOscillation
public import TauCeti.MeasureTheory.Measure.Doubling
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.MeasureTheory.Integral.Average.Oscillation

/-!
# Mean oscillation and doubling measures

Let `μ` be a measure on a pseudometric space `X`, let `f : X → F` have values in a real normed
space, and let `η_f(r)` be its VMO modulus (`TauCeti.vmoModulus`), the supremum of the mean
oscillations of `f` over the balls of radius at most `r`. This file compares the averages of `f`
over balls of comparable measure. If `μ` is doubling with constant `D`, then each doubling of the
radius of a ball moves the average of `f` by at most `D` times the VMO modulus at the larger radius.
So if `μ` is also locally finite, the BMO seminorm vanishes only on the almost everywhere constant
functions, that is, it is a norm modulo constants.

For an additive Haar measure on a finite-dimensional real normed space, the comparisons are in
`TauCeti.MeasureTheory.Function.BoundedMeanOscillation`, with the powers of the ratio of the radii
as constants.

## Main results

* `TauCeti.enorm_setAverage_ball_sub_setAverage_ball_le_of_measure_le`: if `B(x, s) ⊆ B(y, r)` and
  `μ(B(y, r)) ≤ C μ(B(x, s))`, the averages of `f` over the two balls differ by at most `C η_f(r)`.
* `TauCeti.IsDoubling.enorm_setAverage_ball_two_pow_mul_sub_le`: for a doubling measure, the
  averages of `f` over `B(c, 2ᵏ r)` and `B(c, r)` differ by at most `k D η_f(2ᵏ r)`.
* `TauCeti.IsDoubling.bmoSeminorm_eq_zero_iff`: for a locally finite doubling measure, the BMO
  seminorm vanishes exactly on the almost everywhere constant functions.

## References

* F. John and L. Nirenberg, *On functions of bounded mean oscillation*, Comm. Pure Appl. Math.
  **14** (1961), 415–426.
* R. R. Coifman and G. Weiss, *Extensions of Hardy spaces and their use in analysis*, Bull. Amer.
  Math. Soc. **83** (1977), 569–645.
-/

public section

namespace TauCeti

open MeasureTheory Metric Set
open scoped ENNReal NNReal

variable {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {μ : Measure X}

/-- **Averages over nested balls of comparable measures.** If `B(x, s) ⊆ B(y, r)` and
`μ(B(y, r)) ≤ C μ(B(x, s))` with `C < ∞`, the averages of `f` over the two balls differ by at most
`C η_f(r)`. No measurability of `f` and no finiteness of the measures of the balls is assumed. -/
theorem enorm_setAverage_ball_sub_setAverage_ball_le_of_measure_le (f : X → F) {x y : X}
    {s r : ℝ} {C : ℝ≥0} (hsub : ball x s ⊆ ball y r) (hC : μ (ball y r) ≤ C * μ (ball x s)) :
    ‖(⨍ z in ball y r, f z ∂μ) - ⨍ z in ball x s, f z ∂μ‖ₑ ≤ C * vmoModulus f μ r := by
  by_cases hr : μ (ball y r) = ∞
  · have hs : μ (ball x s) = ∞ := by
      by_contra h
      exact ENNReal.mul_ne_top ENNReal.coe_ne_top h (top_le_iff.1 (hr ▸ hC))
    simp [setAverage_eq, Measure.real, hr, hs]
  rcases eq_or_ne (μ (ball x s)) 0 with h0 | h0
  · have hr0 : μ (ball y r) = 0 := nonpos_iff_eq_zero.1 (by simpa [h0] using hC)
    simp [setAverage_eq, Measure.real, h0, hr0]
  by_cases hF : CompleteSpace F
  · by_cases hf : IntegrableOn f (ball x s) μ
    · rw [eNorm_sub_rev]
      exact (enorm_setAverage_sub_le_of_subset hsub h0 hr hf.aestronglyMeasurable _).trans
        (mul_le_mul' (ENNReal.div_le_of_le_mul hC)
          (setLAverage_enorm_sub_setAverage_le_vmoModulus f μ y le_rfl))
    · have hf' : ¬IntegrableOn f (ball y r) μ := fun h ↦ hf (h.mono_set hsub)
      simp [average_undef hf, average_undef hf']
  · simp [average_of_not_completeSpace hF]

namespace IsDoubling

variable {D : ℝ≥0}

/-- **Averages over dilated balls.** For a doubling measure with constant `D`, the averages of `f`
over the concentric balls `B(c, 2ᵏ r)` and `B(c, r)` differ by at most `k D η_f(2ᵏ r)`, hence by at
most `k D ‖f‖_{BMO}` (`TauCeti.vmoModulus_le_bmoSeminorm`). -/
theorem enorm_setAverage_ball_two_pow_mul_sub_le (hD : IsDoubling μ D) (f : X → F) (c : X)
    (r : ℝ) (k : ℕ) :
    ‖(⨍ z in ball c (2 ^ k * r), f z ∂μ) - ⨍ z in ball c r, f z ∂μ‖ₑ ≤
      k * D * vmoModulus f μ (2 ^ k * r) := by
  rcases le_or_gt r 0 with hr | hr
  · have hr' : 2 ^ k * r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hr
    simp [ball_eq_empty.2 hr, ball_eq_empty.2 hr']
  induction k with
  | zero => simp
  | succ k ih =>
    have hle : 2 ^ k * r ≤ 2 ^ (k + 1) * r := by gcongr <;> norm_num
    have hstep := enorm_setAverage_ball_sub_setAverage_ball_le_of_measure_le f
      (ball_subset_ball (x := c) hle)
      (by simpa only [pow_succ', mul_assoc] using hD.measure_ball_two_mul_le c (2 ^ k * r))
    calc ‖(⨍ z in ball c (2 ^ (k + 1) * r), f z ∂μ) - ⨍ z in ball c r, f z ∂μ‖ₑ
        ≤ ‖(⨍ z in ball c (2 ^ (k + 1) * r), f z ∂μ) - ⨍ z in ball c (2 ^ k * r), f z ∂μ‖ₑ +
            ‖(⨍ z in ball c (2 ^ k * r), f z ∂μ) - ⨍ z in ball c r, f z ∂μ‖ₑ :=
          eNorm_sub_le_eNorm_sub_add_eNorm_sub _ _ _
      _ ≤ D * vmoModulus f μ (2 ^ (k + 1) * r) + k * D * vmoModulus f μ (2 ^ (k + 1) * r) := by
          gcongr
          exact ih.trans (by gcongr; exact monotone_vmoModulus f μ hle)
      _ = (k + 1 : ℕ) * D * vmoModulus f μ (2 ^ (k + 1) * r) := by push_cast; ring

/-- For a locally finite doubling measure, the BMO seminorm of an almost everywhere strongly
measurable function with values in a Banach space vanishes exactly when the function is almost
everywhere constant. The space need not be proper, as in `TauCeti.bmoSeminorm_eq_zero_iff`. -/
theorem bmoSeminorm_eq_zero_iff [IsLocallyFiniteMeasure μ] [CompleteSpace F]
    (hD : IsDoubling μ D) {f : X → F} (hf : AEStronglyMeasurable f μ) :
    bmoSeminorm f μ = 0 ↔ ∃ b : F, f =ᵐ[μ] fun _ ↦ b := by
  refine ⟨fun h ↦ ?_, fun ⟨b, hb⟩ ↦ by rw [bmoSeminorm_congr_ae hb, bmoSeminorm_const]⟩
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · exact ⟨0, .of_forall fun x ↦ isEmptyElim x⟩
  refine ⟨⨍ y in ball x₀ 1, f y ∂μ, ?_⟩
  -- On each ball `B(x₀, 2ᵏ)`, `f` equals its average, which is the average over `B(x₀, 1)`.
  have hball (k : ℕ) :
      ∀ᵐ x ∂μ.restrict (ball x₀ (2 ^ k * 1)), f x = ⨍ y in ball x₀ 1, f y ∂μ := by
    have havg := hD.enorm_setAverage_ball_two_pow_mul_sub_le f x₀ 1 k
    rw [nonpos_iff_eq_zero.1 ((vmoModulus_le_bmoSeminorm f μ _).trans h.le), mul_zero,
      nonpos_iff_eq_zero, eNorm_eq_zero, sub_eq_zero] at havg
    rw [← havg]
    exact ae_restrict_eq_setAverage_of_setLAverage_enorm_sub_setAverage_eq_zero hf.restrict
      (hD.measure_ball_ne_top _ _)
      (nonpos_iff_eq_zero.1 ((setLAverage_enorm_sub_setAverage_le_bmoSeminorm f μ x₀ _).trans h.le))
  have huniv : ⋃ k : ℕ, ball x₀ (2 ^ k * 1) = univ :=
    eq_univ_of_forall fun x ↦ mem_iUnion.2 <| by
      simpa using pow_unbounded_of_one_lt (dist x x₀) one_lt_two
  rwa [← ae_restrict_iUnion_iff, huniv, Measure.restrict_univ] at hball

end IsDoubling

end TauCeti
