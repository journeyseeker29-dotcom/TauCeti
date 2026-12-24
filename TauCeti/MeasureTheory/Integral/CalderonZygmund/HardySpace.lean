/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.HardySpace.Atom
public import TauCeti.MeasureTheory.Measure.Doubling
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Function.Lp.Operator.LocalBound
import TauCeti.MeasureTheory.Integral.Bochner.MeanZero

/-!
# Singular integral operators map Hardy atoms to `L¹` with a uniform bound

Let `μ` be a doubling measure with constant `D` (`TauCeti.IsDoubling`) and `T` a bounded linear
operator on `L²(μ)`, given off the closed balls that carry its argument by a kernel `K` with
**Hörmander's condition** `∫_{dist x y' > 2 dist y y'} ‖K x y - K x y'‖ dx ≤ B`. Then
`‖T a‖₁ ≤ D^{1/2} ‖T‖ + B` for every `(1, q)`-atom `a`, `2 ≤ q ≤ ∞` (`TauCeti.IsHardyAtom`).

For an atom on `B(x₀, r)`, Hölder's inequality, the `L²` bound and doubling give the part
`D^{1/2} ‖T‖` on `B(x₀, 2 r)`. Off that ball the mean zero of `a` and Hörmander's condition give `B`.
The constant atom of a finite measure needs only the `L²` bound.

## Main declarations

* `ContinuousLinearMap.eLpNorm_one_le_of_isHardyAtom_of_hormander`: the bound for a `(1, q)`-atom in
  `L²(μ)`, `2 ≤ q`, where `μ` is doubling, open sets are measurable, and `T` has a strongly
  measurable kernel with Hörmander's condition.

## References

* R. R. Coifman and G. Weiss, *Extensions of Hardy spaces and their use in analysis*, Bull. Amer.
  Math. Soc. **83** (1977), 569–645.
-/

public section

namespace ContinuousLinearMap

open MeasureTheory Metric Set TauCeti
open scoped ENNReal NNReal

variable {X 𝕜 F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X} [RCLike 𝕜]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [PseudoMetricSpace X] in
/-- If `f ∈ L²` has the size `‖f‖₂ ≤ μ(s)^{-1/2}` of a `(1, 2)`-atom on `s` and `μ t ≤ D μ s`, then
the integral of `‖T f‖` over `t` is at most `D^{1/2} ‖T‖`. -/
private theorem setLIntegral_enorm_apply_le_of_eLpNorm_two_le (T : Lp 𝕜 2 μ →L[ℝ] Lp F 2 μ)
    {f : Lp 𝕜 2 μ} {s t : Set X} {D : ℝ≥0∞}
    (hf : eLpNorm f 2 μ ≤ μ s ^ (1 / (2 : ℝ≥0∞).toReal - 1)) (ht : μ t ≤ D * μ s) :
    ∫⁻ x in t, ‖T f x‖ₑ ∂μ ≤ D ^ (1 / 2 : ℝ) * ‖T‖ₑ := by
  have h2 : 1 / (2 : ℝ≥0∞).toReal - 1 = -(1 / 2) := by norm_num
  have h2' : 1 - (2 : ℝ≥0∞).toReal⁻¹ = 1 / 2 := by norm_num
  rw [h2, ← Lp.eNorm_def] at hf
  calc ∫⁻ x in t, ‖T f x‖ₑ ∂μ ≤ ‖T‖ₑ * ‖f‖ₑ * μ t ^ (1 / 2 : ℝ) :=
        h2' ▸ T.setLIntegral_enorm_apply_le f t
    _ ≤ ‖T‖ₑ * μ s ^ (-(1 / 2) : ℝ) * (D * μ s) ^ (1 / 2 : ℝ) := by gcongr
    _ = D ^ (1 / 2 : ℝ) * ‖T‖ₑ * (μ s ^ (-(1 / 2) : ℝ) * μ s ^ (1 / 2 : ℝ)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
        ring
    _ ≤ D ^ (1 / 2 : ℝ) * ‖T‖ₑ := mul_le_of_le_one_right' <| by
        simpa using ENNReal.le_rpow_add (μ s) (-(1 / 2)) (1 / 2)

/-- **Singular integral operators are uniformly bounded in `L¹` on Hardy atoms.** Let `μ` be a
doubling measure with constant `D` on a space with measurable open sets, and `T` a bounded linear
operator on `L²(μ)` such that `T b x = ∫ K x z (b z) dz` for almost every `x` off any closed ball
outside which `b` vanishes, where the strongly measurable kernel `K` satisfies Hörmander's condition
`∫_{dist x y' > 2 dist y y'} ‖K x y - K x y'‖ dx ≤ B` for all `y`, `y'`. If `f ∈ L²(μ)` is a
`(1, q)`-atom with `2 ≤ q`, then `‖T f‖₁ ≤ D^{1/2} ‖T‖ + B`. -/
theorem eLpNorm_one_le_of_isHardyAtom_of_hormander [OpensMeasurableSpace X]
    (T : Lp 𝕜 2 μ →L[ℝ] Lp F 2 μ) {D : ℝ≥0} (hD : IsDoubling μ D) {K : X → X → 𝕜 →L[ℝ] F}
    (hK : StronglyMeasurable (Function.uncurry K)) {B : ℝ≥0∞}
    (hB : ∀ y y', ∫⁻ x in {x | 2 * dist y y' < dist x y'}, ‖K x y - K x y'‖ₑ ∂μ ≤ B)
    (hrep : ∀ (b : Lp 𝕜 2 μ) (y : X) (r : ℝ), (∀ᵐ x ∂μ, x ∉ closedBall y r → b x = 0) →
      ∀ᵐ x ∂μ, x ∉ closedBall y r → T b x = ∫ z, K x z (b z) ∂μ)
    {f : Lp 𝕜 2 μ} {q : ℝ≥0∞} (hq : 2 ≤ q) (hf : IsHardyAtom f q μ) :
    eLpNorm (T f) 1 μ ≤ (D : ℝ≥0∞) ^ (1 / 2 : ℝ) * ‖T‖ₑ + B := by
  rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
  rcases hf.mono_exponent one_le_two hq with @⟨x₀, r, _, hr, hsupp, hnorm, hmean⟩ | ⟨_, hμ, hae⟩
  · rcases eq_or_ne f 0 with rfl | h0
    · simp [lintegral_congr_ae ((Lp.coeFn_zero F 2 μ).fun_comp (‖·‖ₑ))]
    -- On a ball of infinite measure the size bound of an atom reads `‖f‖₂ ≤ 0`.
    have htop : μ (ball x₀ r) ≠ ∞ := fun htop ↦ h0 <| eNorm_eq_zero.1 <| le_bot_iff.1 <| by
      rw [Lp.eNorm_def]
      exact hnorm.trans_eq (by rw [htop]; exact ENNReal.top_rpow_of_neg (by norm_num))
    have := hD.sigmaFinite_of_measure_ball_ne_top hr htop
    have hS := measurableSet_ball (x := x₀) (ε := 2 * r)
    rw [← lintegral_add_compl _ hS]
    refine add_le_add (T.setLIntegral_enorm_apply_le_of_eLpNorm_two_le hnorm
      (hD.measure_ball_two_mul_le x₀ r)) ?_
    have hrep' := hrep f x₀ r <|
      hsupp.mono fun y hy h ↦ hy fun h' ↦ h (ball_subset_closedBall h')
    rw [setLIntegral_congr_fun_ae hS.compl <| hrep'.mono fun x hx h ↦ congrArg (‖·‖ₑ) <|
      hx fun h' ↦ h (closedBall_subset_ball (by linarith) h')]
    have hK' := hK.sub (hK.comp_measurable (measurable_fst.prodMk (measurable_const (a := x₀))))
    refine (lintegral_enorm_integral_le_of_integral_eq_zero (L := (K · x₀))
      hK'.aestronglyMeasurable hf.integrable hmean).trans ?_
    calc _ ≤ ∫⁻ y, B * ‖f y‖ₑ ∂μ := lintegral_mono_ae <| hsupp.mono fun y hy ↦ by
          by_cases hyr : y ∈ ball x₀ r
          · refine mul_le_mul_left ((lintegral_mono_set fun x hx ↦ ?_).trans (hB y x₀)) _
            rw [mem_compl_iff, mem_ball, not_lt] at hx
            exact (mul_lt_mul_of_pos_left (mem_ball.1 hyr) two_pos).trans_le hx
          · simp [hy hyr]
      _ ≤ B := by
          rw [lintegral_const_mul'' _ hf.aestronglyMeasurable.eNorm,
            ← eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable]
          exact mul_le_of_le_one_right' hf.eLpNorm_one_le_one
  · have : IsFiniteMeasure μ := ⟨hμ⟩
    rw [← setLIntegral_univ]
    refine (T.setLIntegral_enorm_apply_le_of_eLpNorm_two_le (s := univ) ?_ ?_).trans le_self_add
    · rw [eLpNorm_congr_ae hae, eLpNorm_const' _ two_ne_zero ENNReal.ofNat_ne_top, sub_eq_neg_add]
      refine le_trans ?_ (ENNReal.le_rpow_add _ _ _)
      gcongr
      rw [← ofReal_norm, RCLike.norm_ofReal, abs_of_nonneg (by positivity), ← ENNReal.toReal_inv,
        ENNReal.rpow_neg_one]
      exact ENNReal.ofReal_toReal_le
    · rcases eq_or_ne μ 0 with h0 | h0
      · simp [h0]
      · exact le_mul_of_one_le_left' (ENNReal.one_le_coe_iff.2 (hD.one_le h0))

end ContinuousLinearMap
