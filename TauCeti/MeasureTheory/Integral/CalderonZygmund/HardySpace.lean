/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.HardySpace.Atom
public import TauCeti.MeasureTheory.Measure.Doubling
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Function.Lp.Operator.LocalBound
import TauCeti.MeasureTheory.Integral.Bochner.MeanZero

/-!
# Singular integral operators map Hardy atoms to `L¹` with a uniform bound

Let `μ` be a doubling measure with constant `D` (`TauCeti.IsDoubling`) and `T` a bounded linear
operator on `Lᵖ(μ)`, given almost everywhere off the closed balls that carry its argument by a
strongly measurable kernel `K` with **Hörmander's condition**
`∫_{dist x y' > 2 dist y y'} ‖K x y - K x y'‖ dx ≤ B`. Then `‖T a‖₁ ≤ D^{1 - 1/p} ‖T‖ + B` for every
`(1, q)`-atom `a` (`TauCeti.IsHardyAtom`) with `p ≤ q ≤ ∞`: the `Lᵖ` bound gives `D^{1 - 1/p} ‖T‖`
on the doubled ball, Hörmander's condition gives `B` off it. The part off the doubled ball follows
the proof of `TauCeti.setLIntegral_compl_closedBall_enorm_le_of_hormander`.

## Main declarations

* `ContinuousLinearMap.eLpNorm_one_le_of_isHardyAtom_of_hormander`: the bound above, for an atom in
  `Lᵖ(μ)`, `1 ≤ p ≤ q`.
* `ContinuousLinearMap.eLpNorm_one_le_of_isHardyAtom_of_hormander_two`: the case `p = 2`, with the
  bound `D^{1/2} ‖T‖ + B`.

## References

* R. R. Coifman and G. Weiss, *Extensions of Hardy spaces and their use in analysis*, Bull. Amer.
  Math. Soc. **83** (1977), 569–645.
-/

public section

namespace ContinuousLinearMap

open MeasureTheory Metric Set TauCeti
open scoped ENNReal NNReal

variable {X 𝕜 F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X} [RCLike 𝕜]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : ℝ≥0} {K : X → X → 𝕜 →L[ℝ] F} {B : ℝ≥0∞}

/-- **Singular integral operators are uniformly bounded in `L¹` on Hardy atoms.** Let `μ` be a
doubling measure with constant `D`, and `T` a bounded linear operator on `Lᵖ(μ)`, `1 ≤ p`, such that
`T b x = ∫ K x z (b z) dz` for almost every `x` off any closed ball outside which `b` vanishes
almost everywhere, where the strongly measurable kernel `K` satisfies Hörmander's condition
`∫_{dist x y' > 2 dist y y'} ‖K x y - K x y'‖ dx ≤ B` for all `y`, `y'`. If `f ∈ Lᵖ(μ)` is a
`(1, q)`-atom with `p ≤ q`, then `‖T f‖₁ ≤ D^{1 - 1/p} ‖T‖ + B`. -/
theorem eLpNorm_one_le_of_isHardyAtom_of_hormander {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (T : Lp 𝕜 p μ →L[ℝ] Lp F p μ) (hD : IsDoubling μ D)
    (hK : StronglyMeasurable (Function.uncurry K))
    (hB : ∀ y y', ∫⁻ x in {x | 2 * dist y y' < dist x y'}, ‖K x y - K x y'‖ₑ ∂μ ≤ B)
    (hrep : ∀ (b : Lp 𝕜 p μ) (y : X) (r : ℝ), (∀ᵐ x ∂μ, x ∉ closedBall y r → b x = 0) →
      ∀ᵐ x ∂μ, x ∉ closedBall y r → T b x = ∫ z, K x z (b z) ∂μ)
    {f : Lp 𝕜 p μ} {q : ℝ≥0∞} (hq : p ≤ q) (hf : IsHardyAtom f q μ) :
    eLpNorm (T f) 1 μ ≤ (D : ℝ≥0∞) ^ (1 - p.toReal⁻¹) * ‖T‖ₑ + B := by
  have hp1 : 1 ≤ p := Fact.out
  rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
  rcases hp1.eq_or_lt with rfl | hp
  · rw [← setLIntegral_univ]
    refine (T.setLIntegral_enorm_apply_le f univ).trans (le_trans ?_ le_self_add)
    simpa [Lp.eNorm_def] using mul_le_of_le_one_right' hf.eLpNorm_one_le_one
  rcases hf.mono_exponent hp1 hq with @⟨x₀, r, _, hr, hsupp, hnorm, hmean⟩ | ⟨_, hμ, hae⟩
  · rw [one_div, ← Lp.eNorm_def] at hnorm
    -- On a ball of infinite measure the size bound of an atom reads `‖f‖ₚ ≤ 0`.
    rcases eq_or_ne f 0 with rfl | h0
    · rw [map_zero, ← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _),
        eLpNorm_congr_ae (Lp.coeFn_zero F p μ), eLpNorm_zero]
      exact zero_le
    have hp' : p.toReal⁻¹ - 1 < 0 := sub_neg.2 <| by
      simpa using ENNReal.toReal_strict_mono ENNReal.one_ne_top (ENNReal.inv_lt_one.2 hp)
    have := hD.sigmaFinite_of_measure_ball_ne_top (x := x₀) hr fun htop ↦ h0 <| eNorm_eq_zero.1 <|
      le_bot_iff.1 <| hnorm.trans_eq (by rw [htop]; exact ENNReal.top_rpow_of_neg hp')
    rw [← setLIntegral_univ, ← union_compl_self (ball x₀ (2 * r))]
    refine (lintegral_union_le _ _ _).trans (add_le_add
      (T.setLIntegral_enorm_apply_le_of_enorm_le_of_measure_le hnorm
        (hD.measure_ball_two_mul_le x₀ r)) ?_)
    have hKf : AEStronglyMeasurable (fun x ↦ ∫ z, K x z (f z) ∂μ) μ :=
      ((ContinuousLinearMap.apply ℝ F).aestronglyMeasurable_comp₂
        (AEStronglyMeasurable.comp_snd hf.aestronglyMeasurable)
        hK.aestronglyMeasurable).integral_prod_right'
    have hrep' := hrep f x₀ r <|
      hsupp.mono fun y hy h ↦ hy fun h' ↦ h (ball_subset_closedBall h')
    refine (setLIntegral_mono_ae (s := (ball x₀ (2 * r))ᶜ) hKf.restrict.eNorm <| hrep'.mono
      fun x hx h ↦ (congrArg (‖·‖ₑ) <|
        hx fun h' ↦ h (closedBall_subset_ball (by linarith) h')).le).trans ?_
    have hK' := hK.sub (hK.comp_measurable (measurable_fst.prodMk (measurable_const (a := x₀))))
    refine (hf.integrable.lintegral_enorm_integral_le_of_integral_eq_zero hmean (L := (K · x₀))
      hK'.aestronglyMeasurable).trans ?_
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
  · rcases eq_or_ne μ 0 with rfl | h0
    · simp
    have : IsFiniteMeasure μ := ⟨hμ⟩
    rw [← setLIntegral_univ]
    refine (T.setLIntegral_enorm_apply_le_of_enorm_le_of_measure_le (s := univ) ?_
      (le_mul_of_one_le_left' (ENNReal.one_le_coe_iff.2 (hD.one_le h0)))).trans le_self_add
    rw [Lp.eNorm_def, eLpNorm_congr_ae hae, eLpNorm_const _ (zero_lt_one.trans hp).ne' h0,
      sub_eq_neg_add, ← ofReal_norm]
    refine le_trans ?_ (ENNReal.le_rpow_add _ _ _)
    rw [RCLike.norm_ofReal, abs_of_nonneg (by positivity), ← ENNReal.toReal_inv, one_div,
      ENNReal.rpow_neg_one]
    gcongr
    exact ENNReal.ofReal_toReal_le

/-- `ContinuousLinearMap.eLpNorm_one_le_of_isHardyAtom_of_hormander` for a bounded linear operator
`T` on `L²(μ)`, where `μ` is doubling with constant `D` and `T` is given off closed balls by a
strongly measurable kernel with Hörmander's condition: if `f ∈ L²(μ)` is a `(1, q)`-atom with
`2 ≤ q`, then `‖T f‖₁ ≤ D^{1/2} ‖T‖ + B`. -/
theorem eLpNorm_one_le_of_isHardyAtom_of_hormander_two
    (T : Lp 𝕜 2 μ →L[ℝ] Lp F 2 μ) (hD : IsDoubling μ D)
    (hK : StronglyMeasurable (Function.uncurry K))
    (hB : ∀ y y', ∫⁻ x in {x | 2 * dist y y' < dist x y'}, ‖K x y - K x y'‖ₑ ∂μ ≤ B)
    (hrep : ∀ (b : Lp 𝕜 2 μ) (y : X) (r : ℝ), (∀ᵐ x ∂μ, x ∉ closedBall y r → b x = 0) →
      ∀ᵐ x ∂μ, x ∉ closedBall y r → T b x = ∫ z, K x z (b z) ∂μ)
    {f : Lp 𝕜 2 μ} {q : ℝ≥0∞} (hq : 2 ≤ q) (hf : IsHardyAtom f q μ) :
    eLpNorm (T f) 1 μ ≤ (D : ℝ≥0∞) ^ (1 / 2 : ℝ) * ‖T‖ₑ + B := by
  have h : 1 - (2 : ℝ≥0∞).toReal⁻¹ = 1 / 2 := by norm_num
  simpa only [h] using T.eLpNorm_one_le_of_isHardyAtom_of_hormander hD hK hB hrep hq hf

end ContinuousLinearMap
