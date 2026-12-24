/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Carleson.AreaFunctional.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Sublinearity of the area functional

The area functional `A(F)(x)` (`MeasureTheory.Measure.areaFunctional`) is the `L²` seminorm,
over the cone `Γ(x)`, of `p ↦ ‖F p‖ₑ / μ (B(p.1, p.2)) ^ (1/2)`. Minkowski's inequality
therefore makes it subadditive, and it is homogeneous.

## Main results

In the namespace `MeasureTheory.Measure`:

* `areaFunctional_add_le`: `A(F + G)(x) ≤ A(F)(x) + A(G)(x)`.
* `areaFunctional_const_smul`: `A(c • F)(x) = ‖c‖ₑ * A(F)(x)`.

## References

* R. R. Coifman, Y. Meyer, E. M. Stein, *Some new function spaces and their applications to
  harmonic analysis*, J. Funct. Anal. **62** (1985), 304–335.
-/

public section

open MeasureTheory Metric Set TauCeti.Carleson
open scoped ENNReal

namespace MeasureTheory.Measure

variable {X E : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X}

variable [OpensMeasurableSpace X] [SecondCountableTopology X] [SFinite μ] in
private theorem measurable_measure_ball_fst_snd :
    Measurable fun p : X × ℝ => μ (ball p.1 p.2) := by
  have hS' : MeasurableSet {q : (X × ℝ) × X | dist q.2 q.1.1 < q.1.2} :=
    measurableSet_lt (measurable_snd.dist measurable_fst.fst) measurable_fst.snd
  simpa only [preimage_ofPred_eq, ball] using measurable_measure_prodMk_left (ν := μ) hS'

/-- The area functional as the `L²` seminorm of `p ↦ ‖F p‖ₑ * μ (B(p.1, p.2)) ^ (-1/2)`,
over the cone `Γ(x)`. -/
private theorem areaFunctional_eq_eLpNorm' {F : X × ℝ → E} [ENorm E] (x : X) :
    μ.areaFunctional F x =
      eLpNorm' (fun p => ‖F p‖ₑ * (μ (ball p.1 p.2))⁻¹ ^ (1 / 2 : ℝ)) 2
      ((μ.upperHalfSpaceMeasure).restrict (coneAt 1 x)) := by
  have h1 : μ.areaFunctional F x = (μ.areaFunctional F x ^ 2) ^ (1 / 2 : ℝ) := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [h1, areaFunctional_sq, eLpNorm'_eq_lintegral_eNorm]
  congr 1
  refine lintegral_congr fun p => ?_
  rw [eNorm_eq_self, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.rpow_two, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
    ENNReal.rpow_one, div_eq_mul_inv]

/-- **Subadditivity of the area functional.** If `‖F ·‖ₑ` and `‖G ·‖ₑ` are a.e. measurable
for `dμ dt / t`, then
`A(F + G)(x) ≤ A(F)(x) + A(G)(x)`. -/
theorem areaFunctional_add_le [OpensMeasurableSpace X] [SecondCountableTopology X] [SFinite μ]
    [SeminormedAddCommGroup E] {F G : X × ℝ → E}
    (hF : AEMeasurable (fun p => ‖F p‖ₑ) μ.upperHalfSpaceMeasure)
    (hG : AEMeasurable (fun p => ‖G p‖ₑ) μ.upperHalfSpaceMeasure) (x : X) :
    μ.areaFunctional (F + G) x ≤ μ.areaFunctional F x + μ.areaFunctional G x := by
  have hw : Measurable fun p : X × ℝ => (μ (ball p.1 p.2))⁻¹ ^ (1 / 2 : ℝ) :=
    (measurable_measure_ball_fst_snd.inv).pow_const _
  simp only [areaFunctional_eq_eLpNorm', eLpNorm'_eq_lintegral_eNorm, eNorm_eq_self]
  calc (∫⁻ p, (‖(F + G) p‖ₑ * (μ (ball p.1 p.2))⁻¹ ^ (1 / 2 : ℝ)) ^ (2 : ℝ)
        ∂(μ.upperHalfSpaceMeasure).restrict (coneAt 1 x)) ^ (1 / 2 : ℝ)
      ≤ (∫⁻ p, ((fun p => ‖F p‖ₑ * (μ (ball p.1 p.2))⁻¹ ^ (1 / 2 : ℝ)) +
          fun p => ‖G p‖ₑ * (μ (ball p.1 p.2))⁻¹ ^ (1 / 2 : ℝ)) p ^ (2 : ℝ)
          ∂(μ.upperHalfSpaceMeasure).restrict (coneAt 1 x)) ^ (1 / 2 : ℝ) := by
        gcongr with p
        simp only [Pi.add_apply, ← add_mul]
        gcongr
        exact eNorm_add_le _ _
    _ ≤ _ := ENNReal.lintegral_Lp_add_le (hF.mul hw.aemeasurable).restrict
        (hG.mul hw.aemeasurable).restrict one_le_two

/-- **Homogeneity of the area functional.** `A(c • F)(x) = ‖c‖ₑ * A(F)(x)`. -/
theorem areaFunctional_const_smul {𝕜 : Type*} [ENorm E] [NNNorm 𝕜] [SMul 𝕜 E]
    [ENormSMulClass 𝕜 E] (c : 𝕜) (F : X × ℝ → E) (x : X) :
    μ.areaFunctional (c • F) x = ‖c‖ₑ * μ.areaFunctional F x := by
  have hsq : μ.areaFunctional (c • F) x ^ 2 = (‖c‖ₑ * μ.areaFunctional F x) ^ 2 := by
    rw [areaFunctional_sq, mul_pow, areaFunctional_sq,
      ← lintegral_const_mul' (‖c‖ₑ ^ 2) _ (ENNReal.pow_ne_top eNorm_ne_top)]
    refine lintegral_congr fun p => ?_
    rw [Pi.smul_apply, eNorm_smul, mul_pow, div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
  rw [← ENNReal.rpow_one (μ.areaFunctional (c • F) x),
    ← ENNReal.rpow_one (‖c‖ₑ * μ.areaFunctional F x),
    show (1 : ℝ) = ((2 : ℕ) : ℝ) * (1 / 2) by norm_num, ENNReal.rpow_mul, ENNReal.rpow_mul,
    ENNReal.rpow_natCast, ENNReal.rpow_natCast, hsq]

end MeasureTheory.Measure
