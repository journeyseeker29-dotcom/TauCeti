/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Carleson.AreaIntegral

/-!
# The area functional of a tent space

For `F : X × ℝ → E` and a measure `μ` on the pseudometric space `X`, the **area functional** is
`A(F)(x) = (∫⁻ p ∈ Γ(x), ‖F p‖ₑ² / μ (B(p.1, p.2)) ∂(μ.upperHalfSpaceMeasure))^(1/2)`, the integral
over the cone `Γ(x)` of aperture one (`TauCeti.Carleson.coneAt`). On `ℝⁿ` it is the classical Lusin
area integral up to a constant. This file shows that `A(F)` is measurable when `‖F ·‖ₑ` is a.e.
measurable, and proves a localized form of `∫⁻ A(F)² ∂μ = ∫⁻ ‖F‖ₑ² dμ dt / t`.

## Main results

In the namespace `MeasureTheory.Measure`:

* `areaFunctional_sq`: the square of `A(F)(x)` is the cone integral.
* `measurable_areaFunctional`: `A(F)` is measurable when `‖F ·‖ₑ` is a.e. measurable.
* `setLIntegral_enorm_sq_le_mul_setLIntegral_areaFunctional_sq`: the localized bound.

## References

* R. R. Coifman, Y. Meyer, E. M. Stein, *Some new function spaces and their applications to
  harmonic analysis*, J. Funct. Anal. **62** (1985), 304–335.
-/

public section

open MeasureTheory Metric Set TauCeti.Carleson
open scoped ENNReal

namespace MeasureTheory.Measure

variable {X E : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [ENorm E] {μ : Measure X}

/-- The **area functional** of `F : X × ℝ → E` at `x ∈ X`:
`A(F)(x) = (∫⁻ p ∈ Γ(x), ‖F p‖ₑ² / μ (B(p.1, p.2)) ∂(μ.upperHalfSpaceMeasure))^(1/2)`, where
`Γ(x)` is the cone of aperture one with vertex `x`. -/
noncomputable def areaFunctional (μ : Measure X) (F : X × ℝ → E) (x : X) : ℝ≥0∞ :=
  (∫⁻ p in coneAt 1 x, ‖F p‖ₑ ^ 2 / μ (ball p.1 p.2) ∂μ.upperHalfSpaceMeasure) ^ (1 / 2 : ℝ)

/-- The square of the area functional is the integral over the cone. -/
theorem areaFunctional_sq (μ : Measure X) (F : X × ℝ → E) (x : X) :
    μ.areaFunctional F x ^ 2 =
      ∫⁻ p in coneAt 1 x, ‖F p‖ₑ ^ 2 / μ (ball p.1 p.2) ∂μ.upperHalfSpaceMeasure := by
  rw [areaFunctional, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

variable [OpensMeasurableSpace X] [SecondCountableTopology X]

/-- For a second countable `X` with measurable open sets and an s-finite `μ`, the measure of the
ball `B(p.1, p.2)` is a measurable function of `p : X × ℝ`. -/
private theorem measurable_measure_ball_fst_snd [SFinite μ] :
    Measurable fun p : X × ℝ => μ (ball p.1 p.2) := by
  have hS' : MeasurableSet {q : (X × ℝ) × X | dist q.2 q.1.1 < q.1.2} :=
    measurableSet_lt (measurable_snd.dist measurable_fst.fst) measurable_fst.snd
  simpa only [preimage_ofPred_eq, ball] using measurable_measure_prodMk_left (ν := μ) hS'

/-- The square of the area functional as an integral of an indicator kernel. -/private theorem areaFunctional_sq_eq_lintegral_indicator
    {F : X × ℝ → E} {g : X × ℝ → ℝ≥0∞} (hg : Measurable g)
    (hFg : (fun p => ‖F p‖ₑ) =ᵐ[μ.upperHalfSpaceMeasure] g) (x : X) :
    μ.areaFunctional F x ^ 2 =
      ∫⁻ p, {q : X × (X × ℝ) | q.2 ∈ coneAt 1 q.1}.indicator
        (fun q => g q.2 ^ 2 / μ (ball q.2.1 q.2.2)) (x, p) ∂μ.upperHalfSpaceMeasure := by
  have hS : MeasurableSet {q : X × (X × ℝ) | q.2 ∈ coneAt 1 q.1} :=
    measurableSet_lt (measurable_snd.fst.dist measurable_fst) (measurable_snd.snd.const_mul 1)
  rw [areaFunctional_sq, ← lintegral_indicator (measurableSet_coneAt 1 x)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae hFg] with p hp
  by_cases hxp : p ∈ coneAt 1 x <;> simp [hxp, hp]

/-- **Measurability of the area functional.** If `X` is second countable with measurable open sets
and `‖F ·‖ₑ` is a.e. measurable for `dμ dt / t`, then `A(F)` is measurable, for every measure `μ`
that is s-finite. -/
theorem measurable_areaFunctional [SFinite μ] {F : X × ℝ → E}
    (hF : AEMeasurable (fun p => ‖F p‖ₑ) μ.upperHalfSpaceMeasure) :
    Measurable (μ.areaFunctional F) := by
  obtain ⟨g, hg, hFg⟩ := hF
  have hS : MeasurableSet {q : X × (X × ℝ) | q.2 ∈ coneAt 1 q.1} :=
    measurableSet_lt (measurable_snd.fst.dist measurable_fst) (measurable_snd.snd.const_mul 1)
  have hK : Measurable ({q : X × (X × ℝ) | q.2 ∈ coneAt 1 q.1}.indicator
      (fun q => g q.2 ^ 2 / μ (ball q.2.1 q.2.2))) :=
    (((hg.comp measurable_snd).pow_const 2).div (measurable_measure_ball_fst_snd.comp measurable_snd)).indicator hS
  have hEq : μ.areaFunctional F = fun x =>
      (∫⁻ p, {q : X × (X × ℝ) | q.2 ∈ coneAt 1 q.1}.indicator
        (fun q => g q.2 ^ 2 / μ (ball q.2.1 q.2.2)) (x, p) ∂μ.upperHalfSpaceMeasure) ^
          (1 / 2 : ℝ) := by
    ext x
    rw [← areaFunctional_sq_eq_lintegral_indicator hg hFg x, areaFunctional]
  rw [hEq]
  exact hK.lintegral_prod_right'.pow_const _

/-- **Localized bound for the area functional.** Let `X` be second countable with measurable open
sets and let `μ` be finite on balls. Let `‖F ·‖ₑ` be a.e. measurable for `dμ dt / t`, let `S` be a
measurable set in `X × ℝ`, and let `E ⊆ X`. If `μ (B(p.1, p.2)) ≤ c * μ (B(p.1, p.2) ∩ E)` for
every `p ∈ S` with `0 < p.2`, then `∫⁻ p ∈ S, ‖F p‖ₑ² dμ dt / t ≤ c * ∫⁻ x ∈ E, A(F)(x)² ∂μ`. -/
theorem setLIntegral_enorm_sq_le_mul_setLIntegral_areaFunctional_sq
    (hfin : ∀ (x : X) (r : ℝ), μ (ball x r) ≠ ∞) {F : X × ℝ → E}
    (hF : AEMeasurable (fun p => ‖F p‖ₑ) μ.upperHalfSpaceMeasure) {S : Set (X × ℝ)}
    (hS : MeasurableSet S) {E' : Set X} {c : ℝ≥0∞}
    (hdens : ∀ p ∈ S, 0 < p.2 → μ (ball p.1 p.2) ≤ c * μ (ball p.1 p.2 ∩ E')) :
    ∫⁻ p in S, ‖F p‖ₑ ^ 2 ∂μ.upperHalfSpaceMeasure ≤
      c * ∫⁻ x in E', μ.areaFunctional F x ^ 2 ∂μ := by
  have : IsLocallyFiniteMeasure μ :=
    ⟨fun x => ⟨ball x 1, ball_mem_nhds x one_pos, (hfin x 1).lt_top⟩⟩
  obtain ⟨g, hg, hFg⟩ := hF
  have hFS : ∫⁻ p in S, ‖F p‖ₑ ^ 2 ∂μ.upperHalfSpaceMeasure =
      ∫⁻ p in S, g p ^ 2 ∂μ.upperHalfSpaceMeasure :=
    lintegral_congr_ae <| (ae_restrict_of_ae hFg).mono fun p hp => by dsimp only at hp ⊢; rw [hp]
  have hA (x : X) : μ.areaFunctional F x ^ 2 =
      ∫⁻ p in coneAt 1 x, g p ^ 2 / μ (ball p.1 p.2) ∂μ.upperHalfSpaceMeasure := by
    rw [areaFunctional_sq]
    exact lintegral_congr_ae <| (ae_restrict_of_ae hFg).mono fun p hp => by
      dsimp only at hp ⊢; rw [hp]
  have hgm : Measurable fun p => g p ^ 2 / μ (ball p.1 p.2) := (hg.pow_const 2).div measurable_measure_ball_fst_snd
  have hswap : ∫⁻ x in E', ∫⁻ p in coneAt 1 x, g p ^ 2 / μ (ball p.1 p.2)
      ∂μ.upperHalfSpaceMeasure ∂μ =
      ∫⁻ p, g p ^ 2 / μ (ball p.1 p.2) * μ (ball p.1 p.2 ∩ E') ∂μ.upperHalfSpaceMeasure := by
    simpa only [one_mul] using setLIntegral_setLIntegral_coneAt (μ := μ) measurable_dist
      hgm.aemeasurable 1 E'
  have hsupp : ∀ᵐ p ∂μ.upperHalfSpaceMeasure, p.1 ∈ μ.support := by
    rw [upperHalfSpaceMeasure_def]
    exact Measure.quasiMeasurePreserving_fst.ae Measure.support_mem_ae
  have hpos : ∀ᵐ p ∂μ.upperHalfSpaceMeasure, 0 < p.2 := μ.ae_snd_pos_upperHalfSpaceMeasure
  rw [hFS]
  simp_rw [hA]
  rw [hswap]
  by_cases hc : c = ∞
  · simp [hc]
  rw [← lintegral_const_mul' c _ hc]
  refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono_ae ?_)
  filter_upwards [hsupp, hpos] with p hp hpt
  by_cases hpS : p ∈ S
  · have hB0 : μ (ball p.1 p.2) ≠ 0 :=
      ((Measure.mem_support_iff_forall p.1).1 hp _ (ball_mem_nhds p.1 hpt)).ne'
    calc g p ^ 2 = g p ^ 2 / μ (ball p.1 p.2) * μ (ball p.1 p.2) :=
          (ENNReal.div_mul_cancel hB0 (hfin _ _)).symm
      _ ≤ g p ^ 2 / μ (ball p.1 p.2) * (c * μ (ball p.1 p.2 ∩ E')) := by
          gcongr
          exact hdens p hpS hpt
      _ = c * (g p ^ 2 / μ (ball p.1 p.2) * μ (ball p.1 p.2 ∩ E')) := by ring
  · simp [hpS]

end MeasureTheory.Measure
