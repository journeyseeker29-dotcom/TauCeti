/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.MaximalFunction.Uncentered.Enlargement
public import TauCeti.MeasureTheory.Measure.Carleson.AreaFunctional
public import TauCeti.MeasureTheory.Measure.Carleson.Tent

/-!
# Stopping-time layers for the duality of tent spaces

Let `μ` be a measure on a pseudometric space `X` and let `F` be a function on `X × ℝ` with area
functional `A(F)` of aperture `1`. For a level `c` let `O = {A(F) > c}` and let `O*` be the maximal
enlargement of `O`. The estimates here are for the part `T(U) \ T(O*)` of the tent over a set `U`.
A point `(y, t)` in it has a ball `B(y, t) ⊆ U` that is not contained in `O*`, so at least one half
of the ball lies outside `O`, where `A(F) ≤ c`.

The proof of the duality of Coifman, Meyer and Stein cuts the upper half-space into the layers
`T(O_k*) \ T(O_{k+1}*)` for the levels `2ᵏ`, `k ∈ ℤ`, and sums the second estimate over them.

## Main results

* `MeasureTheory.Measure.setLIntegral_enorm_sq_tent_sdiff_le`: the integral of `‖F‖ₑ²` over the
  layer is at most `2 * c² * μ U`.
* `TauCeti.IsDoubling.setLIntegral_enorm_mul_enorm_tent_sdiff_le`: the integral of `‖F‖ₑ * ‖G‖ₑ`
  over the layer is at most `2 * D * ‖ν_G‖_C^(1/2) * (c * μ U)` if `μ` is doubling with constant
  `D`; `ν_G` is the measure with density `‖G‖ₑ²`.

## References

* R. R. Coifman, Y. Meyer, E. M. Stein, *Some new function spaces and their applications to
  harmonic analysis*, J. Funct. Anal. **62** (1985), 304–335.
-/

public section

open MeasureTheory Metric Set TauCeti
open scoped ENNReal NNReal

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} {E E' : Type*} [ENorm E] [ENorm E']

/-- **The square integral over a stopping-time layer.** Let `X` be second countable with measurable
open sets and let `μ` be finite on balls. Let `O*` be the maximal enlargement of the set where the
area functional of `F` exceeds `c`. Then, for every `F : X × ℝ → E` and every `U ⊆ X`, measurable or
not, the integral of `‖F ·‖ₑ²` over `T(U) \ T(O*)` with respect to `μ.upperHalfSpaceMeasure` is at
most `2 * c² * μ U`. -/
theorem MeasureTheory.Measure.setLIntegral_enorm_sq_tent_sdiff_le [SecondCountableTopology X]
    (hfin : ∀ (x : X) (r : ℝ), μ (ball x r) ≠ ∞) (F : X × ℝ → E) (U : Set X) (c : ℝ≥0∞) :
    ∫⁻ p in tent U \ tent (maximalEnlargement μ {x | c < μ.areaFunctional 1 F x}),
      ‖F p‖ₑ ^ 2 ∂μ.upperHalfSpaceMeasure ≤ 2 * c ^ 2 * μ U := by
  calc ∫⁻ p in tent U \ tent (maximalEnlargement μ {x | c < μ.areaFunctional 1 F x}),
        ‖F p‖ₑ ^ 2 ∂μ.upperHalfSpaceMeasure
      ≤ 2 * ∫⁻ x in U \ {x | c < μ.areaFunctional 1 F x}, μ.areaFunctional 1 F x ^ 2 ∂μ := by
        refine setLIntegral_enorm_sq_le_mul_setLIntegral_areaFunctional_sq hfin one_pos F
          ((measurableSet_tent _).diff (measurableSet_tent _)) fun p hp _ => ?_
        have hU := mem_tent.1 hp.1
        rw [one_mul, ← inter_sdiff_assoc, inter_eq_left.2 hU.2]
        exact measure_ball_le_two_mul_measure_sdiff_of_not_subset_maximalEnlargement (hfin _ _)
          fun h => hp.2 (mem_tent.2 ⟨hU.1, h⟩)
    _ ≤ 2 * ∫⁻ _ in U \ {x | c < μ.areaFunctional 1 F x}, c ^ 2 ∂μ := by
        refine mul_le_mul' le_rfl (setLIntegral_mono measurable_const fun x hx => ?_)
        have hx' : μ.areaFunctional 1 F x ≤ c := by
          simpa only [mem_ofPred_eq, not_lt] using hx.2
        exact pow_le_pow_left₀ zero_le hx' 2
    _ ≤ 2 * c ^ 2 * μ U := by
        rw [setLIntegral_const, mul_assoc]
        exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (measure_mono sdiff_subset))

/-- **The duality pairing over a stopping-time layer.** Let `μ` be a locally finite doubling measure
with constant `D` that is positive on nonempty open sets, on a space with measurable open sets, and
let `‖F ·‖ₑ` and `‖G ·‖ₑ` be a.e. measurable for `μ.upperHalfSpaceMeasure`. Let `O*` be the maximal
enlargement of the set where the area functional of `F` exceeds `c`. Then, for every `U ⊆ X`, the
integral of `‖F ·‖ₑ * ‖G ·‖ₑ` over `T(U) \ T(O*)` is at most `2 * D * ‖ν_G‖_C^(1/2) * (c * μ U)`,
where `‖ν_G‖_C` is the Carleson norm of the measure `μ.squareFunctionMeasure G` with density
`‖G ·‖ₑ²`. -/
theorem TauCeti.IsDoubling.setLIntegral_enorm_mul_enorm_tent_sdiff_le [IsLocallyFiniteMeasure μ]
    [μ.IsOpenPosMeasure] {D : ℝ≥0} (hD : IsDoubling μ D) {F : X × ℝ → E} {G : X × ℝ → E'}
    (hF : AEMeasurable (fun p => ‖F p‖ₑ) μ.upperHalfSpaceMeasure)
    (hG : AEMeasurable (fun p => ‖G p‖ₑ) μ.upperHalfSpaceMeasure) (U : Set X) (c : ℝ≥0∞) :
    ∫⁻ p in tent U \ tent (maximalEnlargement μ {x | c < μ.areaFunctional 1 F x}),
      ‖F p‖ₑ * ‖G p‖ₑ ∂μ.upperHalfSpaceMeasure ≤
        2 * D * (μ.squareFunctionMeasure G).carlesonNorm μ ^ (1 / 2 : ℝ) * (c * μ U) := by
  have : SecondCountableTopology X := secondCountableTopology_of_isDoubling hD
  set N := (μ.squareFunctionMeasure G).carlesonNorm μ
  set R := tent U \ tent (maximalEnlargement μ {x | c < μ.areaFunctional 1 F x})
  have hR : MeasurableSet R := (measurableSet_tent _).diff (measurableSet_tent _)
  have hFR : ∫⁻ p in R, ‖F p‖ₑ ^ 2 ∂μ.upperHalfSpaceMeasure ≤ 2 * c ^ 2 * μ U :=
    Measure.setLIntegral_enorm_sq_tent_sdiff_le hD.measure_ball_ne_top F U c
  have hGR : ∫⁻ p in R, ‖G p‖ₑ ^ 2 ∂μ.upperHalfSpaceMeasure ≤ D ^ 2 * N * μ U := by
    rw [← Measure.squareFunctionMeasure_apply μ G hR.nullMeasurableSet]
    exact (measure_mono sdiff_subset).trans (hD.measure_tent_le_carlesonNorm_mul _ _)
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.upperHalfSpaceMeasure.restrict R)
    Real.HolderConjugate.two_two hF.restrict hG.restrict
  simp only [Pi.mul_apply, ENNReal.rpow_two] at hcs
  have hsq (a : ℝ≥0∞) : (a ^ 2) ^ (1 / 2 : ℝ) = a := by
    rw [one_div]
    exact ENNReal.pow_rpow_inv_natCast two_ne_zero a
  have hU : μ U ^ (1 / 2 : ℝ) * μ U ^ (1 / 2 : ℝ) = μ U := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← pow_two, hsq]
  have h2 : (2 : ℝ≥0∞) ^ (1 / 2 : ℝ) ≤ 2 :=
    (ENNReal.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)).trans_eq (ENNReal.rpow_one 2)
  calc ∫⁻ p in R, ‖F p‖ₑ * ‖G p‖ₑ ∂μ.upperHalfSpaceMeasure
      ≤ (2 * c ^ 2 * μ U) ^ (1 / 2 : ℝ) * (D ^ 2 * N * μ U) ^ (1 / 2 : ℝ) :=
        hcs.trans (mul_le_mul' (ENNReal.rpow_le_rpow hFR (by norm_num))
          (ENNReal.rpow_le_rpow hGR (by norm_num)))
    _ = 2 ^ (1 / 2 : ℝ) * D * N ^ (1 / 2 : ℝ) *
          (c * (μ U ^ (1 / 2 : ℝ) * μ U ^ (1 / 2 : ℝ))) := by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2), hsq]
        ring
    _ ≤ 2 * D * N ^ (1 / 2 : ℝ) * (c * μ U) := by
        rw [hU]
        gcongr
