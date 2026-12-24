/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Carleson.DualityLayers
import Mathlib.Order.Int.LeastGreatest

/-!
# Null pieces for the tent space duality inequality

Let `μ` be a locally finite doubling measure, positive on nonempty open sets, on a pseudometric
space whose open sets are measurable. The stopping-time tents `T(Ωⱼ)` are the tents over the
enlarged dyadic level sets
`Ωⱼ = {M_u(1_{{A(F) > 2ʲ}}) > 1/2}` of the area functional `A(F)`. This file shows that the
pairing `‖F‖ₑ * ‖G‖ₑ` integrates to zero over `⋂ⱼ T(Ωⱼ)` when `‖ν_G‖_C` and `∫⁻ A(F) ∂μ`
are finite, where `ν_G` is `dμ dt / t` with density `‖G ·‖ₑ²`.

## Main results

* `MeasureTheory.Measure.lintegral_enorm_mul_iInter_tent_eq_zero`: the pairing vanishes on
  `⋂ⱼ T(Ωⱼ)`.

## References

* R. R. Coifman, Y. Meyer, E. M. Stein, *Some new function spaces and their applications to
  harmonic analysis*, J. Funct. Anal. **62** (1985), 304–335.
-/

public section

open MeasureTheory Metric Set TauCeti Filter Topology
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} {D : ℝ≥0} {E₁ E₂ : Type*} [ENorm E₁] [ENorm E₂]

/-- An antitone family of sets indexed by `ℤ` splits the space into its successive differences
`T k \ T (k + 1)`, the intersection of all its members, and the complement of their union. -/
theorem univ_eq_iUnion_sdiff_union_iInter_union_compl {α : Type*} {T : ℤ → Set α}
    (hT : Antitone T) :
    (univ : Set α) = (⋃ k, T k \ T (k + 1)) ∪ (⋂ k, T k) ∪ (⋃ k, T k)ᶜ := by
  ext p
  simp only [mem_univ, mem_union, mem_iUnion, mem_iInter, mem_compl_iff, true_iff]
  by_cases hu : ∃ k, p ∈ T k
  · by_cases hi : ∀ k, p ∈ T k
    · exact Or.inl (Or.inr hi)
    · push Not at hi
      obtain ⟨k₁, hk₁⟩ := hu
      obtain ⟨k₂, hk₂⟩ := hi
      obtain ⟨k, hk, hmax⟩ := Int.exists_greatest_of_bdd (P := fun k => p ∈ T k)
        ⟨k₂ - 1, fun k hk => by
          by_contra hlt
          exact hk₂ (hT (by omega) hk)⟩ ⟨k₁, hk₁⟩
      refine Or.inl (Or.inl ⟨k, hk, fun h => ?_⟩)
      have := hmax (k + 1) h
      omega
  · exact Or.inr hu

variable [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]

omit [OpensMeasurableSpace X] [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] in
theorem antitone_tent_enlargedLevel {F : X × ℝ → E₁} :
    Antitone fun k => tent {x | (1 / 2 : ℝ≥0∞) < uncenteredMaximalFunction μ
      (({y | (2 : ℝ≥0∞) ^ k < μ.areaFunctional F y}).indicator (fun _ => (1 : ℝ≥0∞))) x} :=
  fun k₁ k₂ hk => tent_mono fun x hx => by
  refine lt_of_lt_of_le hx (uncenteredMaximalFunction_mono_ae (.of_forall fun z => ?_))
  exact enorm_le_enorm <| indicator_le_indicator_of_subset
    (fun y hy => (ENNReal.zpow_le_of_le one_le_two hk).trans_lt hy) (fun _ => zero_le) z

/-- **The pairing vanishes on the intersection of the stopping-time tents.** Let `μ` be a locally
finite doubling measure with constant `D`, positive on nonempty open sets. If `‖F ·‖ₑ` and
`‖G ·‖ₑ` are a.e. measurable for `dμ dt / t`, `‖ν_G‖_C` and `∫⁻ A(F) ∂μ` are finite, and
`Ωⱼ = {M_u(1_{{A(F) > 2ʲ}}) > 1/2}`, then `∫⁻ ‖F p‖ₑ * ‖G p‖ₑ dμ dt / t = 0` over
`⋂ⱼ T(Ωⱼ)`. -/
theorem lintegral_enorm_mul_iInter_tent_eq_zero (hD : IsDoubling μ D) {F : X × ℝ → E₁}
    {G : X × ℝ → E₂} (hF : AEMeasurable (fun p => ‖F p‖ₑ) μ.upperHalfSpaceMeasure)
    (hG : AEMeasurable (fun p => ‖G p‖ₑ) μ.upperHalfSpaceMeasure)
    (hGtop : (μ.squareFunctionMeasure G).carlesonNorm μ ≠ ∞)
    (hFtop : ∫⁻ x, μ.areaFunctional F x ∂μ ≠ ∞) :
    let Ω : ℤ → Set X := fun j => {x | (1 / 2 : ℝ≥0∞) < uncenteredMaximalFunction μ
      (({y | (2 : ℝ≥0∞) ^ j < μ.areaFunctional F y}).indicator (fun _ => (1 : ℝ≥0∞))) x}
    ∫⁻ p in (⋂ k, tent (Ω k)), ‖F p‖ₑ * ‖G p‖ₑ ∂μ.upperHalfSpaceMeasure = 0 := by
  intro Ω
  have : SecondCountableTopology X := secondCountableTopology_of_isDoubling hD
  have : SFinite μ := inferInstance
  set νG := μ.squareFunctionMeasure G
  set A := μ.areaFunctional F
  let O : ℤ → Set X := fun j => {x | (2 : ℝ≥0∞) ^ j < A x}
  let T : ℤ → Set (X × ℝ) := fun j => tent (Ω j)
  have hA : Measurable A := measurable_areaFunctional hF
  have hO_meas : ∀ j : ℤ, MeasurableSet (O j) := fun j => measurableSet_lt measurable_const hA
  have hΩ_bound : ∀ k : ℤ, μ (Ω k) ≤ 2 * (D : ℝ≥0∞) ^ 2 * μ (O k) := fun k => by
    have hw := mul_meas_lt_uncenteredMaximalFunction_le hD
      ((O k).indicator (fun _ => (1 : ℝ≥0∞))) (1 / 2)
    simp only [enorm_eq_self] at hw
    calc μ (Ω k) = 2 * ((1 / 2 : ℝ≥0∞) * μ (Ω k)) := by
          rw [← mul_assoc, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
      _ ≤ 2 * ((D : ℝ≥0∞) ^ 2 * μ (O k)) := by
          gcongr; exact hw.trans (by gcongr; exact lintegral_indicator_one_le _)
      _ = 2 * (D : ℝ≥0∞) ^ 2 * μ (O k) := by ring
  have hνG : ∀ s, νG s = ∫⁻ p in s, ‖G p‖ₑ ^ 2 ∂μ.upperHalfSpaceMeasure := fun s =>
    squareFunctionMeasure_apply μ G
  have hG_inter : νG (⋂ k, T k) = 0 := by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
    rw [zero_add]
    set M : ℝ≥0∞ := 2 * (D : ℝ≥0∞) ^ 4 * νG.carlesonNorm μ * ∫⁻ x, A x ∂μ
    have hM : M ≠ ∞ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num)
      (ENNReal.pow_ne_top ENNReal.coe_ne_top)) hGtop) hFtop
    obtain ⟨k, hk⟩ := ENNReal.exists_nat_mul_gt (ENNReal.coe_ne_zero.2 hε.ne') hM
    have hmarkov : (2 : ℝ≥0∞) ^ (k : ℤ) * μ (O k) ≤ ∫⁻ x, A x ∂μ :=
      calc (2 : ℝ≥0∞) ^ (k : ℤ) * μ (O k) = ∫⁻ _ in O k, (2 : ℝ≥0∞) ^ (k : ℤ) ∂μ :=
            (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ x in O k, A x ∂μ := setLIntegral_mono' (hO_meas k) fun x hx => le_of_lt hx
        _ ≤ ∫⁻ x, A x ∂μ := setLIntegral_le_lintegral _ _
    have hle : (2 : ℝ≥0∞) ^ k * νG (⋂ j, T j) ≤ M :=
      calc (2 : ℝ≥0∞) ^ k * νG (⋂ j, T j) ≤ (2 : ℝ≥0∞) ^ k * νG (T k) := by
            gcongr; exact iInter_subset T (k : ℤ)
        _ ≤ (2 : ℝ≥0∞) ^ k * ((D : ℝ≥0∞) ^ 2 * νG.carlesonNorm μ * μ (Ω k)) := by
            gcongr; exact hD.measure_tent_le_carlesonNorm_mul _ (Ω k)
        _ ≤ (2 : ℝ≥0∞) ^ k * ((D : ℝ≥0∞) ^ 2 * νG.carlesonNorm μ *
              (2 * (D : ℝ≥0∞) ^ 2 * μ (O k))) := by gcongr; exact hΩ_bound k
        _ = 2 * (D : ℝ≥0∞) ^ 4 * νG.carlesonNorm μ * ((2 : ℝ≥0∞) ^ (k : ℤ) * μ (O k)) := by
            rw [zpow_natCast]; ring
        _ ≤ M := by gcongr
    refine (ENNReal.mul_le_mul_iff_right (pow_ne_zero k (by norm_num))
      (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)).1 (hle.trans (hk.le.trans ?_))
    gcongr
    exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
  rw [hνG, (lintegral_eq_zero_iff' (hG.pow_const 2).restrict).symm] at hG_inter
  refine (lintegral_eq_zero_iff' (hF.mul hG).restrict).2 ?_
  filter_upwards [hG_inter] with p hp
  simp_all

end MeasureTheory.Measure
