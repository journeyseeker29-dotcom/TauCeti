/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Carleson.DualityLayers
public import TauCeti.MeasureTheory.Integral.LayerCake.DyadicLevelSums
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Order.Int.LeastGreatest

/-!
# The tent space `T¹₂`–`T^∞₂` duality inequality

Let `μ` be a locally finite doubling measure, positive on nonempty open sets, on a pseudometric
space whose open sets are measurable. For `F, G` on the upper half-space with `‖F ·‖ₑ` and
`‖G ·‖ₑ` a.e. measurable for `dμ dt / t`,
`∫⁻ ‖F p‖ₑ * ‖G p‖ₑ dμ dt / t ≤ 16 * D³ * (∫⁻ A(F) ∂μ) * ‖ν_G‖_C^(1/2)`,
where `A(F)` is the area functional and `ν_G` is `dμ dt / t` with density `‖G ·‖ₑ²`.

## Main results

* `MeasureTheory.Measure.lintegral_enorm_mul_le_lintegral_areaFunctional_mul_carlesonNorm`:
  the Coifman–Meyer–Stein duality inequality.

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
private theorem univ_eq_iUnion_sdiff_union_iInter_union_compl {α : Type*} {T : ℤ → Set α}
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

/-- If balls have finite measure, `O` is measurable and `p` is not in the tent over
`{M_u(1_O) > 1/2}`, then `μ (B(p.1, p.2)) ≤ 2 * μ (B(p.1, p.2) \ O)`. -/
private theorem measure_ball_le_two_mul_measure_sdiff_of_notMem_tent
    (hfin : ∀ (x : X) (r : ℝ), μ (ball x r) ≠ ∞) {O : Set X} (hO : MeasurableSet O)
    {p : X × ℝ} (hp : p ∉ tent {x | (1 / 2 : ℝ≥0∞) <
      uncenteredMaximalFunction μ (O.indicator (fun _ => (1 : ℝ≥0∞))) x}) :
    μ (ball p.1 p.2) ≤ 2 * μ (ball p.1 p.2 \ O) := by
  rcases eq_or_ne (μ (ball p.1 p.2)) 0 with h0 | hpos
  · simp [h0]
  have hp2 : 0 < p.2 := not_le.1 fun hle => hpos (by simp [ball_eq_empty.2 hle])
  obtain ⟨x, hxball, hxnot⟩ := not_subset.1 fun hs => hp (mem_tent.2 ⟨hp2, hs⟩)
  exact hO.nullMeasurableSet.measure_ball_le_two_mul_measure_sdiff_of_uncenteredMaximalFunction_indicator_le_half
    (hfin _ _) hxball (not_lt.1 hxnot)

/-- The enlarged level sets `Ωⱼ = {M_u(1_{Oⱼ}) > 1/2}` of the area functional of `F`. -/
private def enlargedLevel (μ : Measure X) (F : X × ℝ → E₁) (j : ℤ) : Set X :=
  {x | (1 / 2 : ℝ≥0∞) < uncenteredMaximalFunction μ
    (({y | (2 : ℝ≥0∞) ^ j < μ.areaFunctional F y}).indicator (fun _ => (1 : ℝ≥0∞))) x}

omit [OpensMeasurableSpace X] [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] in
private theorem antitone_tent_enlargedLevel {F : X × ℝ → E₁} :
    Antitone fun k => tent (enlargedLevel μ F k) := fun k₁ k₂ hk => tent_mono fun x hx => by
  refine lt_of_lt_of_le hx (uncenteredMaximalFunction_mono_ae (.of_forall fun z => ?_))
  exact enorm_le_enorm <| indicator_le_indicator_of_subset
    (fun y hy => (ENNReal.zpow_le_of_le one_le_two hk).trans_lt hy) (fun _ => zero_le) z

/-- **The duality inequality in the finite case.** If `‖ν_G‖_C` and `∫⁻ A(F) ∂μ` are finite,
the pairing is at most `16 * D³ * (∫⁻ A(F) ∂μ) * ‖ν_G‖_C^(1/2)`. -/
private theorem lintegral_enorm_mul_le_of_finite (hD : IsDoubling μ D) {F : X × ℝ → E₁}
    {G : X × ℝ → E₂} (hF : AEMeasurable (fun p => ‖F p‖ₑ) μ.upperHalfSpaceMeasure)
    (hG : AEMeasurable (fun p => ‖G p‖ₑ) μ.upperHalfSpaceMeasure)
    (hGtop : (μ.squareFunctionMeasure G).carlesonNorm μ ≠ ∞)
    (hFtop : ∫⁻ x, μ.areaFunctional F x ∂μ ≠ ∞) :
    ∫⁻ p, ‖F p‖ₑ * ‖G p‖ₑ ∂μ.upperHalfSpaceMeasure ≤
      16 * (D : ℝ≥0∞) ^ 3 * (∫⁻ x, μ.areaFunctional F x ∂μ) *
        ((μ.squareFunctionMeasure G).carlesonNorm μ) ^ (1 / 2 : ℝ) := by
  have : SecondCountableTopology X := secondCountableTopology_of_isDoubling hD
  have : SFinite μ := inferInstance
  have hfin : ∀ (x : X) (r : ℝ), μ (ball x r) ≠ ∞ := hD.measure_ball_ne_top
  set νG := μ.squareFunctionMeasure G
  set A := μ.areaFunctional F
  let O : ℤ → Set X := fun j => {x | (2 : ℝ≥0∞) ^ j < A x}
  let Ω : ℤ → Set X := enlargedLevel μ F
  let T : ℤ → Set (X × ℝ) := fun j => tent (Ω j)
  have hA : Measurable A := measurable_areaFunctional hF
  have hO_meas : ∀ j : ℤ, MeasurableSet (O j) := fun j => measurableSet_lt measurable_const hA
  have hT_meas : ∀ j : ℤ, MeasurableSet (T j) := fun j => measurableSet_tent (Ω j)
  have hΩ_bound : ∀ k : ℤ, μ (Ω k) ≤ 2 * (D : ℝ≥0∞) ^ 2 * μ (O k) := fun k => by
    have hw := mul_meas_lt_uncenteredMaximalFunction_le hD
      ((O k).indicator (fun _ => (1 : ℝ≥0∞))) (1 / 2)
    simp only [enorm_eq_self] at hw
    calc μ (Ω k) = 2 * ((1 / 2 : ℝ≥0∞) * μ (Ω k)) := by
          rw [← mul_assoc, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
      _ ≤ 2 * ((D : ℝ≥0∞) ^ 2 * μ (O k)) := by
          gcongr; exact hw.trans (by gcongr; exact lintegral_indicator_one_le _)
      _ = 2 * (D : ℝ≥0∞) ^ 2 * μ (O k) := by ring
  -- The intersection of all the tents is null for the pairing.
  have hνG : ∀ s, νG s = ∫⁻ p in s, ‖G p‖ₑ ^ 2 ∂μ.upperHalfSpaceMeasure := fun s =>
    squareFunctionMeasure_apply μ G
  have hinter : ∫⁻ p in (⋂ k, T k), ‖F p‖ₑ * ‖G p‖ₑ ∂μ.upperHalfSpaceMeasure = 0 := by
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
  -- Outside the union of all the tents, `A(F) = 0` on at least half of every ball.
  have hcompl : ∫⁻ p in (⋃ k, T k)ᶜ, ‖F p‖ₑ * ‖G p‖ₑ ∂μ.upperHalfSpaceMeasure = 0 := by
    let Z : Set X := {x | A x = 0}
    have hO_anti : Antitone O := fun i j hij x hx =>
      (ENNReal.zpow_le_of_le one_le_two hij).trans_lt hx
    have hF_compl : ∫⁻ p in (⋃ k, T k)ᶜ, ‖F p‖ₑ ^ 2 ∂μ.upperHalfSpaceMeasure = 0 := by
      have h1 := setLIntegral_enorm_sq_le_mul_setLIntegral_areaFunctional_sq hfin hF
        (MeasurableSet.iUnion hT_meas).compl (E' := Z) (c := 2) fun p hp hpos => by
          have htend : Tendsto (fun n : ℕ => μ (ball p.1 p.2 \ O (-(n : ℤ)))) atTop
              (𝓝 (μ (ball p.1 p.2 ∩ Z))) := by
            have heq : (⋂ n : ℕ, ball p.1 p.2 \ O (-(n : ℤ))) = ball p.1 p.2 ∩ Z := by
              ext x
              simp only [mem_iInter, mem_sdiff, mem_inter_iff, mem_ofPred_eq, Z]
              refine ⟨fun hx => ⟨(hx 0).1, le_antisymm (ENNReal.le_of_forall_pos_le_add
                fun ε hε _ => ?_) zero_le⟩, fun ⟨hx1, hx2⟩ n => ⟨hx1, by simp [hx2]⟩⟩
              rw [zero_add]
              obtain ⟨n, hn⟩ := ENNReal.exists_inv_two_pow_lt (ENNReal.coe_ne_zero.2 hε.ne')
              refine (not_lt.1 (hx n).2).trans ?_
              rw [ENNReal.zpow_neg, zpow_natCast, ENNReal.inv_pow]
              exact hn.le
            rw [← heq]
            exact tendsto_measure_iInter_atTop
              (fun n => (measurableSet_ball.diff (hO_meas _)).nullMeasurableSet)
              (fun m n hmn => sdiff_subset_sdiff_right (hO_anti (by omega)))
              ⟨0, ne_top_of_le_ne_top (hfin _ _) (measure_mono sdiff_subset)⟩
          refine ge_of_tendsto (ENNReal.Tendsto.const_mul htend (Or.inr (by norm_num)))
            (Eventually.of_forall fun n => ?_)
          exact measure_ball_le_two_mul_measure_sdiff_of_notMem_tent hfin (hO_meas _) hpos
            (fun hk => hp (mem_iUnion.2 ⟨-(n : ℤ), hk⟩))
      have hZ0 : ∫⁻ x in Z, A x ^ 2 ∂μ = 0 := by
        refine (lintegral_eq_zero_iff' (hA.pow_const 2).aemeasurable.restrict).2 ?_
        exact ae_restrict_of_forall_mem (measurableSet_eq_fun hA measurable_const)
          fun x hx => by simp_all [Z]
      rw [hZ0, mul_zero] at h1
      exact nonpos_iff_eq_zero.1 h1
    refine (lintegral_eq_zero_iff' (hF.mul hG).restrict).2 ?_
    filter_upwards [(lintegral_eq_zero_iff' (hF.pow_const 2).restrict).1 hF_compl] with p hp
    simp_all
  -- Split the integral into the layers and apply the layer bound.
  have hsum : ∫⁻ p, ‖F p‖ₑ * ‖G p‖ₑ ∂μ.upperHalfSpaceMeasure ≤
      ∑' k : ℤ, ∫⁻ p in T k \ T (k + 1), ‖F p‖ₑ * ‖G p‖ₑ ∂μ.upperHalfSpaceMeasure := by
    rw [← setLIntegral_univ, univ_eq_iUnion_sdiff_union_iInter_union_compl
      (antitone_tent_enlargedLevel (F := F))]
    calc ∫⁻ p in ((⋃ k, T k \ T (k + 1)) ∪ (⋂ k, T k)) ∪ (⋃ k, T k)ᶜ,
          ‖F p‖ₑ * ‖G p‖ₑ ∂μ.upperHalfSpaceMeasure
        ≤ (∫⁻ p in (⋃ k, T k \ T (k + 1)) ∪ (⋂ k, T k), ‖F p‖ₑ * ‖G p‖ₑ ∂μ.upperHalfSpaceMeasure)
            + ∫⁻ p in (⋃ k, T k)ᶜ, ‖F p‖ₑ * ‖G p‖ₑ ∂μ.upperHalfSpaceMeasure :=
          lintegral_union_le _ _ _
      _ ≤ ((∫⁻ p in (⋃ k, T k \ T (k + 1)), ‖F p‖ₑ * ‖G p‖ₑ ∂μ.upperHalfSpaceMeasure) +
            ∫⁻ p in (⋂ k, T k), ‖F p‖ₑ * ‖G p‖ₑ ∂μ.upperHalfSpaceMeasure) + 0 := by
          rw [hcompl]; gcongr; exact lintegral_union_le _ _ _
      _ = ∫⁻ p in (⋃ k, T k \ T (k + 1)), ‖F p‖ₑ * ‖G p‖ₑ ∂μ.upperHalfSpaceMeasure := by
          rw [hinter, add_zero, add_zero]
      _ ≤ ∑' k : ℤ, ∫⁻ p in T k \ T (k + 1), ‖F p‖ₑ * ‖G p‖ₑ ∂μ.upperHalfSpaceMeasure :=
          lintegral_iUnion_le _ _
  calc ∫⁻ p, ‖F p‖ₑ * ‖G p‖ₑ ∂μ.upperHalfSpaceMeasure
      ≤ ∑' k : ℤ, ∫⁻ p in T k \ T (k + 1), ‖F p‖ₑ * ‖G p‖ₑ ∂μ.upperHalfSpaceMeasure := hsum
    _ ≤ ∑' k : ℤ, 4 * (D : ℝ≥0∞) * νG.carlesonNorm μ ^ (1 / 2 : ℝ) *
          ((2 : ℝ≥0∞) ^ k * μ (Ω k)) :=
        ENNReal.tsum_le_tsum fun k => setLIntegral_enorm_mul_tent_diff_le hD hF hG k
    _ = 4 * (D : ℝ≥0∞) * νG.carlesonNorm μ ^ (1 / 2 : ℝ) *
          ∑' k : ℤ, (2 : ℝ≥0∞) ^ k * μ (Ω k) := ENNReal.tsum_mul_left
    _ ≤ 4 * (D : ℝ≥0∞) * νG.carlesonNorm μ ^ (1 / 2 : ℝ) *
          ∑' k : ℤ, (2 : ℝ≥0∞) ^ k * (2 * (D : ℝ≥0∞) ^ 2 * μ (O k)) := by
        gcongr with k; exact hΩ_bound k
    _ = 8 * (D : ℝ≥0∞) ^ 3 * νG.carlesonNorm μ ^ (1 / 2 : ℝ) *
          ∑' k : ℤ, (2 : ℝ≥0∞) ^ k * μ (O k) := by
        simp_rw [show ∀ k : ℤ, (2 : ℝ≥0∞) ^ k * (2 * (D : ℝ≥0∞) ^ 2 * μ (O k)) =
          (2 * (D : ℝ≥0∞) ^ 2) * ((2 : ℝ≥0∞) ^ k * μ (O k)) from fun k => by ring,
          ENNReal.tsum_mul_left]
        ring
    _ ≤ 8 * (D : ℝ≥0∞) ^ 3 * νG.carlesonNorm μ ^ (1 / 2 : ℝ) * (2 * ∫⁻ x, A x ∂μ) := by
        gcongr; exact tsum_two_zpow_mul_measure_two_zpow_lt_le hA
    _ = 16 * (D : ℝ≥0∞) ^ 3 * (∫⁻ x, A x ∂μ) * νG.carlesonNorm μ ^ (1 / 2 : ℝ) := by ring

/-- If `‖ν_G‖_C = 0`, then the pairing of `F` and `G` vanishes. -/
private theorem lintegral_enorm_mul_eq_zero_of_carlesonNorm_zero (hD : IsDoubling μ D)
    {F : X × ℝ → E₁} {G : X × ℝ → E₂}
    (hF : AEMeasurable (fun p => ‖F p‖ₑ) μ.upperHalfSpaceMeasure)
    (hG : AEMeasurable (fun p => ‖G p‖ₑ) μ.upperHalfSpaceMeasure)
    (hG0 : (μ.squareFunctionMeasure G).carlesonNorm μ = 0) :
    ∫⁻ p, ‖F p‖ₑ * ‖G p‖ₑ ∂μ.upperHalfSpaceMeasure = 0 := by
  have htent0 : ∫⁻ p in tent (univ : Set X), ‖G p‖ₑ ^ 2 ∂μ.upperHalfSpaceMeasure = 0 := by
    rw [← squareFunctionMeasure_apply]
    simpa [hG0] using hD.measure_tent_le_carlesonNorm_mul (μ.squareFunctionMeasure G) univ
  rw [tent_univ] at htent0
  have hpos : ∀ᵐ p ∂μ.upperHalfSpaceMeasure, p ∈ (univ : Set X) ×ˢ Ioi (0 : ℝ) := by
    filter_upwards [μ.ae_snd_pos_upperHalfSpaceMeasure] with p hp using ⟨mem_univ _, hp⟩
  have hsq := (lintegral_eq_zero_iff' (hG.pow_const 2).restrict).1 htent0
  rw [ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Ioi)] at hsq
  refine (lintegral_eq_zero_iff' (hF.mul hG)).2 ?_
  filter_upwards [hpos, hsq] with p hp hsqp
  simp_all

/-- If `∫⁻ A(F) ∂μ = 0`, then the pairing of `F` and `G` vanishes. -/
private theorem lintegral_enorm_mul_eq_zero_of_areaFunctional_zero (hD : IsDoubling μ D)
    {F : X × ℝ → E₁} {G : X × ℝ → E₂}
    (hF : AEMeasurable (fun p => ‖F p‖ₑ) μ.upperHalfSpaceMeasure)
    (hG : AEMeasurable (fun p => ‖G p‖ₑ) μ.upperHalfSpaceMeasure)
    (hF0 : ∫⁻ x, μ.areaFunctional F x ∂μ = 0) :
    ∫⁻ p, ‖F p‖ₑ * ‖G p‖ₑ ∂μ.upperHalfSpaceMeasure = 0 := by
  have : SecondCountableTopology X := secondCountableTopology_of_isDoubling hD
  have : SFinite μ := inferInstance
  have hA0 : ∀ᵐ x ∂μ, μ.areaFunctional F x = 0 :=
    (lintegral_eq_zero_iff (measurable_areaFunctional hF)).1 hF0
  have hsq0 : ∫⁻ p, ‖F p‖ₑ ^ 2 ∂μ.upperHalfSpaceMeasure = 0 := by
    rw [← lintegral_setLIntegral_coneAt_div_measure_ball (μ := μ) hD.measure_ball_ne_top
      one_pos (fun p => ‖F p‖ₑ ^ 2)]
    refine (lintegral_eq_zero_iff' ?_).2 ?_
    · exact ((measurable_areaFunctional hF).pow_const 2).aemeasurable
    · filter_upwards [hA0] with x hx
      rw [← areaFunctional_sq, hx]
      simp
  refine (lintegral_eq_zero_iff' (hF.mul hG)).2 ?_
  filter_upwards [(lintegral_eq_zero_iff' (hF.pow_const 2)).1 hsq0] with p hp
  simp_all

/-- **Coifman–Meyer–Stein `T¹₂`–`T^∞₂` duality inequality** (1985). Let `μ` be a locally finite
doubling measure with constant `D`, positive on nonempty open sets, on a pseudometric space whose
open sets are measurable. If `‖F ·‖ₑ` and `‖G ·‖ₑ` are a.e. measurable for `dμ dt / t`, then
`∫⁻ ‖F p‖ₑ * ‖G p‖ₑ dμ dt / t ≤ 16 * D³ * (∫⁻ A(F) ∂μ) * ‖ν_G‖_C^(1/2)`, where `A(F)` is the
area functional and `ν_G` is `dμ dt / t` with density `‖G ·‖ₑ²`. -/
theorem lintegral_enorm_mul_le_lintegral_areaFunctional_mul_carlesonNorm (hD : IsDoubling μ D)
    {F : X × ℝ → E₁} {G : X × ℝ → E₂}
    (hF : AEMeasurable (fun p => ‖F p‖ₑ) μ.upperHalfSpaceMeasure)
    (hG : AEMeasurable (fun p => ‖G p‖ₑ) μ.upperHalfSpaceMeasure) :
    ∫⁻ p, ‖F p‖ₑ * ‖G p‖ₑ ∂μ.upperHalfSpaceMeasure ≤
      16 * (D : ℝ≥0∞) ^ 3 * (∫⁻ x, μ.areaFunctional F x ∂μ) *
        ((μ.squareFunctionMeasure G).carlesonNorm μ) ^ (1 / 2 : ℝ) := by
  rcases eq_or_ne ((μ.squareFunctionMeasure G).carlesonNorm μ) 0 with hG0 | hG0
  · simp [lintegral_enorm_mul_eq_zero_of_carlesonNorm_zero hD hF hG hG0]
  rcases eq_or_ne (∫⁻ x, μ.areaFunctional F x ∂μ) 0 with hF0 | hF0
  · simp [lintegral_enorm_mul_eq_zero_of_areaFunctional_zero hD hF hG hF0]
  have hD0 : (D : ℝ≥0∞) ≠ 0 := fun hDz => by
    have hD' : D = 0 := by exact_mod_cast hDz
    rcases isEmpty_or_nonempty X with _ | ⟨⟨x₀⟩⟩
    · exact hF0 (by simp)
    · have hle := hD.measure_ball_two_mul_le x₀ 1
      rw [hD'] at hle
      simp only [ENNReal.coe_zero, zero_mul, nonpos_iff_eq_zero] at hle
      exact (measure_ball_pos μ x₀ (by norm_num : (0 : ℝ) < 2 * 1)).ne' hle
  rcases eq_or_ne ((μ.squareFunctionMeasure G).carlesonNorm μ) ∞ with hGtop | hGtop
  · rw [hGtop, ENNReal.top_rpow_of_pos (by norm_num),
      ENNReal.mul_top (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hD0)) hF0)]
    exact le_top
  rcases eq_or_ne (∫⁻ x, μ.areaFunctional F x ∂μ) ∞ with hFtop | hFtop
  · rw [hFtop, ENNReal.mul_top (mul_ne_zero (by norm_num) (pow_ne_zero 3 hD0)),
      ENNReal.top_mul (ENNReal.rpow_pos (pos_iff_ne_zero.2 hG0) hGtop).ne']
    exact le_top
  exact lintegral_enorm_mul_le_of_finite hD hF hG hGtop hFtop

end MeasureTheory.Measure
