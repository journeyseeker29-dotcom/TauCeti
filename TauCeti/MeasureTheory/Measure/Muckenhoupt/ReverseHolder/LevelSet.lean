/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.MeasureTheory.Covering.Vitali
import TauCeti.MeasureTheory.Covering.DensityTheorem
public import TauCeti.MeasureTheory.Measure.Muckenhoupt.ReverseHolder

/-!
# Vitali stopping-ball level-set estimate for the reverse Hölder inequality
Combines `TauCeti.withDensity_ball_four_mul_le_of_stopping_ball` with Vitali covering and
Lebesgue differentiation to obtain `TauCeti.setLIntegral_inter_lt_le_of_aInfty`.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable {μ : Measure X} {D Dw : ℝ≥0} {w : X → ℝ≥0∞}
omit [BorelSpace X] in
private lemma setLAverage_ball_quarter_le [IsLocallyFiniteMeasure μ]
    (hD : IsDoubling μ D) {x₀ y : X} {R r s : ℝ} (hr0 : 0 < r) (hrs : r < s) (hsR : s ≤ R)
    {t : ℝ≥0∞} (ht_ge : ENNReal.ofReal
      (max (D : ℝ) 2 * (8 * R / (s - r)) ^ Real.logb 2 (max (D : ℝ) 2)) *
      (⨍⁻ z in ball x₀ R, w z ∂μ) ≤ t) (hy : y ∈ ball x₀ r) :
    ⨍⁻ z in ball y ((s - r) / 4), w z ∂μ ≤ t := by
  have hyR : y ∈ ball x₀ R := ball_subset_ball (hrs.le.trans hsR) hy
  have hsub : ball y ((s - r) / 4) ⊆ ball x₀ R := fun z hz ↦ by
    rw [mem_ball] at hz hy ⊢; linarith [dist_triangle z y x₀]
  have hball_sub : ball x₀ R ⊆ ball y (2 * R) := fun z hz ↦ by
    rw [mem_ball] at hz hyR ⊢; linarith [dist_triangle z x₀ y, dist_comm x₀ y]
  have hratio : μ (ball x₀ R) ≤ ENNReal.ofReal
      (max (D : ℝ) 2 * (8 * R / (s - r)) ^ Real.logb 2 (max (D : ℝ) 2)) *
      μ (ball y ((s - r) / 4)) := by
    have h := (measure_mono hball_sub).trans
      ((hD.mono (le_max_left D 2)).measure_ball_le_mul_div_rpow_logb_mul y (r := (s - r) / 4)
        (by linarith) (by linarith))
    have hratio_eq : 2 * R / ((s - r) / 4) = 8 * R / (s - r) := by field_simp; ring
    simpa only [NNReal.coe_max, NNReal.coe_ofNat, hratio_eq] using h
  have hle := rpow_setLAverage_le_mul_rpow_setLAverage_of_subset (g := w) zero_le_one hsub
    (hD.measure_ball_ne_top x₀ R) hratio
  simp only [ENNReal.rpow_one] at hle; exact hle.trans ht_ge

private lemma exists_stopping_ball_ae [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hD : IsDoubling μ D) (hw : Measurable w) {x₀ : X} {R r s : ℝ}
    (hr0 : 0 < r) (hrs : r < s) (hsR : s ≤ R) {t : ℝ≥0∞}
    (ht_ge : ENNReal.ofReal
      (max (D : ℝ) 2 * (8 * R / (s - r)) ^ Real.logb 2 (max (D : ℝ) 2)) *
      (⨍⁻ z in ball x₀ R, w z ∂μ) ≤ t)
    (hDw : IsDoubling (μ.withDensity w) Dw) (hνR_fin : (μ.withDensity w) (ball x₀ R) ≠ ∞) :
    ∀ᵐ y ∂μ, y ∈ ball x₀ r ∩ {z | t < w z} → ∃ n : ℕ, 1 ≤ n ∧
      t < ⨍⁻ z in ball y (((s - r) / 4) / 2 ^ n), w z ∂μ ∧
      ⨍⁻ z in ball y (2 * (((s - r) / 4) / 2 ^ n)), w z ∂μ ≤ t := by
  have : IsUnifLocDoublingMeasure μ := isUnifLocDoublingMeasure_of_isDoubling hD
  have : SecondCountableTopology X := secondCountableTopology_of_isDoubling hD
  have : IsLocallyFiniteMeasure (μ.withDensity w) := ⟨fun y ↦ by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((dist y x₀ + 1) / R) one_lt_two
    refine ⟨ball y 1, ball_mem_nhds y one_pos, (measure_mono fun z hz ↦ ?_).trans_lt <|
      (hDw.measure_ball_two_pow_mul_le x₀ R k).trans_lt
        (ENNReal.mul_lt_top (by simp) hνR_fin.lt_top)⟩
    rw [mem_ball] at hz ⊢; linarith [dist_triangle z y x₀, (div_lt_iff₀ (by linarith)).1 hk]⟩
  let ρ₁ : ℝ := (s - r) / 4
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_setLAverage_ball μ hw.aemeasurable]
    with y hy ⟨hyr, hyt⟩
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 <|
    eventually_nhdsWithin_iff.1 (hy.eventually (Ioi_mem_nhds hyt))
  obtain ⟨m, hm⟩ := exists_nat_gt (ρ₁ / δ)
  have h2m : (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self.le
  have hm_lt : ρ₁ / 2 ^ m < δ := (div_lt_iff₀ (by positivity)).2 <| ((div_lt_iff₀ hδ).1 hm).trans_le
    (by rw [mul_comm δ]; exact mul_le_mul_of_nonneg_right h2m hδ.le)
  have hex : ∃ n : ℕ, t < ⨍⁻ z in ball y (ρ₁ / 2 ^ n), w z ∂μ :=
    ⟨m, hδ' (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; exact hm_lt)
      (mem_Ioi.2 (by positivity))⟩
  classical
  set n₀ : ℕ := Nat.find hex
  have hn₀_gt : t < ⨍⁻ z in ball y (ρ₁ / 2 ^ n₀), w z ∂μ := Nat.find_spec hex
  have hn₀_pos : 1 ≤ n₀ := Nat.pos_iff_ne_zero.2 fun h0 ↦ by
    rw [h0, pow_zero, div_one] at hn₀_gt
    exact hn₀_gt.not_ge (setLAverage_ball_quarter_le hD hr0 hrs hsR ht_ge hyr)
  have h2ρ : 2 * (ρ₁ / 2 ^ n₀) = ρ₁ / 2 ^ (n₀ - 1) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hn₀_pos)
    rw [hk]; simp [pow_succ]; ring
  exact ⟨n₀, hn₀_pos, hn₀_gt, h2ρ ▸ not_lt.1 (Nat.find_min hex (Nat.sub_lt hn₀_pos one_pos))⟩

/-- **Vitali level-set integral bound** for doubling `(α, β)` `A_∞` weights on concentric balls
`B(x₀, r) ⊆ B(x₀, s) ⊆ B(x₀, R)`. -/
theorem setLIntegral_inter_lt_le_of_aInfty [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hD : IsDoubling μ D) (hw : Measurable w) {α β : ℝ≥0∞} (hβ1 : β < 1)
    {x₀ : X} {R r s : ℝ} (hr0 : 0 < r) (hrs : r < s) (hsR : s ≤ R) {t : ℝ≥0∞}
    (ht_ge : ENNReal.ofReal
      (max (D : ℝ) 2 * (8 * R / (s - r)) ^ Real.logb 2 (max (D : ℝ) 2)) *
      (⨍⁻ z in ball x₀ R, w z ∂μ) ≤ t)
    (hDw : IsDoubling (μ.withDensity w) Dw) (hνR_fin : (μ.withDensity w) (ball x₀ R) ≠ ∞)
    (hαβ : ∀ (y : X) (ρ : ℝ) (E : Set X), MeasurableSet E → E ⊆ ball y ρ →
      μ E ≤ α * μ (ball y ρ) → (μ.withDensity w) E ≤ β * (μ.withDensity w) (ball y ρ)) :
    (μ.withDensity w) (ball x₀ r ∩ {z | t < w z}) ≤
      (Dw : ℝ≥0∞) * (D : ℝ≥0∞) * α⁻¹ * t * μ (ball x₀ s ∩ {z | ((1 - β) / 2) * t < w z}) := by
  set ν : Measure X := μ.withDensity w; let ρ₁ : ℝ := (s - r) / 4
  have hρ₁ : 0 < ρ₁ := by dsimp only [ρ₁]; linarith
  have : SecondCountableTopology X := secondCountableTopology_of_isDoubling hD
  have hstop := exists_stopping_ball_ae hD hw hr0 hrs hsR ht_ge hDw hνR_fin
  set T : Set (X × ℝ) := {p | p.1 ∈ ball x₀ r ∧ ∃ n : ℕ, 1 ≤ n ∧ p.2 = ρ₁ / 2 ^ n ∧
    t < ⨍⁻ z in ball p.1 p.2, w z ∂μ ∧ ⨍⁻ z in ball p.1 (2 * p.2), w z ∂μ ≤ t}
  have hT_pos : ∀ p ∈ T, 0 < p.2 := fun p ⟨_, _, _, hρ, _, _⟩ ↦ by rw [hρ]; positivity
  obtain ⟨u, huT, hdisj, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement
    (fun p : X × ℝ ↦ ball p.1 p.2) T (fun p ↦ p.2) (3 / 2) (by norm_num)
    (fun p hp ↦ (hT_pos p hp).le) ρ₁
    (fun p ⟨_, _, _, hρ, _, _⟩ ↦ hρ ▸ div_le_self hρ₁.le (one_le_pow₀ (by norm_num)))
    (fun p hp ↦ ⟨p.1, mem_ball_self (hT_pos p hp)⟩)
  have : Countable u := (hdisj.countable_of_nonempty_interior fun p hp ↦
    ⟨p.1, by rw [isOpen_ball.interior_eq]; exact mem_ball_self (hT_pos p (huT hp))⟩).to_subtype
  have hle_sum : ν (ball x₀ r ∩ {z | t < w z}) ≤ ∑' b : u, ν (ball b.val.1 (4 * b.val.2)) := by
    have h1 : ν (ball x₀ r ∩ {z | t < w z}) ≤ ν (⋃ b ∈ u, ball b.1 (4 * b.2)) := by
      refine measure_mono_ae ?_
      filter_upwards [withDensity_absolutelyContinuous μ w hstop] with y hy hmem
      obtain ⟨n, hn1, hgt, hle⟩ := hy hmem
      obtain ⟨b, hbu, ⟨z, hza, hzb⟩, hrad⟩ := hcov (y, ρ₁ / 2 ^ n) ⟨hmem.1, n, hn1, rfl, hgt, hle⟩
      refine mem_biUnion hbu ?_; simp only [mem_ball] at hza hzb ⊢
      linarith [dist_triangle y z b.1, dist_comm y z, hT_pos b (huT hbu)]
    rw [biUnion_eq_iUnion] at h1; exact h1.trans (measure_iUnion_le _)
  have hb_sub : ∀ b : u, ball b.val.1 b.val.2 ⊆ ball x₀ s := fun b z hz ↦ by
    obtain ⟨hbr, _, _, hρ, _, _⟩ := huT b.property
    have hle1 : b.val.2 ≤ (s - r) / 4 := hρ ▸ div_le_self hρ₁.le (one_le_pow₀ (by norm_num))
    rw [mem_ball] at hbr hz ⊢; linarith [dist_triangle z b.val.1 x₀]
  have hdisj_sub : Pairwise (Function.onFun Disjoint fun b : u ↦
      ball b.val.1 b.val.2 ∩ {z | ((1 - β) / 2) * t < w z}) := fun b c hbc ↦
    (hdisj b.property c.property (Subtype.coe_ne_coe.2 hbc)).mono
      inter_subset_left inter_subset_left
  calc ν (ball x₀ r ∩ {z | t < w z})
      ≤ ∑' b : u, ν (ball b.val.1 (4 * b.val.2)) := hle_sum
    _ ≤ ∑' b : u, (Dw : ℝ≥0∞) * (D : ℝ≥0∞) * α⁻¹ * t *
          μ (ball b.val.1 b.val.2 ∩ {z | ((1 - β) / 2) * t < w z}) := tsum_le_tsum fun b ↦ by
        obtain ⟨_, _, _, _, hgt, hle⟩ := huT b.property
        exact withDensity_ball_four_mul_le_of_stopping_ball hD hβ1 hDw (hαβ _ _) hgt hle
    _ = (Dw : ℝ≥0∞) * (D : ℝ≥0∞) * α⁻¹ * t *
          μ (⋃ b : u, ball b.val.1 b.val.2 ∩ {z | ((1 - β) / 2) * t < w z}) := by
        rw [ENNReal.tsum_mul_left, measure_iUnion hdisj_sub fun _ ↦
          measurableSet_ball.inter (measurableSet_lt measurable_const hw)]
    _ ≤ (Dw : ℝ≥0∞) * (D : ℝ≥0∞) * α⁻¹ * t * μ (ball x₀ s ∩ {z | ((1 - β) / 2) * t < w z}) := by
        gcongr; exact iUnion_subset fun b ↦ inter_subset_inter_left _ (hb_sub b)

end TauCeti
