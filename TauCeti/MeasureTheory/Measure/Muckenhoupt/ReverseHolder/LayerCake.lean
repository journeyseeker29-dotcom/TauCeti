/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.MeasureTheory.Integral.LayerCake
public import TauCeti.MeasureTheory.Measure.Muckenhoupt.ReverseHolder.LevelSet

/-!
# Truncated layer-cake integration for the reverse Hölder inequality
Integrates `TauCeti.setLIntegral_inter_lt_le_of_aInfty` against `ε t ^ (ε - 1)` on `(0, k)`
to obtain `TauCeti.setLIntegral_mul_min_rpow_le_of_aInfty`.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal NNReal
namespace TauCeti

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable {μ : Measure X} {D Dw : ℝ≥0} {w : X → ℝ≥0∞}
private lemma ofReal_mul_setLIntegral_lt_const_le (M t₀ : ℝ≥0∞) (k : ℝ≥0) {ε : ℝ} (hε0 : 0 < ε) :
    ENNReal.ofReal ε * ∫⁻ t in Ioo (0 : ℝ) (k : ℝ),
        (if ENNReal.ofReal t < t₀ then M else 0) * ENNReal.ofReal (t ^ (ε - 1)) ≤ t₀ ^ ε * M := by
  rcases eq_or_ne t₀ ∞ with rfl | _
  · rcases eq_or_ne M 0 with rfl | hM0 <;> simp [ENNReal.top_rpow_of_pos hε0, *]
  have h1 := Measure.lintegral_min_rpow_eq (M • Measure.dirac (0 : ℝ))
    (f := fun _ ↦ t₀) aemeasurable_const k hε0
  have heq : ∫⁻ t in Ioo (0 : ℝ) (k : ℝ),
        (if ENNReal.ofReal t < t₀ then M else 0) * ENNReal.ofReal (t ^ (ε - 1)) =
      ∫⁻ t in Ioo (0 : ℝ) (k : ℝ),
        (M • Measure.dirac (0 : ℝ)) {_x : ℝ | ENNReal.ofReal t < t₀} *
          ENNReal.ofReal (t ^ (ε - 1)) :=
    setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by split_ifs <;> simp [*]
  rw [heq, ← h1]; simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]; rw [mul_comm]
  exact mul_le_mul_left (ENNReal.rpow_le_rpow (min_le_left _ _) hε0.le) M

omit [PseudoMetricSpace X] [BorelSpace X] in
private lemma ofReal_mul_setLIntegral_mul_lt_le {m : Measure X} {g : X → ℝ≥0∞} (hg : Measurable g)
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc1 : c ≤ 1) (k : ℝ≥0) {ε : ℝ} (hε0 : 0 < ε) :
    ENNReal.ofReal ε * ∫⁻ t in Ioo (0 : ℝ) (k : ℝ),
        m {z | c * ENNReal.ofReal t < g z} * ENNReal.ofReal (t ^ ε) ≤
      ENNReal.ofReal (ε / (1 + ε)) * c⁻¹ ^ (1 + ε) * ∫⁻ z, g z * min (g z) k ^ ε ∂m := by
  have hp : 0 < 1 + ε := by linarith
  have hcfin : c ≠ ∞ := (hc1.trans_lt ENNReal.one_lt_top).ne
  have hgc : Measurable fun z ↦ g z * c⁻¹ := hg.mul_const _
  have hset : ∀ t, {z | c * ENNReal.ofReal t < g z} = {z | ENNReal.ofReal t < g z * c⁻¹} := by
    intro t; ext z; simp only [mem_ofPred_eq]
    rw [mul_comm (g z), ← ENNReal.div_eq_inv_mul,
      ENNReal.lt_div_iff_mul_lt (.inl hc0) (.inl hcfin), mul_comm]
  have hsplit : ENNReal.ofReal ε = ENNReal.ofReal (ε / (1 + ε)) * ENNReal.ofReal (1 + ε) := by
    rw [← ENNReal.ofReal_mul (div_nonneg hε0.le hp.le), div_mul_cancel₀ _ hp.ne']
  have hcongr : ∫⁻ t in Ioo (0 : ℝ) (k : ℝ), m {z | c * ENNReal.ofReal t < g z} *
        ENNReal.ofReal (t ^ ε) = ∫⁻ t in Ioo (0 : ℝ) (k : ℝ),
        m {z | ENNReal.ofReal t < g z * c⁻¹} * ENNReal.ofReal (t ^ (1 + ε - 1)) :=
    setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by rw [hset t, add_sub_cancel_left]
  rw [hcongr, hsplit, mul_assoc, ← Measure.lintegral_min_rpow_eq m hgc.aemeasurable k hp, mul_assoc]
  gcongr
  rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp.le (ENNReal.inv_ne_top.2 hc0))]
  refine lintegral_mono fun z ↦ ?_
  have hmin : min (g z * c⁻¹) k ^ (1 + ε) ≤ c⁻¹ ^ (1 + ε) * min (g z) k ^ (1 + ε) := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp.le]; refine ENNReal.rpow_le_rpow ?_ hp.le
    rcases le_total (g z) k with h | h
    · rw [min_eq_left h, mul_comm]; exact min_le_left _ _
    · rw [min_eq_right h]
      exact (min_le_right _ _).trans (le_mul_of_one_le_left zero_le (ENNReal.one_le_inv.2 hc1))
  calc min (g z * c⁻¹) k ^ (1 + ε)
      ≤ c⁻¹ ^ (1 + ε) * min (g z) k ^ (1 + ε) := hmin
    _ = c⁻¹ ^ (1 + ε) * (min (g z) k * min (g z) k ^ ε) := by
        congr 1; rw [ENNReal.rpow_add_of_nonneg _ _ zero_le_one hε0.le, ENNReal.rpow_one]
    _ ≤ c⁻¹ ^ (1 + ε) * (g z * min (g z) k ^ ε) := by gcongr; exact min_le_left _ _

/-- **Truncated layer-cake absorption step** for doubling `(α, β)` `A_∞` weights on concentric
balls `B(x₀, r) ⊆ B(x₀, s) ⊆ B(x₀, R)`. -/
theorem setLIntegral_mul_min_rpow_le_of_aInfty [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hD : IsDoubling μ D) (hw : Measurable w) {α β : ℝ≥0∞} (hβ1 : β < 1)
    {x₀ : X} {R r s : ℝ} (hr0 : 0 < r) (hrs : r < s) (hsR : s ≤ R) {ε : ℝ} (hε0 : 0 < ε) (k : ℝ≥0)
    (hDw : IsDoubling (μ.withDensity w) Dw) (hνR_fin : (μ.withDensity w) (ball x₀ R) ≠ ∞)
    (hαβ : ∀ (y : X) (ρ : ℝ) (E : Set X), MeasurableSet E → E ⊆ ball y ρ →
      μ E ≤ α * μ (ball y ρ) → (μ.withDensity w) E ≤ β * (μ.withDensity w) (ball y ρ)) :
    ∫⁻ z in ball x₀ r, w z * min (w z) k ^ ε ∂μ ≤
      (ENNReal.ofReal (max (D : ℝ) 2 * (8 * R / (s - r)) ^ Real.logb 2 (max (D : ℝ) 2)) *
        (⨍⁻ z in ball x₀ R, w z ∂μ)) ^ ε * (μ.withDensity w) (ball x₀ R) +
      ((Dw : ℝ≥0∞) * (D : ℝ≥0∞) * α⁻¹ * ENNReal.ofReal (ε / (1 + ε)) *
        (((1 - β) / 2)⁻¹) ^ (1 + ε)) * ∫⁻ z in ball x₀ s, w z * min (w z) k ^ ε ∂μ := by
  set ν : Measure X := μ.withDensity w; set A : ℝ≥0∞ := (Dw : ℝ≥0∞) * (D : ℝ≥0∞) * α⁻¹
  set c : ℝ≥0∞ := (1 - β) / 2
  set t₀ : ℝ≥0∞ :=
    ENNReal.ofReal (max (D : ℝ) 2 * (8 * R / (s - r)) ^ Real.logb 2 (max (D : ℝ) 2)) *
      (⨍⁻ z in ball x₀ R, w z ∂μ)
  have h1β_pos : (0 : ℝ≥0∞) < 1 - β := tsub_pos_of_lt hβ1
  have hc0 : c ≠ 0 := (ENNReal.div_pos h1β_pos.ne' (by norm_num)).ne'
  have hc1 : c ≤ 1 := (ENNReal.half_lt_self h1β_pos.ne'
    (tsub_le_self.trans_lt ENNReal.one_lt_top).ne).le.trans tsub_le_self
  have hlhs : ∫⁻ z in ball x₀ r, w z * min (w z) k ^ ε ∂μ = ENNReal.ofReal ε *
      ∫⁻ t in Ioo (0 : ℝ) (k : ℝ),
        ν (ball x₀ r ∩ {z | ENNReal.ofReal t < w z}) * ENNReal.ofReal (t ^ (ε - 1)) := by
    have h1 := Measure.lintegral_min_rpow_eq (ν.restrict (ball x₀ r)) hw.aemeasurable k hε0
    rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hw ((hw.min measurable_const).pow_const ε)
      measurableSet_ball] at h1
    convert h1 using 2; refine setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    rw [Measure.restrict_apply (measurableSet_lt measurable_const hw), inter_comm]
  set f₁ : ℝ → ℝ≥0∞ := fun t ↦
    (if ENNReal.ofReal t < t₀ then ν (ball x₀ R) else 0) * ENNReal.ofReal (t ^ (ε - 1))
  set f₂ : ℝ → ℝ≥0∞ := fun t ↦
    μ.restrict (ball x₀ s) {z | c * ENNReal.ofReal t < w z} * ENNReal.ofReal (t ^ ε)
  have hm1 : Measurable f₁ := (Measurable.ite (measurableSet_lt ENNReal.measurable_ofReal
    measurable_const) measurable_const measurable_const).mul
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _))
  have hm2 : Measurable f₂ := (Antitone.measurable fun _ _ h ↦ measure_mono fun _ hz ↦
    (mul_le_mul_right (ENNReal.ofReal_le_ofReal h) c).trans_lt hz).mul
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _))
  have hpt : ∀ t ∈ Ioo (0 : ℝ) (k : ℝ),
      ν (ball x₀ r ∩ {z | ENNReal.ofReal t < w z}) * ENNReal.ofReal (t ^ (ε - 1)) ≤
        f₁ t + A * f₂ t := fun t ht ↦ by
    dsimp only [f₁, f₂]
    by_cases hlt : ENNReal.ofReal t < t₀
    · rw [ite_eq_left hlt]
      exact le_add_right <| mul_le_mul_left
        (measure_mono (inter_subset_left.trans (ball_subset_ball (hrs.le.trans hsR)))) _
    · rw [ite_eq_right hlt, zero_mul, zero_add]
      have hlv := setLIntegral_inter_lt_le_of_aInfty hD hw hβ1 hr0 hrs hsR (not_lt.1 hlt) hDw
        hνR_fin hαβ
      have hpow : ENNReal.ofReal t * ENNReal.ofReal (t ^ (ε - 1)) = ENNReal.ofReal (t ^ ε) := by
        rw [← ENNReal.ofReal_mul ht.1.le, ← Real.rpow_one_add' ht.1.le (by linarith)]; ring_nf
      rw [Measure.restrict_apply (measurableSet_lt measurable_const hw),
        inter_comm {z | c * ENNReal.ofReal t < w z}]
      exact (mul_le_mul_left hlv _).trans_eq (by rw [← hpow]; ring)
  calc ∫⁻ z in ball x₀ r, w z * min (w z) k ^ ε ∂μ
      = ENNReal.ofReal ε * ∫⁻ t in Ioo (0 : ℝ) (k : ℝ),
          ν (ball x₀ r ∩ {z | ENNReal.ofReal t < w z}) * ENNReal.ofReal (t ^ (ε - 1)) := hlhs
    _ ≤ ENNReal.ofReal ε * ∫⁻ t in Ioo (0 : ℝ) (k : ℝ), (f₁ t + A * f₂ t) :=
        mul_le_mul_right (setLIntegral_mono' measurableSet_Ioo hpt) _
    _ = ENNReal.ofReal ε * (∫⁻ t in Ioo (0 : ℝ) (k : ℝ), f₁ t) +
          A * (ENNReal.ofReal ε * ∫⁻ t in Ioo (0 : ℝ) (k : ℝ), f₂ t) := by
        rw [lintegral_add_left hm1, mul_add, lintegral_const_mul _ hm2]; ring
    _ ≤ t₀ ^ ε * ν (ball x₀ R) + A * (ENNReal.ofReal (ε / (1 + ε)) * c⁻¹ ^ (1 + ε) *
            ∫⁻ z in ball x₀ s, w z * min (w z) k ^ ε ∂μ) :=
        add_le_add (ofReal_mul_setLIntegral_lt_const_le (ν (ball x₀ R)) t₀ k hε0)
          (mul_le_mul_right (ofReal_mul_setLIntegral_mul_lt_le (m := μ.restrict (ball x₀ s))
            hw hc0 hc1 k hε0) A)
    _ = _ := by ring

end TauCeti
