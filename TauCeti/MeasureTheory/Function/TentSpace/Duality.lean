/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.TentSpace.Basic
public import TauCeti.MeasureTheory.Integral.UncenteredMaximalFunction

/-!
# Tent space `T¹₂`–`T^∞₂` duality: stopping-time layers

Foundational stopping-time sets, ball density outside enlarged tents, and localized `L²` layer
bound for Coifman–Meyer–Stein `T¹₂`–`T^∞₂` duality on a metric measure space `(X, d, μ)`:

* `TauCeti.Carleson.measure_ball_le_two_mul_diff_of_notMem_tent`: ball density outside enlarged
  tents (no doubling assumption needed).
* `TauCeti.Carleson.areaLevel`, `TauCeti.Carleson.enlargedAreaLevel`,
  `TauCeti.Carleson.areaTent`, `TauCeti.Carleson.antitone_areaLevel`,
  `TauCeti.Carleson.antitone_areaTent`: dyadic stopping-time sets and tents.
* `TauCeti.Carleson.setLIntegral_areaTent_diff_le`: localized `L²` layer bound under
  `IsDoubling μ D`, `IsLocallyFiniteMeasure μ`, and `μ.IsOpenPosMeasure`.

## References

* R. R. Coifman, Y. Meyer, E. M. Stein, *J. Funct. Anal.* 62 (1985), 304–335.
* E. Russ, *Proc. Centre Math. Appl. Austral. Nat. Univ.* **42** (2007), 125–135.
* A. Amenta, *Oper. Theory Adv. Appl.* **240** (2014), 1–29.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace TauCeti.Carleson

section Duality

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X}

/-- Density property outside the enlarged tent: if `p ∉ tent {M_u(1_O) > 1/2}`
and `μ (ball p.1 p.2) ≠ ∞`, then `μ (ball p.1 p.2) ≤ 2 * μ (ball p.1 p.2 \ O)`. -/
theorem measure_ball_le_two_mul_diff_of_notMem_tent
    {O : Set X} (hO : MeasurableSet O) {p : X × ℝ}
    (hfin : μ (ball p.1 p.2) ≠ ∞)
    (hnot : p ∉ tent {x : X | (1 / 2 : ℝ≥0∞) <
      uncenteredMaximalFunction μ (O.indicator (fun _ => (1 : ℝ≥0∞))) x}) :
    μ (ball p.1 p.2) ≤ 2 * μ (ball p.1 p.2 \ O) := by
  rcases eq_or_ne (μ (ball p.1 p.2)) 0 with h0 | hpos
  · simp [h0]
  have hp : 0 < p.2 := by
    by_contra hle
    exact hpos (by simp [ball_eq_empty.2 (not_lt.1 hle)])
  obtain ⟨x, hxball, hxnot⟩ := not_subset.1 fun hs => hnot (mem_tent.2 ⟨hp, hs⟩)
  have havg : μ (ball p.1 p.2 ∩ O) / μ (ball p.1 p.2) ≤ 1 / 2 := by
    have h1 := setLAverage_le_uncenteredMaximalFunction μ (O.indicator (fun _ => (1 : ℝ≥0∞))) hxball
    have h2 : ⨍⁻ y in ball p.1 p.2, ‖O.indicator (fun _ => (1 : ℝ≥0∞)) y‖ₑ ∂μ =
        μ (ball p.1 p.2 ∩ O) / μ (ball p.1 p.2) := by
      rw [setLAverage_eq]; congr 1
      have hEq : (fun y => ‖O.indicator (fun _ => (1 : ℝ≥0∞)) y‖ₑ) =
          O.indicator (fun _ => (1 : ℝ≥0∞)) := by ext y; by_cases hy : y ∈ O <;> simp [hy]
      rw [hEq, lintegral_indicator hO, Measure.restrict_restrict hO, setLIntegral_const,
        one_mul, inter_comm]
    exact h2 ▸ h1.trans (not_lt.1 hxnot)
  have hinter : 2 * μ (ball p.1 p.2 ∩ O) ≤ μ (ball p.1 p.2) :=
    calc 2 * μ (ball p.1 p.2 ∩ O) ≤ 2 * ((1 / 2 : ℝ≥0∞) * μ (ball p.1 p.2)) := by
          gcongr; exact (ENNReal.div_le_iff hpos hfin).1 havg
      _ = μ (ball p.1 p.2) := by
          rw [← mul_assoc, one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  have hadd : μ (ball p.1 p.2) = μ (ball p.1 p.2 ∩ O) + μ (ball p.1 p.2 \ O) := by
    rw [← measure_union disjoint_sdiff_inter.symm (measurableSet_ball.diff hO), inter_union_sdiff]
  refine (ENNReal.add_le_add_iff_left hfin).1 ?_
  calc μ (ball p.1 p.2) + μ (ball p.1 p.2) = 2 * μ (ball p.1 p.2) := (two_mul _).symm
    _ = 2 * μ (ball p.1 p.2 ∩ O) + 2 * μ (ball p.1 p.2 \ O) := by rw [hadd, mul_add]
    _ ≤ μ (ball p.1 p.2) + 2 * μ (ball p.1 p.2 \ O) := by gcongr

variable {E₁ : Type*} [ENorm E₁] {D : ℝ≥0}

/-- The dyadic superlevel set `{x | 2 ^ k < A(F)(x)}` of the Lusin area functional. -/
def areaLevel (μ : Measure X) (F : X × ℝ → E₁) (k : ℤ) : Set X :=
  {x | (2 : ℝ≥0∞) ^ k < lusinAreaFunctional μ F x}

omit [OpensMeasurableSpace X] in
/-- The dyadic superlevel sets `areaLevel μ F k` decrease in `k : ℤ`. -/
theorem antitone_areaLevel {F : X × ℝ → E₁} : Antitone (areaLevel μ F) :=
  fun _ _ hk _ hx => (ENNReal.zpow_le_of_le one_le_two hk).trans_lt hx

/-- The enlarged level set `{x | 1 / 2 < M_u(1_{areaLevel μ F k})(x)}`. -/
def enlargedAreaLevel (μ : Measure X) (F : X × ℝ → E₁) (k : ℤ) : Set X :=
  {x | (1 / 2 : ℝ≥0∞) <
    uncenteredMaximalFunction μ ((areaLevel μ F k).indicator (fun _ => (1 : ℝ≥0∞))) x}

/-- The tent over the enlarged level set `enlargedAreaLevel μ F k`. -/
def areaTent (μ : Measure X) (F : X × ℝ → E₁) (k : ℤ) : Set (X × ℝ) :=
  tent (enlargedAreaLevel μ F k)

omit [OpensMeasurableSpace X] in
/-- The stopping-time tents `areaTent μ F k` decrease in `k : ℤ`. -/
theorem antitone_areaTent {F : X × ℝ → E₁} : Antitone (areaTent μ F) :=
  fun _ k₂ hk => tent_mono fun _ hx => by
    simp only [enlargedAreaLevel, Set.mem_ofPred_eq] at hx ⊢
    refine lt_of_lt_of_le hx ?_
    rw [uncenteredMaximalFunction_def]
    refine iSup_le fun _ => iSup_le fun _ => iSup_le fun hy =>
      le_trans ?_ (setLAverage_le_uncenteredMaximalFunction μ _ hy)
    rw [setLAverage_eq, setLAverage_eq]
    gcongr with z
    by_cases hz : z ∈ areaLevel μ F k₂
    · simp [hz, antitone_areaLevel hk hz]
    · simp [hz]

/-- Localized `L²` bound for `F` on `areaTent μ F k \ areaTent μ F (k + 1)`. -/
theorem setLIntegral_areaTent_diff_le
    [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] (hD : IsDoubling μ D)
    {F : X × ℝ → E₁} (hF : AEMeasurable (fun p => ‖F p‖ₑ) (tentMeasure μ)) (k : ℤ) :
    ∫⁻ p in areaTent μ F k \ areaTent μ F (k + 1), ‖F p‖ₑ ^ 2 ∂tentMeasure μ ≤
      8 * ((2 : ℝ≥0∞) ^ k) ^ 2 * μ (enlargedAreaLevel μ F k) := by
  have : SecondCountableTopology X := secondCountableTopology_of_isDoubling hD
  have : SFinite μ := inferInstance
  set O := areaLevel μ F; set Ω := enlargedAreaLevel μ F
  have hO_meas : ∀ j : ℤ, MeasurableSet (O j) := fun j =>
    measurableSet_lt measurable_const (measurable_lusinAreaFunctional hF)
  have hΩ_meas : ∀ j : ℤ, MeasurableSet (Ω j) := fun j =>
    measurableSet_lt measurable_const (measurable_uncenteredMaximalFunction μ _)
  have h1 := setLIntegral_sq_le_two_mul_setLIntegral_lusinAreaFunctional_sq hD hF
    ((measurableSet_tent (Ω k)).diff (measurableSet_tent (Ω (k + 1)))) fun p hp _ => by
      have hEq : ball p.1 p.2 ∩ (Ω k \ O (k + 1)) = ball p.1 p.2 \ O (k + 1) := by
        ext x; exact ⟨fun ⟨a, _, c⟩ => ⟨a, c⟩, fun ⟨a, c⟩ => ⟨a, (mem_tent.1 hp.1).2 a, c⟩⟩
      exact hEq ▸ measure_ball_le_two_mul_diff_of_notMem_tent (hO_meas (k + 1))
        (hD.measure_ball_ne_top p.1 p.2) hp.2
  have h2 : ∫⁻ x in Ω k \ O (k + 1), lusinAreaFunctional μ F x ^ 2 ∂μ ≤
      ((2 : ℝ≥0∞) ^ (k + 1)) ^ 2 * μ (Ω k) :=
    calc ∫⁻ x in Ω k \ O (k + 1), lusinAreaFunctional μ F x ^ 2 ∂μ
        ≤ ∫⁻ _ in Ω k \ O (k + 1), ((2 : ℝ≥0∞) ^ (k + 1)) ^ 2 ∂μ :=
          setLIntegral_mono' ((hΩ_meas k).diff (hO_meas (k + 1))) fun x hx => by
            have hxle : lusinAreaFunctional μ F x ≤ (2 : ℝ≥0∞) ^ (k + 1) := not_lt.1 hx.2; gcongr
      _ = ((2 : ℝ≥0∞) ^ (k + 1)) ^ 2 * μ (Ω k \ O (k + 1)) := by rw [setLIntegral_const]
      _ ≤ ((2 : ℝ≥0∞) ^ (k + 1)) ^ 2 * μ (Ω k) := by gcongr; exact sdiff_subset
  have h2k1 : (2 : ℝ≥0∞) ^ (k + 1) = (2 : ℝ≥0∞) ^ k * 2 := by
    rw [ENNReal.zpow_add two_ne_zero ENNReal.ofNat_ne_top, zpow_one]
  calc ∫⁻ p in tent (Ω k) \ tent (Ω (k + 1)), ‖F p‖ₑ ^ 2 ∂tentMeasure μ
      ≤ 2 * ∫⁻ x in Ω k \ O (k + 1), lusinAreaFunctional μ F x ^ 2 ∂μ := h1
    _ ≤ 2 * (((2 : ℝ≥0∞) ^ (k + 1)) ^ 2 * μ (Ω k)) := by gcongr
    _ = 8 * ((2 : ℝ≥0∞) ^ k) ^ 2 * μ (Ω k) := by rw [h2k1, mul_pow]; ring

end Duality

end TauCeti.Carleson
