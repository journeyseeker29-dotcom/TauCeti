/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.TentSpace.BallDensity
public import TauCeti.MeasureTheory.Function.TentSpace.Basic
public import TauCeti.MeasureTheory.Integral.UncenteredMaximalFunction

/-!
# Tent space `T¹₂`–`T^∞₂` duality: stopping-time layers

Dyadic stopping-time sets and localized `L²` layer bound for Coifman–Meyer–Stein `T¹₂`–`T^∞₂`
duality on a doubling pseudometric measure space `(X, d, μ)`:

* `TauCeti.Carleson.enlargedAreaLevel`: enlarged dyadic superlevel set of the Lusin area
  functional.
* `TauCeti.Carleson.enlargedAreaLevel_def`, `mem_enlargedAreaLevel`,
  `measurableSet_enlargedAreaLevel`: basic API for `enlargedAreaLevel`.
* `TauCeti.Carleson.antitone_enlargedAreaLevel`: antitonicity of `enlargedAreaLevel μ F`.
* `TauCeti.Carleson.setLIntegral_tent_enlargedAreaLevel_diff_le`: localized `L²` layer bound
  under `IsDoubling μ D`, `IsLocallyFiniteMeasure μ`, and `μ.IsOpenPosMeasure`.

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

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X}
  {E₁ : Type*} [ENorm E₁] {D : ℝ≥0}

/-- The enlarged dyadic superlevel set
`{x | 1 / 2 < M_u(1_{2 ^ k < A(F)})(x)}` of the Lusin area functional. -/
def enlargedAreaLevel (μ : Measure X) (F : X × ℝ → E₁) (k : ℤ) : Set X :=
  {x | (1 / 2 : ℝ≥0∞) < uncenteredMaximalFunction μ
    (({y | (2 : ℝ≥0∞) ^ k < lusinAreaFunctional μ F y}).indicator (1 : X → ℝ)) x}

/-- Unfolding lemma for `enlargedAreaLevel`. -/
theorem enlargedAreaLevel_def (μ : Measure X) (F : X × ℝ → E₁) (k : ℤ) :
    enlargedAreaLevel μ F k = {x | (1 / 2 : ℝ≥0∞) < uncenteredMaximalFunction μ
      (({y | (2 : ℝ≥0∞) ^ k < lusinAreaFunctional μ F y}).indicator (1 : X → ℝ)) x} :=
  (rfl)

/-- Membership in `enlargedAreaLevel μ F k`. -/
@[simp]
theorem mem_enlargedAreaLevel {F : X × ℝ → E₁} {k : ℤ} {x : X} :
    x ∈ enlargedAreaLevel μ F k ↔ (1 / 2 : ℝ≥0∞) < uncenteredMaximalFunction μ
      (({y | (2 : ℝ≥0∞) ^ k < lusinAreaFunctional μ F y}).indicator (1 : X → ℝ)) x :=
  Iff.rfl

/-- `enlargedAreaLevel μ F k` is measurable. -/
theorem measurableSet_enlargedAreaLevel [OpensMeasurableSpace X] (F : X × ℝ → E₁) (k : ℤ) :
    MeasurableSet (enlargedAreaLevel μ F k) :=
  measurableSet_lt measurable_const (measurable_uncenteredMaximalFunction μ _)

/-- The enlarged dyadic superlevel sets `enlargedAreaLevel μ F k` decrease in `k : ℤ`. -/
theorem antitone_enlargedAreaLevel {F : X × ℝ → E₁} : Antitone (enlargedAreaLevel μ F) :=
  fun _ k₂ hk _ hx => mem_enlargedAreaLevel.2 <| (mem_enlargedAreaLevel.1 hx).trans_le <|
    uncenteredMaximalFunction_mono_ae <| .of_forall fun z => by
      by_cases hz : (2 : ℝ≥0∞) ^ k₂ < lusinAreaFunctional μ F z
      · simp [hz, (ENNReal.zpow_le_of_le one_le_two hk).trans_lt hz]
      · simp [hz]

/-- Localized `L²` bound for `F` on
`Set.tent (enlargedAreaLevel μ F k) \ Set.tent (enlargedAreaLevel μ F (k + 1))`. -/
theorem setLIntegral_tent_enlargedAreaLevel_diff_le
    [OpensMeasurableSpace X] [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hD : IsDoubling μ D) {F : X × ℝ → E₁}
    (hF : AEMeasurable (fun p => ‖F p‖ₑ) (tentMeasure μ)) (k : ℤ) :
    ∫⁻ p in Set.tent (enlargedAreaLevel μ F k) \ Set.tent (enlargedAreaLevel μ F (k + 1)),
        ‖F p‖ₑ ^ 2 ∂tentMeasure μ ≤
      8 * ((2 : ℝ≥0∞) ^ k) ^ 2 * μ (enlargedAreaLevel μ F k) := by
  have : SecondCountableTopology X := secondCountableTopology_of_isDoubling hD
  have : SFinite μ := inferInstance
  let O : ℤ → Set X := fun j => {x | (2 : ℝ≥0∞) ^ j < lusinAreaFunctional μ F x}
  set Ω := enlargedAreaLevel μ F
  have hO_meas : ∀ j : ℤ, MeasurableSet (O j) := fun j =>
    measurableSet_lt measurable_const (measurable_lusinAreaFunctional hF)
  have hΩ_meas : ∀ j : ℤ, MeasurableSet (Ω j) := measurableSet_enlargedAreaLevel F
  have h1 := setLIntegral_sq_le_two_mul_setLIntegral_lusinAreaFunctional_sq hD hF
    ((Set.measurableSet_tent (Ω k)).diff (Set.measurableSet_tent (Ω (k + 1)))) fun p hp _ => by
      have hEq : ball p.1 p.2 ∩ (Ω k \ O (k + 1)) = ball p.1 p.2 \ O (k + 1) := by
        ext x; exact ⟨fun ⟨a, _, c⟩ => ⟨a, c⟩, fun ⟨a, c⟩ => ⟨a, (Set.mem_tent.1 hp.1).2 a, c⟩⟩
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
  calc ∫⁻ p in Set.tent (Ω k) \ Set.tent (Ω (k + 1)), ‖F p‖ₑ ^ 2 ∂tentMeasure μ
      ≤ 2 * ∫⁻ x in Ω k \ O (k + 1), lusinAreaFunctional μ F x ^ 2 ∂μ := h1
    _ ≤ 2 * (((2 : ℝ≥0∞) ^ (k + 1)) ^ 2 * μ (Ω k)) := by gcongr
    _ = 8 * ((2 : ℝ≥0∞) ^ k) ^ 2 * μ (Ω k) := by rw [h2k1, mul_pow]; ring

end Duality

end TauCeti.Carleson
