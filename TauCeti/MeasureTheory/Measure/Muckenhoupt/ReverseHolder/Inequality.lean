/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Doubling
public import TauCeti.MeasureTheory.Measure.Muckenhoupt.Basic
import TauCeti.MeasureTheory.Integral.SelfImprovement
import TauCeti.MeasureTheory.Measure.Muckenhoupt.Doubling
import TauCeti.MeasureTheory.Measure.Muckenhoupt.ReverseHolder

/-!
# The reverse Hölder inequality for Muckenhoupt weights

Let `μ` be a doubling measure on a pseudometric space and let `w` be a weight. If `w dμ` is doubling
and `w` satisfies an `A_∞` condition on balls, then there are `ε > 0` and `C < ∞` with

`(⨍_B w ^ (1 + ε) dμ) ^ (1 / (1 + ε)) ≤ C ⨍_B w dμ`

for every ball `B`. The numbers `ε` and `C` depend only on the two doubling constants and on the
constants of the `A_∞` condition. An `A_p` weight satisfies the hypotheses.

## Main results

* `TauCeti.exists_reverseHolder_of_aInfty`: the inequality from the `A_∞` condition.
* `MeasureTheory.Measure.IsMuckenhouptAp.withDensity_le_of_measure_le`: an `A_p` weight satisfies
  the `A_∞` condition.
* `MeasureTheory.Measure.exists_reverseHolder`: the inequality for `A_p` weights, with `ε` and `C`
  depending only on `p`, the doubling constant and a bound for the `A_p` constant.

## References

* R. R. Coifman, C. Fefferman, *Weighted norm inequalities for maximal functions and singular
  integrals*, Studia Math. **51** (1974), 241–250.
* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Springer GTM 249, 2014, §7.2.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

universe u

namespace TauCeti

/-- From a bound for `∫_B w ^ (1 + ε)` by integrals over a larger set `B'` to averages over `B`,
when `w dμ` gives `B'` at most `Dw` times the mass of `B`. -/
private theorem setLAverage_rpow_le_of_setLIntegral_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {w : α → ℝ≥0∞} {B B' : Set α} (hBB' : B ⊆ B') {ε : ℝ} (hε : 0 < ε)
    {C K Dw : ℝ≥0∞} (hB' : ∫⁻ z in B', w z ∂μ ≤ Dw * ∫⁻ z in B, w z ∂μ)
    (h : ∫⁻ z in B, w z ^ (1 + ε) ∂μ ≤
      C * (K * ⨍⁻ z in B', w z ∂μ) ^ ε * ∫⁻ z in B', w z ∂μ) :
    ⨍⁻ z in B, w z ^ (1 + ε) ∂μ ≤
      C * (K * Dw) ^ ε * Dw * (⨍⁻ z in B, w z ∂μ) ^ (1 + ε) := by
  have hav : ⨍⁻ z in B', w z ∂μ ≤ Dw * ⨍⁻ z in B, w z ∂μ := by
    rw [setLAverage_eq, setLAverage_eq, ← mul_div_assoc]
    exact ENNReal.div_le_div hB' (measure_mono hBB')
  calc ⨍⁻ z in B, w z ^ (1 + ε) ∂μ
      ≤ C * (K * (Dw * ⨍⁻ z in B, w z ∂μ)) ^ ε * (Dw * ∫⁻ z in B, w z ∂μ) / μ B := by
        rw [setLAverage_eq μ (fun z ↦ w z ^ (1 + ε))]
        gcongr
        exact h.trans (by gcongr)
    _ = C * (K * Dw * ⨍⁻ z in B, w z ∂μ) ^ ε * (Dw * ⨍⁻ z in B, w z ∂μ) := by
        rw [setLAverage_eq μ w B, mul_div_assoc, mul_div_assoc, mul_assoc K]
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hε.le, ENNReal.rpow_add_of_nonneg _ _ zero_le_one hε.le,
          ENNReal.rpow_one]
        ring

/-- **Reverse Hölder inequality from an `A_∞` condition.** Let `D` and `Dw` be finite, `α > 0` and
`β < 1`. There are `ε > 0` and a finite `C`, depending only on these four constants, such that the
following holds on every pseudometric space with its Borel σ-algebra. Let `μ` be doubling with
constant `D`, let `w` be almost everywhere measurable, and let `ν = w dμ` be doubling with constant
`Dw`. If on every ball `B'` contained in `B(x, 2 r)` each measurable `E ⊆ B'` with
`μ(E) ≤ α μ(B')` has `ν(E) ≤ β ν(B')`, then for `B = B(x, r)`

`(⨍_B w ^ (1 + ε) dμ) ^ (1 / (1 + ε)) ≤ C ⨍_B w dμ`. -/
theorem exists_reverseHolder_of_aInfty (D Dw : ℝ≥0) {α β : ℝ≥0∞} (hα : α ≠ 0) (hβ : β < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ≥0, ∀ {X : Type u} [PseudoMetricSpace X] [MeasurableSpace X]
      [BorelSpace X] {μ : Measure X} {w : X → ℝ≥0∞}, IsDoubling μ D →
      IsDoubling (μ.withDensity w) Dw → AEMeasurable w μ → ∀ (x : X) (r : ℝ),
      (∀ (y : X) (ρ : ℝ), ball y ρ ⊆ ball x (2 * r) → ∀ E : Set X, MeasurableSet E →
        E ⊆ ball y ρ → μ E ≤ α * μ (ball y ρ) →
        (μ.withDensity w) E ≤ β * (μ.withDensity w) (ball y ρ)) →
      (⨍⁻ z in ball x r, w z ^ (1 + ε) ∂μ) ^ (1 + ε)⁻¹ ≤ C * ⨍⁻ z in ball x r, w z ∂μ := by
  have hA : (Dw : ℝ≥0∞) * D * α⁻¹ ≠ ∞ := by finiteness
  have hc : (1 - β) / 2 ≠ 0 := (ENNReal.half_pos (tsub_pos_of_lt hβ).ne').ne'
  set γ := Real.logb 2 D
  obtain ⟨ε, hε, C, hC⟩ := exists_lintegral_rpow_le_of_forall_level_set.{u} hA hc γ
  have hε' : 0 < 1 + ε := by linarith
  set K : ℝ≥0 := (D ^ 2 * 4 ^ γ : ℝ).toNNReal
  -- Adding `1` to the constant covers weights with infinite integral over the ball.
  refine ⟨ε, hε, (C * (K * Dw) ^ ε * Dw + 1) ^ (1 + ε)⁻¹,
    fun {X _ _ _ μ w} hD hDw hw x r hαβ ↦ ?_⟩
  suffices h : ⨍⁻ z in ball x r, w z ^ (1 + ε) ∂μ ≤
      ((C * (K * Dw) ^ ε * Dw + 1 : ℝ≥0) : ℝ≥0∞) * (⨍⁻ z in ball x r, w z ∂μ) ^ (1 + ε) by
    calc _ ≤ _ := ENNReal.rpow_le_rpow h (inv_pos.2 hε').le
      _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_pos.2 hε').le, ENNReal.rpow_rpow_inv hε'.ne',
          ENNReal.coe_rpow_of_nonneg _ (inv_pos.2 hε').le]
  rcases le_or_gt r 0 with hr | hr
  · simp [ball_eq_empty.2 hr]
  rcases eq_or_ne (μ (ball x r)) ∞ with hμ | hμ
  · simp [setLAverage_eq, hμ]
  have hν (ρ : ℝ) : (μ.withDensity w) (ball x ρ) = ∫⁻ z in ball x ρ, w z ∂μ :=
    withDensity_apply _ measurableSet_ball
  rcases eq_or_ne (∫⁻ z in ball x r, w z ∂μ) ∞ with hI | hI
  · rw [setLAverage_eq μ w, hI, ENNReal.top_div_of_ne_top hμ, ENNReal.top_rpow_of_pos hε',
      ENNReal.mul_top (by simp)]
    exact le_top
  have hI2 : ∫⁻ z in ball x (2 * r), w z ∂μ ≤ Dw * ∫⁻ z in ball x r, w z ∂μ := by
    simpa only [hν] using hDw.measure_ball_two_mul_le x r
  have hμ2 : μ (ball x (2 * r)) ≠ ∞ :=
    ne_top_of_le_ne_top (by finiteness) (hD.measure_ball_two_mul_le x r)
  -- The threshold of the level-set estimate, as a power of the gap `d` between the radii.
  set a := ENNReal.ofReal (D ^ 2 * (2 * (2 * r)) ^ γ) * ⨍⁻ z in ball x (2 * r), w z ∂μ
  have ha (d : ℝ) (hd : 0 < d) : a * ENNReal.ofReal (d ^ (-γ)) =
      ENNReal.ofReal (D ^ 2 * (2 * (2 * r) / d) ^ γ) * ⨍⁻ z in ball x (2 * r), w z ∂μ := by
    rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity), mul_assoc, Real.rpow_neg hd.le,
      ← div_eq_mul_inv, ← Real.div_rpow (by positivity) hd.le]
  have key := hC (m := fun ρ ↦ μ.restrict (ball x ρ)) (w := w) (a := a) (by linarith : r < 2 * r)
    (fun ρ hρ ↦ Measure.restrict_mono (ball_subset_ball hρ.2) le_rfl) hw.restrict
    (ne_top_of_le_ne_top (by finiteness) hI2) fun ρ s _ hρs hs t _ ht ↦ by
      have hlevel (c : ℝ≥0∞) : NullMeasurableSet {z | c < w z} μ :=
        nullMeasurableSet_lt aemeasurable_const hw
      rw [ha _ (sub_pos.2 hρs)] at ht
      have hF := hD.withDensity_ball_inter_lt_le_of_aInfty hDw hw hβ hρs hs hμ2
        (fun y ρ' hy ↦ hαβ y ρ' (hy.trans (ball_subset_ball hs))) ht
      rwa [withDensity_apply₀ _ (measurableSet_ball.nullMeasurableSet.inter (hlevel _)),
        inter_comm, inter_comm (ball x s), ← Measure.restrict_restrict₀ (hlevel _).restrict,
        ← Measure.restrict_apply₀ (hlevel _).restrict] at hF
  rw [show 2 * r - r = r by ring, ha r hr, show 2 * (2 * r) / r = 4 by field_simp; norm_num] at key
  refine (setLAverage_rpow_le_of_setLIntegral_le (K := K) (ball_subset_ball (by linarith)) hε hI2
    key).trans ?_
  rw [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ hε.le,
    ENNReal.coe_mul]
  gcongr
  exact le_self_add

end TauCeti

namespace MeasureTheory.Measure

open TauCeti

/-- **An `A_p` weight satisfies an `A_∞` condition.** Let `w ∈ A_p` with `[w]_{A_p} ≤ K`, let `B` be
an open ball and `E ⊆ B` a measurable set with `μ(E) ≤ α μ(B)`. Then
`w(E) ≤ (1 - (1 - α) ^ p / K) w(B)`, where `w(E)` is the measure of `E` for `μ.withDensity w`. -/
theorem IsMuckenhouptAp.withDensity_le_of_measure_le {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} {p : ℝ} {w : X → ℝ≥0∞}
    (hw : μ.IsMuckenhouptAp p w) {K α : ℝ≥0∞} (hK : μ.muckenhouptApConst p w ≤ K) {x : X} {r : ℝ}
    {E : Set X} (hE : MeasurableSet E) (hEB : E ⊆ ball x r) (hμE : μ E ≤ α * μ (ball x r)) :
    (μ.withDensity w) E ≤ (1 - (1 - α) ^ p / K) * (μ.withDensity w) (ball x r) := by
  have hp : 0 < p := one_pos.trans hw.one_lt
  have hμB := (hw.measure_ball_lt_top x r).ne
  rcases eq_or_ne (μ (ball x r)) 0 with h0 | h0
  · simp [withDensity_absolutelyContinuous μ w (measure_mono_null hEB h0)]
  have hνB : (μ.withDensity w) (ball x r) ≠ ∞ := by
    rw [withDensity_apply _ measurableSet_ball]
    exact (hw.setLIntegral_ball_lt_top x r).ne
  -- The complement of `E` in the ball has a proportion at least `1 - α` of the measure.
  have hratio : 1 - α ≤ μ (ball x r \ E) / μ (ball x r) := by
    rw [ENNReal.le_div_iff_mul_le (.inl h0) (.inl hμB), ENNReal.sub_mul fun _ _ ↦ hμB, one_mul]
    exact (tsub_le_tsub_left hμE _).trans le_measure_sdiff
  have hq : (1 - α) ^ p / K * (μ.withDensity w) (ball x r) ≤ (μ.withDensity w) (ball x r \ E) := by
    have hle : (1 - α) ^ p ≤ K *
        ((μ.withDensity w) (ball x r \ E) / (μ.withDensity w) (ball x r)) :=
      (ENNReal.rpow_le_rpow hratio hp.le).trans ((hw.measure_div_rpow_le sdiff_subset).trans
        (by gcongr))
    calc _ ≤ (μ.withDensity w) (ball x r \ E) / (μ.withDensity w) (ball x r) *
          (μ.withDensity w) (ball x r) := by
          gcongr
          exact ENNReal.div_le_of_le_mul' hle
      _ ≤ _ := ENNReal.div_mul_le _ _
  rw [ENNReal.sub_mul fun _ _ ↦ hνB, one_mul]
  refine ENNReal.le_sub_of_add_le_right (ne_top_of_le_ne_top hνB (hq.trans
    (measure_mono sdiff_subset))) ?_
  calc _ ≤ (μ.withDensity w) E + (μ.withDensity w) (ball x r \ E) := by gcongr
    _ = _ := measure_add_sdiff_of_subset hE hEB

/-- **Reverse Hölder inequality for `A_p` weights.** Let `p > 1` and let `D` and `K` be finite. There
are `ε > 0` and a finite `C`, depending only on `p`, `D` and `K`, such that on every pseudometric
space with its Borel σ-algebra, for every measure `μ` that is doubling with constant `D`, every
`w ∈ A_p` with `[w]_{A_p} ≤ K` and every open ball `B`,

`(⨍_B w ^ (1 + ε) dμ) ^ (1 / (1 + ε)) ≤ C ⨍_B w dμ`. -/
theorem exists_reverseHolder {p : ℝ} (hp : 1 < p) (D K : ℝ≥0) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ≥0, ∀ {X : Type u} [PseudoMetricSpace X] [MeasurableSpace X]
      [BorelSpace X] {μ : Measure X} {w : X → ℝ≥0∞}, IsDoubling μ D → μ.IsMuckenhouptAp p w →
      μ.muckenhouptApConst p w ≤ K → ∀ (x : X) (r : ℝ),
      (⨍⁻ z in ball x r, w z ^ (1 + ε) ∂μ) ^ (1 + ε)⁻¹ ≤ C * ⨍⁻ z in ball x r, w z ∂μ := by
  have hβ : 1 - (1 - 2⁻¹) ^ p / (K : ℝ≥0∞) < 1 := by
    refine ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (ENNReal.div_ne_zero.2 ⟨?_, ?_⟩)
    · rw [ENNReal.one_sub_inv_two]
      exact (ENNReal.rpow_pos (by simp) (by simp)).ne'
    · exact ENNReal.coe_ne_top
  obtain ⟨ε, hε, C, hC⟩ := exists_reverseHolder_of_aInfty.{u} D (D ^ p * K) (α := 2⁻¹)
    (by simp) hβ
  refine ⟨ε, hε, C, fun {X _ _ _ μ w} hD hw hK x r ↦ hC hD ?_ hw.aemeasurable x r
    fun y ρ _ E hE hEB hμE ↦ hw.withDensity_le_of_measure_le hK hE hEB hμE⟩
  exact (hw.isDoubling_withDensity hD).mono (by
    gcongr
    exact ENNReal.toNNReal_le_of_le_coe hK)

end MeasureTheory.Measure
