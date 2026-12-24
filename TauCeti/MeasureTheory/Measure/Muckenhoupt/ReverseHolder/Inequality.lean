/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Doubling
public import TauCeti.MeasureTheory.Measure.Muckenhoupt.Basic
import TauCeti.MeasureTheory.Measure.Muckenhoupt.Doubling
import TauCeti.MeasureTheory.Measure.Muckenhoupt.ReverseHolder.AInfty

/-!
# The reverse Hölder inequality for Muckenhoupt weights

Let `μ` be a doubling measure on a pseudometric space with its Borel σ-algebra and let `w` be an
`A_p` weight for `μ`. There are `ε > 0` and `C < ∞` with

`(⨍_B w ^ (1 + ε) dμ) ^ (1 / (1 + ε)) ≤ C ⨍_B w dμ`

for every open ball `B`. The numbers `ε` and `C` depend only on `p`, the doubling constant of `μ`
and a bound for the `A_p` constant of `w`.

## Main results

* `MeasureTheory.Measure.IsMuckenhouptAp.withDensity_le_of_measure_le`: for `w ∈ A_p` with
  `[w]_{A_p} ≤ K` and any measure `μ`, a subset of an open ball with at most the proportion `α` of
  its `μ`-measure has at most the proportion `1 - (1 - α) ^ p / K` of its `w dμ`-measure.
* `MeasureTheory.Measure.exists_reverseHolder`: the reverse Hölder inequality.

## References

* R. R. Coifman, C. Fefferman, *Weighted norm inequalities for maximal functions and singular
  integrals*, Studia Math. **51** (1974), 241–250.
* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Springer GTM 249, 2014, §7.2.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

universe u

namespace MeasureTheory.Measure

open TauCeti

/-- **An `A_p` weight satisfies an `A_∞` condition.** Let `w ∈ A_p` with `[w]_{A_p} ≤ K`, let `B` be
an open ball and let `E ⊆ B` have `μ(E) ≤ α μ(B)`. Then `w(E) ≤ (1 - (1 - α) ^ p / K) w(B)`, where
`w(E)` is the measure of `E` for `μ.withDensity w`. The set `E` need not be measurable. -/
theorem IsMuckenhouptAp.withDensity_le_of_measure_le {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {μ : Measure X} {p : ℝ} {w : X → ℝ≥0∞} (hw : μ.IsMuckenhouptAp p w)
    {K α : ℝ≥0∞} (hK : μ.muckenhouptApConst p w ≤ K) {x : X} {r : ℝ} {E : Set X}
    (hEB : E ⊆ ball x r) (hμE : μ E ≤ α * μ (ball x r)) :
    (μ.withDensity w) E ≤ (1 - (1 - α) ^ p / K) * (μ.withDensity w) (ball x r) := by
  have hp : 0 < p := one_pos.trans hw.one_lt
  have hμB := (hw.measure_ball_lt_top x r).ne
  rcases eq_or_ne (μ (ball x r)) 0 with h0 | h0
  · simp [withDensity_absolutelyContinuous μ w (measure_mono_null hEB h0)]
  have hνB : (μ.withDensity w) (ball x r) ≠ ∞ := by
    refine ne_top_of_le_ne_top (hw.setLIntegral_ball_lt_top x r).ne
      ((measure_mono (subset_toMeasurable μ _)).trans_eq ?_)
    rw [withDensity_apply _ (measurableSet_toMeasurable _ _), Measure.restrict_toMeasurable hμB]
  -- Outside a measurable hull `E'` of `E`, a proportion at least `1 - α` of the ball remains.
  set E' := toMeasurable μ E
  have hratio : 1 - α ≤ μ (ball x r \ E') / μ (ball x r) := by
    rw [ENNReal.le_div_iff_mul_le (.inl h0) (.inl hμB), ENNReal.sub_mul fun _ _ ↦ hμB, one_mul]
    exact (tsub_le_tsub_left ((measure_toMeasurable E).trans_le hμE) _).trans le_measure_sdiff
  have hq : (1 - α) ^ p / K * (μ.withDensity w) (ball x r) ≤
      (μ.withDensity w) (ball x r \ E') := by
    have hle : (1 - α) ^ p ≤ K *
        ((μ.withDensity w) (ball x r \ E') / (μ.withDensity w) (ball x r)) :=
      (ENNReal.rpow_le_rpow hratio hp.le).trans ((hw.measure_div_rpow_le sdiff_subset).trans
        (by gcongr))
    rw [mul_comm]
    exact (mul_le_mul_right (ENNReal.div_le_of_le_mul' hle) _).trans ENNReal.mul_div_le
  rw [ENNReal.sub_mul fun _ _ ↦ hνB, one_mul]
  refine ENNReal.le_sub_of_add_le_right (ne_top_of_le_ne_top hνB (hq.trans
    (measure_mono sdiff_subset))) ((add_le_add (measure_mono (subset_inter hEB
      (subset_toMeasurable μ E))) hq).trans_eq ?_)
  exact measure_inter_add_sdiff _ (measurableSet_toMeasurable μ E)

/-- **Reverse Hölder inequality for `A_p` weights.** Let `D` and `K` be finite. There are `ε > 0`
and a finite `C`, depending only on `p`, `D` and `K`, such that on every pseudometric space with its
Borel σ-algebra, for every measure `μ` that is doubling with constant `D`, every `w ∈ A_p` with
`[w]_{A_p} ≤ K` and every open ball `B`,

`(⨍_B w ^ (1 + ε) dμ) ^ (1 / (1 + ε)) ≤ C ⨍_B w dμ`. -/
theorem exists_reverseHolder (p : ℝ) (D K : ℝ≥0) :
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
    fun y ρ _ E _ hEB hμE ↦ hw.withDensity_le_of_measure_le hK hEB hμE⟩
  exact (hw.isDoubling_withDensity hD).mono (by
    gcongr
    simpa using ENNReal.toNNReal_mono ENNReal.coe_ne_top hK)

end MeasureTheory.Measure
