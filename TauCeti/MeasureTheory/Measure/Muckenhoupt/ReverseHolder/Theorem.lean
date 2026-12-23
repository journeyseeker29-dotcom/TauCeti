/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Muckenhoupt.AInfty
import TauCeti.MeasureTheory.Measure.Muckenhoupt.ReverseHolder.AInftyTheorem

/-!
# Uniform reverse Hölder inequality for Muckenhoupt `A_p` weights

Establishes `MeasureTheory.Measure.exists_reverseHolder` and
`MeasureTheory.Measure.IsMuckenhouptAp.exists_reverseHolder` on doubling pseudometric Borel spaces.
References: Muckenhoupt (1972); Coifman–Fefferman (1974); Duoandikoetxea (2001), Ch. 7.
-/

public section

namespace MeasureTheory.Measure

open MeasureTheory Metric TauCeti
open scoped ENNReal NNReal

/-- **Uniform reverse Hölder inequality for `A_p` weights:** given `D : ℝ≥0`, `1 < p`, and
`K : ℝ≥0`, there exist `ε > 0` and `C < ∞` (depending only on `D, p, K`) such that on every
`D`-doubling pseudometric Borel space `(X, μ)` and for every `w ∈ A_p` with
`μ.muckenhouptApConst p w ≤ K`,
`(⨍⁻_{B(x₀, R)} w ^ (1 + ε) ∂μ) ^ (1 / (1 + ε)) ≤ C * ⨍⁻_{B(x₀, R)} w ∂μ`
for every ball `B(x₀, R)` with `R > 0`. -/
theorem exists_reverseHolder (D : ℝ≥0) {p : ℝ} (hp : 1 < p) (K : ℝ≥0) :
    ∃ (ε : ℝ) (C : ℝ≥0∞), 0 < ε ∧ C < ∞ ∧
      ∀ {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X},
        IsDoubling μ D → ∀ {w : X → ℝ≥0∞}, μ.IsMuckenhouptAp p w →
        μ.muckenhouptApConst p w ≤ K →
        ∀ (x₀ : X) (R : ℝ), 0 < R →
          (⨍⁻ z in ball x₀ R, w z ^ (1 + ε) ∂μ) ^ (1 / (1 + ε)) ≤
            C * ⨍⁻ z in ball x₀ R, w z ∂μ := by
  have hp0 : 0 < p := one_pos.trans hp
  set Dw : ℝ≥0 := D ^ p * K
  set M : ℝ≥0∞ := (2 : ℝ≥0∞) ^ p * max (K : ℝ≥0∞) 1
  have hMfin : M ≠ ∞ := ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0.le (by simp))
    (max_lt ENNReal.coe_lt_top ENNReal.one_lt_top).ne
  have hβ1 : 1 - M⁻¹ < 1 :=
    ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (ENNReal.inv_ne_zero.2 hMfin)
  obtain ⟨ε, C, hε0, hC, hRH⟩ :=
    exists_reverseHolder_of_aInfty D Dw (α := (2 : ℝ≥0∞)⁻¹) (β := 1 - M⁻¹) (by simp) hβ1
  refine ⟨ε, C, hε0, hC, ?_⟩
  intro X _ _ _ μ hD w hw hK x₀ R hR
  by_cases hμ0 : μ = 0
  · subst hμ0; simp [show (0 : ℝ) < 1 + ε by positivity]
  have : IsLocallyFiniteMeasure μ :=
    ⟨fun x ↦ ⟨ball x 1, ball_mem_nhds x one_pos, hw.measure_ball_lt_top x 1⟩⟩
  have : μ.IsOpenPosMeasure := ⟨fun U hU hUne hU0 ↦ hμ0 <| Measure.measure_univ_eq_zero.1 <| by
    obtain ⟨x, hx⟩ := hUne
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hU x hx
    have h0 : μ (ball x r) = 0 := le_antisymm ((measure_mono hsub).trans_eq hU0) zero_le
    have huniv : (⋃ k : ℕ, ball x (2 ^ k * r)) = Set.univ := Set.eq_univ_iff_forall.2 fun y ↦ by
      obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (dist y x / r) one_lt_two
      exact Set.mem_iUnion.2 ⟨k, mem_ball.2 ((div_lt_iff₀ hr).1 hk)⟩
    rw [← huniv]; refine le_antisymm ((measure_iUnion_le _).trans ?_) zero_le
    calc ∑' k : ℕ, μ (ball x (2 ^ k * r))
        ≤ ∑' k : ℕ, (D : ℝ≥0∞) ^ k * μ (ball x r) :=
          tsum_le_tsum fun k ↦ hD.measure_ball_two_pow_mul_le x r k
      _ = 0 := by simp [h0]⟩
  have hDw : IsDoubling (μ.withDensity w) Dw :=
    (hw.isDoubling hD).mono (mul_le_mul_right
      (by simpa using ENNReal.toNNReal_mono ENNReal.coe_ne_top hK) _)
  refine hRH hD hw.aemeasurable hDw (fun y r E hEm hEB hμE ↦ ?_) x₀ R hR
  refine (hw.withDensity_le_of_measure_le_half hEm hEB hμE).trans ?_
  dsimp only [M]; gcongr

/-- Per-weight corollary of `MeasureTheory.Measure.exists_reverseHolder`: every `A_p` weight
(`1 < p`) on a doubling pseudometric Borel space satisfies a reverse Hölder inequality. -/
theorem IsMuckenhouptAp.exists_reverseHolder {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {D : ℝ≥0} (hD : IsDoubling μ D) {p : ℝ}
    {w : X → ℝ≥0∞} (hw : μ.IsMuckenhouptAp p w) :
    ∃ (ε : ℝ) (C : ℝ≥0∞), 0 < ε ∧ C < ∞ ∧
      ∀ (x₀ : X) (R : ℝ), 0 < R →
        (⨍⁻ z in ball x₀ R, w z ^ (1 + ε) ∂μ) ^ (1 / (1 + ε)) ≤
          C * ⨍⁻ z in ball x₀ R, w z ∂μ := by
  obtain ⟨ε, C, hε0, hC, hRH⟩ :=
    Measure.exists_reverseHolder D hw.one_lt (μ.muckenhouptApConst p w).toNNReal
  exact ⟨ε, C, hε0, hC, hRH hD hw (by rw [ENNReal.coe_toNNReal hw.const_lt_top.ne])⟩

end MeasureTheory.Measure
