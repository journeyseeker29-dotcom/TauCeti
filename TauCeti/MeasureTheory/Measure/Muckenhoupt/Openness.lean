/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Muckenhoupt.ReverseHolder

/-!
# Uniform openness (self-improvement) of Muckenhoupt `A_p` weights

This file establishes the uniform self-improvement (openness) property of Muckenhoupt `A_p`
weights on a pseudometric Borel space `(X, μ)` with a doubling measure `μ`, with constants depending
uniformly on `(D, p, K)` for weights with `[w]_{A_p} ≤ K`.

## Main results

* `MeasureTheory.Measure.exists_muckenhouptApConst_sub_le`: **uniform openness
  (self-improvement)** of `A_p` on doubling pseudometric Borel spaces: given `D : ℝ≥0`,
  `1 < p`, and `K : ℝ≥0`, there exist `0 < δ < p - 1` and `K' < ∞` such that every
  `w ∈ A_p` with `μ.muckenhouptApConst p w ≤ K` satisfies `μ.IsMuckenhouptAp (p - δ) w`
  and `μ.muckenhouptApConst (p - δ) w ≤ K'`.
* `MeasureTheory.Measure.IsMuckenhouptAp.exists_lt_isMuckenhouptAp`: per-weight corollary of
  openness.

## References

* B. Muckenhoupt, *Weighted norm inequalities for the Hardy maximal function*,
  Trans. Amer. Math. Soc. **165** (1972), 207–226.
* R. R. Coifman and C. Fefferman, *Weighted norm inequalities for maximal functions and
  singular integrals*, Studia Math. **51** (1974), 241–250.
* J. Duoandikoetxea, *Fourier Analysis*, Grad. Stud. Math. **29**, AMS (2001), Chapter 7.
-/

public section

open MeasureTheory Metric TauCeti
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

/-- **Uniform openness (self-improvement) of `A_p`:** given `D : ℝ≥0`, `1 < p`, and `K : ℝ≥0`,
there exist `0 < δ < p - 1` and `K' < ∞` (depending only on `D, p, K`) such that for every
`D`-doubling measure `μ` on a pseudometric Borel space `X` and for every `w ∈ A_p`
with `μ.muckenhouptApConst p w ≤ K`, we have `μ.IsMuckenhouptAp (p - δ) w` and
`μ.muckenhouptApConst (p - δ) w ≤ K'`. -/
theorem exists_muckenhouptApConst_sub_le (D : ℝ≥0) {p : ℝ} (hp : 1 < p) (K : ℝ≥0) :
    ∃ (δ : ℝ) (K' : ℝ≥0∞), 0 < δ ∧ δ < p - 1 ∧ K' < ∞ ∧
      ∀ {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
        {μ : Measure X},
        IsDoubling μ D → ∀ {w : X → ℝ≥0∞}, μ.IsMuckenhouptAp p w →
          μ.muckenhouptApConst p w ≤ K →
          μ.IsMuckenhouptAp (p - δ) w ∧ μ.muckenhouptApConst (p - δ) w ≤ K' := by
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  obtain ⟨ε, C, hε0, hC, hRH⟩ :=
    exists_reverseHolder D (by rw [one_lt_div hp1]; linarith) (K ^ (p - 1)⁻¹)
  set q : ℝ := 1 + (p - 1) / (1 + ε)
  have h1q : 1 < q := lt_add_of_pos_right 1 (div_pos hp1 (by linarith))
  have hqp : q < p := by have := div_lt_self hp1 (lt_add_of_pos_right 1 hε0); linarith
  have hK' : C ^ (p - 1) * K < ∞ :=
    ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp1.le hC.ne) ENNReal.coe_lt_top
  refine ⟨p - q, C ^ (p - 1) * K, sub_pos.2 hqp, by linarith, hK', ?_⟩
  intro _ _ _ _ μ hD w hw hK; rw [sub_sub_cancel]
  rcases eq_or_ne μ 0 with rfl | hμ
  · have hle0 : (0 : Measure _).muckenhouptApConst q w ≤ 0 :=
      muckenhouptApConst_le_iff.2 fun x r _ ↦ by
        simp [ENNReal.zero_rpow_of_pos (sub_pos.2 h1q)]
    exact ⟨⟨h1q, hw.aemeasurable, hw.ae_pos, hw.ae_lt_top, hw.measure_ball_lt_top,
      hle0.trans_lt ENNReal.zero_lt_top⟩, hle0.trans (zero_le _)⟩
  haveI : IsLocallyFiniteMeasure μ :=
    ⟨fun x ↦ ⟨ball x 1, ball_mem_nhds x one_pos, hw.measure_ball_lt_top x 1⟩⟩
  haveI : μ.IsOpenPosMeasure := hD.isOpenPosMeasure hμ
  have hdualK : μ.muckenhouptApConst (p / (p - 1)) (fun x ↦ w x ^ (-(p - 1)⁻¹)) ≤
      ((K ^ (p - 1)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    rw [muckenhouptApConst_dual hp, ENNReal.coe_rpow_of_nonneg K (inv_nonneg.2 hp1.le)]
    exact ENNReal.rpow_le_rpow hK (inv_nonneg.2 hp1.le)
  have hexp : -(q - 1)⁻¹ = -(p - 1)⁻¹ * (1 + ε) := by
    simp only [q, add_sub_cancel_left, inv_div]; ring
  have hle : μ.muckenhouptApConst q w ≤ C ^ (p - 1) * K := by
    refine muckenhouptApConst_le_iff.2 fun x r hr ↦ ?_
    have hpow : (⨍⁻ z in ball x r, w z ^ (-(q - 1)⁻¹) ∂μ) ^ (q - 1) ≤
        C ^ (p - 1) * (⨍⁻ z in ball x r, w z ^ (-(p - 1)⁻¹) ∂μ) ^ (p - 1) := by
      have hq1 : q - 1 = (1 / (1 + ε)) * (p - 1) := by dsimp only [q]; ring
      have hrew : (fun z ↦ w z ^ (-(q - 1)⁻¹)) = fun z ↦ (w z ^ (-(p - 1)⁻¹)) ^ (1 + ε) := by
        ext z; rw [hexp, ENNReal.rpow_mul]
      rw [hrew, hq1, ENNReal.rpow_mul]
      exact (ENNReal.rpow_le_rpow (hRH hD hw.dual hdualK x r hr) hp1.le).trans_eq
        (ENNReal.mul_rpow_of_nonneg _ _ hp1.le)
    have hball := (setLAverage_mul_setLAverage_rpow_le_muckenhouptApConst μ p w x r).trans hK
    exact (mul_le_mul_right hpow _).trans <| by rw [mul_left_comm]; exact mul_le_mul_right hball _
  exact ⟨⟨h1q, hw.aemeasurable, hw.ae_pos, hw.ae_lt_top, hw.measure_ball_lt_top,
    hle.trans_lt hK'⟩, hle⟩

/-- Per-weight corollary of `MeasureTheory.Measure.exists_muckenhouptApConst_sub_le`: let `μ` be
a doubling measure on a pseudometric Borel space. If `w` is in `A_p`, then `w` is in `A_q` for
some `1 < q < p`. -/
theorem IsMuckenhouptAp.exists_lt_isMuckenhouptAp {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {D : ℝ≥0} (hD : IsDoubling μ D) {p : ℝ}
    {w : X → ℝ≥0∞}
    (hw : μ.IsMuckenhouptAp p w) :
    ∃ q : ℝ, 1 < q ∧ q < p ∧ μ.IsMuckenhouptAp q w := by
  obtain ⟨δ, _, hδ0, hδp, _, hopen⟩ :=
    exists_muckenhouptApConst_sub_le D hw.one_lt (μ.muckenhouptApConst p w).toNNReal
  exact ⟨p - δ, by linarith, by linarith,
    (hopen hD hw (by rw [ENNReal.coe_toNNReal hw.const_lt_top.ne])).1⟩

end MeasureTheory.Measure
