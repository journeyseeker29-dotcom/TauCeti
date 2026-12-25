/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Muckenhoupt.Basic

/-!
# The trichotomy for `M_u`-`A₁` weights

Let `μ` be a measure on a pseudometric space that is finite on every open ball, and let
`u : X → ℝ≥0∞` be a.e. measurable with `M_u u ≤ C * u` everywhere for a finite constant `C`.
Then either `u = 0` almost everywhere, or `u = ∞` everywhere, or `0 < u < ∞` almost
everywhere; in the third case `u` is a Muckenhoupt `A₁` weight.

The two intermediate lemmas isolate the two propagation arguments: a nonzero integral forces
`M_u u`, hence `u`, to be positive everywhere, and a non-null set `{u = ∞}` forces `M_u u`,
hence `u`, to be infinite everywhere.

## Main results

* `MeasureTheory.Measure.forall_pos_of_lintegral_ne_zero_of_uncenteredMaximalFunction_le`: if
  `∫⁻ u ≠ 0`, then `0 < u x` for every `x`.
* `MeasureTheory.Measure.forall_eq_top_of_measure_eq_top_ne_zero_of_uncenteredMaximalFunction_le`:
  if `{u = ∞}` is not null, then `u x = ∞` for every `x`.
* `MeasureTheory.Measure.ae_eq_zero_or_forall_eq_top_or_ae_pos_and_ne_top`: the trichotomy.
* `MeasureTheory.Measure.isMuckenhouptA1_of_ae_pos_and_ne_top`: in the third case,
  `μ.IsMuckenhouptA1 u`.

## References

* P. W. Jones, *Factorization of `A_p` weights*, Ann. of Math. (2) **111** (1980), 511–530.
* L. Grafakos, *Modern Fourier Analysis*, 3rd ed., Springer GTM 250, 2014, §7.5.
-/

public section

namespace MeasureTheory.Measure

open MeasureTheory Metric Set TauCeti
open scoped ENNReal

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X}

/-- If every open ball has finite measure and `u` has nonzero integral, then
`TauCeti.uncenteredMaximalFunction μ u` is strictly positive everywhere. -/
private theorem uncenteredMaximalFunction_pos_of_lintegral_ne_zero
    (hball : ∀ y (r : ℝ), μ (ball y r) ≠ ∞) {u : X → ℝ≥0∞}
    (hu : ∫⁻ z, u z ∂μ ≠ 0) (x : X) :
    0 < uncenteredMaximalFunction μ u x := by
  have hcover : (⋃ n : ℕ, ball x ((n : ℝ) + 1)) = univ := by
    ext z
    simp only [mem_iUnion, mem_ball, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_gt (dist z x)
    exact ⟨n, by linarith⟩
  have hex : ∃ n : ℕ, ∫⁻ z in ball x ((n : ℝ) + 1), u z ∂μ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hu
    have hle : ∫⁻ z, u z ∂μ ≤ ∑' n : ℕ, ∫⁻ z in ball x ((n : ℝ) + 1), u z ∂μ := by
      rw [← setLIntegral_univ, ← hcover]
      exact lintegral_iUnion_le _ _
    simp only [hall, tsum_zero] at hle
    exact nonpos_iff_eq_zero.mp hle
  obtain ⟨n, hn⟩ := hex
  have hmem : x ∈ ball x ((n : ℝ) + 1) := mem_ball_self (by positivity)
  have havg : 0 < ⨍⁻ z in ball x ((n : ℝ) + 1), u z ∂μ := by
    rw [setLAverage_eq]
    exact ENNReal.div_pos hn (hball x ((n : ℝ) + 1))
  exact havg.trans_le (by simpa only [eNorm_eq_self] using
    setLAverage_le_uncenteredMaximalFunction μ u hmem)

variable {C : ℝ≥0∞} {u : X → ℝ≥0∞}

/-- **Positivity of an `M_u`-`A₁` weight with nonzero integral.** If every open ball has finite
measure, `M_u u ≤ C * u` everywhere, and `∫⁻ u ≠ 0`, then `0 < u x` for every `x`. -/
theorem forall_pos_of_lintegral_ne_zero_of_uncenteredMaximalFunction_le
    (hball : ∀ y (r : ℝ), μ (ball y r) ≠ ∞)
    (hA1 : ∀ x, uncenteredMaximalFunction μ u x ≤ C * u x) (hu : ∫⁻ z, u z ∂μ ≠ 0) (x : X) :
    0 < u x := by
  have hM := uncenteredMaximalFunction_pos_of_lintegral_ne_zero hball hu x
  have hCu : 0 < C * u x := hM.trans_le (hA1 x)
  exact pos_iff_ne_zero.mpr (right_ne_zero_of_mul hCu.ne')

variable [OpensMeasurableSpace X]

/-- **Propagation of `∞` for an `M_u`-`A₁` weight.** If every open ball has finite measure,
`u` is a.e. measurable, `M_u u ≤ C * u` everywhere with `C ≠ ∞`, and `{u = ∞}` is not null,
then `u x = ∞` for every `x`. -/
theorem forall_eq_top_of_measure_eq_top_ne_zero_of_uncenteredMaximalFunction_le
    (hball : ∀ y (r : ℝ), μ (ball y r) ≠ ∞) (hC : C ≠ ∞) (hu : AEMeasurable u μ)
    (hA1 : ∀ x, uncenteredMaximalFunction μ u x ≤ C * u x)
    (htop : μ {z | u z = ∞} ≠ 0) (x : X) :
    u x = ∞ := by
  have hcover : (⋃ n : ℕ, {z | u z = ∞} ∩ ball x ((n : ℝ) + 1)) = {z | u z = ∞} := by
    ext z; simp only [mem_iUnion, mem_inter_iff, mem_ball, mem_ofPred_eq]
    constructor
    · rintro ⟨_, hz, _⟩; exact hz
    · intro hz
      obtain ⟨n, hn⟩ := exists_nat_gt (dist z x)
      exact ⟨n, hz, by linarith⟩
  have hex : ∃ n : ℕ, μ ({z | u z = ∞} ∩ ball x ((n : ℝ) + 1)) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply htop
    rw [← hcover]
    exact measure_iUnion_null hall
  obtain ⟨n, hn⟩ := hex
  have hinf : ∫⁻ z in ball x ((n : ℝ) + 1), u z ∂μ = ∞ := by
    have hle := mul_meas_ge_le_lintegral₀
      (μ := μ.restrict (ball x ((n : ℝ) + 1))) hu.restrict (∞ : ℝ≥0∞)
    rw [Measure.restrict_apply' measurableSet_ball] at hle
    have hset : {z | (∞ : ℝ≥0∞) ≤ u z} = {z | u z = ∞} := by
      ext z; simp [top_le_iff]
    rw [hset, ENNReal.top_mul hn] at hle
    exact top_le_iff.mp hle
  have hMtop : uncenteredMaximalFunction μ u x = ∞ := by
    have hmem : x ∈ ball x ((n : ℝ) + 1) := mem_ball_self (by positivity)
    have havg : ⨍⁻ z in ball x ((n : ℝ) + 1), u z ∂μ = ∞ := by
      rw [setLAverage_eq, hinf, ENNReal.top_div_of_ne_top (hball x ((n : ℝ) + 1))]
    exact top_le_iff.mp (havg ▸ (by simpa only [eNorm_eq_self] using
      setLAverage_le_uncenteredMaximalFunction μ u hmem))
  have hCu := hA1 x
  rw [hMtop, top_le_iff] at hCu
  by_contra hux
  exact ENNReal.mul_ne_top hC hux hCu

/-- **Trichotomy for `M_u`-`A₁` weights.** If every open ball has finite measure, `u` is a.e.
measurable, and `M_u u ≤ C * u` everywhere with `C ≠ ∞`, then either `u = 0` almost
everywhere, or `u = ∞` everywhere, or `0 < u x < ∞` almost everywhere. -/
theorem ae_eq_zero_or_forall_eq_top_or_ae_pos_and_ne_top
    (hball : ∀ y (r : ℝ), μ (ball y r) ≠ ∞) (hC : C ≠ ∞) (hu : AEMeasurable u μ)
    (hA1 : ∀ x, uncenteredMaximalFunction μ u x ≤ C * u x) :
    (u =ᵐ[μ] 0) ∨ (∀ x, u x = ∞) ∨ (∀ᵐ x ∂μ, 0 < u x ∧ u x ≠ ∞) := by
  by_cases h0 : ∫⁻ z, u z ∂μ = 0
  · exact Or.inl ((lintegral_eq_zero_iff' hu).mp h0)
  by_cases htop : μ {z | u z = ∞} = 0
  · refine Or.inr (Or.inr ?_)
    have hpos := forall_pos_of_lintegral_ne_zero_of_uncenteredMaximalFunction_le hball hA1 h0
    have hne : ∀ᵐ x ∂μ, u x ≠ ∞ := by
      rwa [ae_iff, show {a | ¬u a ≠ ∞} = {z | u z = ∞} by ext; simp]
    exact hne.mono fun x hx ↦ ⟨hpos x, hx⟩
  · exact Or.inr (Or.inl
      (forall_eq_top_of_measure_eq_top_ne_zero_of_uncenteredMaximalFunction_le
        hball hC hu hA1 htop))

/-- **The third case of the trichotomy gives an `A₁` weight.** If every open ball has finite
measure, `u` is a.e. measurable, `M_u u ≤ C * u` everywhere with `C ≠ ∞`, and
`0 < u x < ∞` almost everywhere, then `u` belongs to the Muckenhoupt class `A₁`. -/
theorem isMuckenhouptA1_of_ae_pos_and_ne_top
    (hball : ∀ y (r : ℝ), μ (ball y r) ≠ ∞) (hC : C ≠ ∞) (hu : AEMeasurable u μ)
    (hA1 : ∀ x, uncenteredMaximalFunction μ u x ≤ C * u x)
    (hthird : ∀ᵐ x ∂μ, 0 < u x ∧ u x ≠ ∞) :
    μ.IsMuckenhouptA1 u := by
  have hpos : ∀ᵐ x ∂μ, 0 < u x := hthird.mono fun _ hx ↦ hx.1
  have hlt : ∀ᵐ x ∂μ, u x < ∞ := hthird.mono fun _ hx ↦ hx.2.lt_top
  refine ⟨hu, hpos, hlt, fun x r ↦ lt_top_iff_ne_top.mpr (hball x r), ?_⟩
  exact ((muckenhouptA1Const_le_iff hpos hlt).mpr (ae_of_all μ hA1)).trans_lt hC.lt_top

end MeasureTheory.Measure
