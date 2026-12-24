module

public import TauCeti.MeasureTheory.Measure.Muckenhoupt.Basic
import TauCeti.MeasureTheory.Integral.Average.PowerMean

/-! # Use test -/

public section

open MeasureTheory Metric Measure
open scoped ENNReal

#check @muckenhouptApConst_le_of_exponent_le
#check @IsMuckenhouptAp.mono_exponent
#check @muckenhouptApConst_rpow_one_sub
#check @isMuckenhouptAp_rpow_one_sub_iff

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X} {p : ℝ}
  {w : X → ℝ≥0∞}

/-- `A₂` is invariant under `w ↦ w⁻¹`, with the same constant. -/
theorem use_a2 (w : X → ℝ≥0∞) :
    μ.muckenhouptApConst 2 (fun x ↦ (w x)⁻¹) = μ.muckenhouptApConst 2 w := by
  have h := muckenhouptApConst_rpow_one_sub (μ := μ) Real.HolderConjugate.two_two w
  norm_num [ENNReal.rpow_neg_one] at h
  exact h

/-- the explicit exponent -/
theorem use_explicit (hw : μ.IsMuckenhouptAp p w) :
    μ.IsMuckenhouptAp (p / (p - 1)) (fun x ↦ w x ^ (1 - p / (p - 1))) :=
  (isMuckenhouptAp_rpow_one_sub_iff (Real.HolderConjugate.conjExponent hw.one_lt)).2 hw

/-- the form of the definition -/
theorem use_def_form (hw : μ.IsMuckenhouptAp p w) :
    ∃ q, p.HolderConjugate q ∧ μ.IsMuckenhouptAp q (fun x ↦ w x ^ (-(p - 1)⁻¹)) := by
  have hpq := Real.HolderConjugate.conjExponent hw.one_lt
  refine ⟨_, hpq, ?_⟩
  have h1 : (p - 1)⁻¹ = p.conjExponent - 1 :=
    inv_eq_of_mul_eq_one_right (by linear_combination hpq.mul_eq_add)
  rw [h1, neg_sub]
  exact (isMuckenhouptAp_rpow_one_sub_iff hpq).2 hw

/-- Openness of `A_p` from the reverse Hölder inequality for all weights in the classes. -/
theorem use_openness
    (RH : ∀ (a : ℝ) (u : X → ℝ≥0∞), μ.IsMuckenhouptAp a u → ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ≥0∞, C < ∞ ∧
      ∀ (x : X) (r : ℝ), ⨍⁻ z in ball x r, u z ^ (1 + ε) ∂μ ≤
        C * (⨍⁻ z in ball x r, u z ∂μ) ^ (1 + ε))
    (hw : μ.IsMuckenhouptAp p w) :
    ∃ p₀, 1 < p₀ ∧ p₀ < p ∧ ∀ s, p₀ ≤ s → μ.IsMuckenhouptAp s w := by
  have hpq := Real.HolderConjugate.conjExponent hw.one_lt
  set q := p.conjExponent
  obtain ⟨ε, hε, C, hC, hRH⟩ := RH q _ ((isMuckenhouptAp_rpow_one_sub_iff hpq).2 hw)
  have hp := hpq.sub_one_pos
  have hmul : (p - 1) * (q - 1) = 1 := by linear_combination hpq.mul_eq_add
  have h1 : (0 : ℝ) < 1 + ε := by linarith
  have hd : 0 < (p - 1) / (1 + ε) := div_pos hp h1
  have hlt : (p - 1) / (1 + ε) < p - 1 := div_lt_self hp (by linarith)
  refine ⟨1 + (p - 1) / (1 + ε), by linarith, by linarith, fun s hs ↦ ?_⟩
  refine IsMuckenhouptAp.mono_exponent ⟨by linarith, hw.aemeasurable, hw.ae_pos, hw.ae_lt_top,
    hw.measure_ball_lt_top, ?_⟩ hs
  refine ((muckenhouptApConst_le_iff (C := C ^ ((p - 1) / (1 + ε)) *
    μ.muckenhouptApConst p w)).2 fun x r _ ↦ ?_).trans_lt (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg hd.le hC.ne) hw.const_lt_top)
  have hinv : -(p - 1)⁻¹ = 1 - q := by rw [inv_eq_of_mul_eq_one_right hmul, neg_sub]
  have he : -((p - 1) / (1 + ε))⁻¹ = (1 - q) * (1 + ε) := by rw [inv_div, ← hinv]; ring
  simp only [add_sub_cancel_left, he, ENNReal.rpow_mul]
  calc _ ≤ (⨍⁻ z in ball x r, w z ∂μ) *
        (C * (⨍⁻ z in ball x r, w z ^ (1 - q) ∂μ) ^ (1 + ε)) ^ ((p - 1) / (1 + ε)) := by
          gcongr; exact hRH x r
    _ = C ^ ((p - 1) / (1 + ε)) * ((⨍⁻ z in ball x r, w z ∂μ) *
        (⨍⁻ z in ball x r, w z ^ (1 - q) ∂μ) ^ (p - 1)) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hd.le, ← ENNReal.rpow_mul, mul_div_cancel₀ _ h1.ne']
          ring
    _ ≤ _ := by
          rw [← hinv]; gcongr
          exact setLAverage_mul_setLAverage_rpow_le_muckenhouptApConst μ p w x r
