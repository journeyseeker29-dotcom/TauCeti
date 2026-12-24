module

public import TauCeti.MeasureTheory.Measure.Muckenhoupt.Doubling

/-!
# Use test
-/

public section

namespace MeasureTheory.Measure

open MeasureTheory Metric TauCeti
open scoped ENNReal NNReal

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X} {D : ℝ≥0} {p : ℝ}
  {w : X → ℝ≥0∞}

#check @IsMuckenhouptAp.measure_div_rpow_le
#check @IsMuckenhouptAp.one_le_muckenhouptApConst
#check @IsMuckenhouptAp.isDoubling_withDensity
#print axioms IsMuckenhouptAp.isDoubling_withDensity

/-- product form -/
theorem use_mul (hw : μ.IsMuckenhouptAp p w) {x : X} {r : ℝ} {E : Set X} (hE : E ⊆ ball x r) :
    (μ.withDensity w) (ball x r) * (μ E / μ (ball x r)) ^ p ≤
      μ.muckenhouptApConst p w * (μ.withDensity w) E := by
  grw [hw.measure_div_rpow_le hE, mul_left_comm, ENNReal.mul_div_le]

/-- A_infinity: `E` of large relative measure has large relative weight -/
theorem use_ainfty (hw : μ.IsMuckenhouptAp p w) {x : X} {r : ℝ} {E : Set X} (hE : E ⊆ ball x r)
    {a : ℝ≥0∞} (ha : a ≤ μ E / μ (ball x r)) :
    a ^ p / μ.muckenhouptApConst p w ≤ (μ.withDensity w) E / (μ.withDensity w) (ball x r) := by
  refine ENNReal.div_le_of_le_mul' (le_trans ?_ (hw.measure_div_rpow_le hE))
  exact ENNReal.rpow_le_rpow ha (one_pos.trans hw.one_lt).le

/-- the weighted measure has the growth bound -/
theorem use_growth (hw : μ.IsMuckenhouptAp p w) (hD : IsDoubling μ D) (x : X) (r : ℝ) (k : ℕ) :
    (μ.withDensity w) (ball x (2 ^ k * r)) ≤
      ((D ^ p * (μ.muckenhouptApConst p w).toNNReal : ℝ≥0) : ℝ≥0∞) ^ k *
        (μ.withDensity w) (ball x r) :=
  (hw.isDoubling_withDensity hD).measure_ball_two_pow_mul_le x r k

/-- `A₁` weights are doubling through `A₁ ⊆ A_p` -/
theorem use_a1 (hw : μ.IsMuckenhouptA1 w) (hD : IsDoubling μ D) :
    ∃ D' : ℝ≥0, IsDoubling (μ.withDensity w) D' :=
  ⟨_, (hw.isMuckenhouptAp one_lt_two).isDoubling_withDensity hD⟩

theorem use_one_le_a1 (hw : μ.IsMuckenhouptA1 w) (hμ : μ ≠ 0) : 1 ≤ μ.muckenhouptA1Const w :=
  ((hw.isMuckenhouptAp one_lt_two).one_le_muckenhouptApConst hμ).trans
    (muckenhouptApConst_le_muckenhouptA1Const one_lt_two hw)

end MeasureTheory.Measure
