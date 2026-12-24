module

import TauCeti.MeasureTheory.Integral.Extrapolation.MuckenhouptA1
import TauCeti.MeasureTheory.Integral.Extrapolation.RubioDeFrancia
import TauCeti.MeasureTheory.Integral.MaximalFunction.Doubling.Strong
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-! # Use test -/

open MeasureTheory Metric TauCeti
open scoped ENNReal NNReal

/-- Every nonzero `h ∈ Lᵖ` of a doubling measure lies below an `A₁` weight of comparable norm. -/
example {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsLocallyFiniteMeasure μ] {D : ℝ≥0} (hD : IsDoubling μ D) {p : ℝ≥0∞}
    (hp : 1 < p) (hp_top : p ≠ ∞) {h : X → ℝ≥0∞} (hh : eLpNorm h p μ ≠ ∞)
    (h0 : ∫⁻ x, h x ∂μ ≠ 0) :
    ∃ v, μ.IsMuckenhouptA1 v ∧ h ≤ v ∧ eLpNorm v p μ ≤ 2 * eLpNorm h p μ :=
  ⟨_, (hD.isMuckenhouptA1_rubioDeFrancia hp hp_top le_rfl ENNReal.ofReal_ne_top hh h0).1,
    le_rubioDeFrancia _ _ _, eLpNorm_rubioDeFrancia_le
      (fun u _ ↦ (measurable_uncenteredMaximalFunction μ u).aemeasurable) hp.le
      (fun u _ ↦ eLpNorm_uncenteredMaximalFunction_le_of_isDoubling hD u hp hp_top)
      (aestronglyMeasurable_of_eLpNorm_ne_top hh).aemeasurable⟩

/-- The weighted form gives the converse factorization step: two majorants make an `A_p` weight. -/
example {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} (hball : ∀ (x : X) (r : ℝ), μ (ball x r) < ∞) {w : X → ℝ≥0∞}
    (hw : AEMeasurable w μ) (hw0 : ∀ᵐ x ∂μ, w x ≠ 0) {p : ℝ≥0∞} (hp : 1 ≤ p) {C : ℝ≥0∞}
    (hC : C ≠ ∞) (hb : ∀ u : X → ℝ≥0∞, AEMeasurable u (μ.withDensity w) →
      eLpNorm (uncenteredMaximalFunction μ u) p (μ.withDensity w) ≤
        C * eLpNorm u p (μ.withDensity w))
    {g h : X → ℝ≥0∞} (hg : eLpNorm g p (μ.withDensity w) ≠ ∞) (hg0 : ∫⁻ x, g x ∂μ ≠ 0)
    (hh : eLpNorm h p (μ.withDensity w) ≠ ∞) (hh0 : ∫⁻ x, h x ∂μ ≠ 0) {s : ℝ} (hs : 1 < s) :
    μ.IsMuckenhouptAp s (fun x ↦ rubioDeFrancia (uncenteredMaximalFunction μ) C g x *
      rubioDeFrancia (uncenteredMaximalFunction μ) C h x ^ (1 - s)) :=
  have hac := withDensity_absolutelyContinuous' hw hw0
  (Measure.isMuckenhouptA1_rubioDeFrancia hball hac hp hC hb hg hg0).1.isMuckenhouptAp_mul_rpow_one_sub
    hs (Measure.isMuckenhouptA1_rubioDeFrancia hball hac hp hC hb hh hh0).1

/-- The hypotheses are satisfied: a point mass on a one-point space and `h = 1`. -/
example : (Measure.dirac PUnit.unit.{1}).IsMuckenhouptA1
    (rubioDeFrancia (uncenteredMaximalFunction (Measure.dirac PUnit.unit.{1})) 2 fun _ ↦ 1) := by
  have hD : IsDoubling (Measure.dirac PUnit.unit.{1}) 1 := isDoubling_iff.2 fun x r ↦ by
    rcases le_or_gt r 0 with hr | hr
    · simp [ball_eq_empty.2 hr, ball_eq_empty.2 (by linarith : 2 * r ≤ 0)]
    · have : ball x r = Set.univ := Set.eq_univ_of_forall fun y ↦ by simp [hr]
      simp only [this, ENNReal.coe_one, one_mul]
      exact measure_mono (Set.subset_univ _)
  refine (hD.isMuckenhouptA1_rubioDeFrancia (p := 2) (C := 2) (by norm_num) (by simp) ?_ (by simp) ?_ ?_).1
  · norm_num
  · first | simp [eLpNorm_const] | (rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp) (by simp) aestronglyMeasurable_const]; simp)
  · simp

#print axioms MeasureTheory.Measure.isMuckenhouptA1_rubioDeFrancia
#print axioms TauCeti.IsDoubling.isMuckenhouptA1_rubioDeFrancia
