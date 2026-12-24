module

public import TauCeti.MeasureTheory.Measure.Muckenhoupt.Necessity
public import Mathlib.Analysis.Complex.Basic

/-! # Use test -/

public section

open MeasureTheory Metric Measure TauCeti
open scoped ENNReal NNReal

#check @muckenhouptApConst_le_of_setLAverage_rpow_mul_le
#check @muckenhouptApConst_le_of_weakType
#check @muckenhouptApConst_le_of_strongType

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X} {p : ℝ}
  {w : X → ℝ≥0∞}

/-- The direction "bounded implies `A_p`" of the roadmap's `muckenhoupt`, in its form. -/
theorem use_roadmap [OpensMeasurableSpace X] (hp : 1 < p)
    (h : ∃ C : ℝ≥0, ∀ f : X → ℂ, AEStronglyMeasurable f μ →
      ∫⁻ x, uncenteredMaximalFunction μ f x ^ p * w x ∂μ ≤ C * ∫⁻ x, ‖f x‖ₑ ^ p * w x ∂μ) :
    μ.muckenhouptApConst p w < ⊤ := by
  obtain ⟨C, hC⟩ := h
  refine (muckenhouptApConst_le_of_strongType (C := C) hp fun f ↦ ?_).trans_lt ENNReal.coe_lt_top
  have he (x : X) : ‖(((f x : ℝ≥0) : ℝ) : ℂ)‖ₑ = ‖f x‖ₑ := by
    simp [enorm_eq_nnnorm, eNorm_eq_nnNorm]
  have hf : Measurable fun x ↦ (((f x : ℝ≥0) : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp (measurable_coe_nnreal_real.comp f.measurable)
  have := hC _ hf.stronglyMeasurable.aestronglyMeasurable
  simp only [he] at this
  rwa [show uncenteredMaximalFunction μ (fun x ↦ (((f x : ℝ≥0) : ℝ) : ℂ)) =
    uncenteredMaximalFunction μ f from funext fun _ ↦ uncenteredMaximalFunction_congr_ae
      (.of_forall he)] at this

/-- Membership in `A_p` from a weak type inequality for all `ℝ≥0∞`-valued functions. -/
theorem use_membership (hp : 1 < p) (hw : AEMeasurable w μ) (h0 : ∀ᵐ x ∂μ, 0 < w x)
    (ht : ∀ᵐ x ∂μ, w x < ∞) (hμ : ∀ (x : X) (r : ℝ), μ (ball x r) < ∞) {C : ℝ≥0∞} (hC : C < ∞)
    (h : ∀ f : X → ℝ≥0∞, AEMeasurable f μ → ∀ t : ℝ≥0∞,
      t ^ p * (μ.withDensity w) {x | t < uncenteredMaximalFunction μ f x} ≤
        C * ∫⁻ x, f x ^ p * w x ∂μ) : μ.IsMuckenhouptAp p w := by
  refine ⟨hp, hw, h0, ht, hμ, (muckenhouptApConst_le_of_weakType hp fun f t ↦ ?_).trans_lt hC⟩
  have hM := uncenteredMaximalFunction_enorm μ f
  simp only [NNReal.eNorm_eq_coe] at hM ⊢
  simpa only [hM] using h (fun x ↦ (f x : ℝ≥0∞)) f.measurable.coe_nnreal_ennreal.aemeasurable t
