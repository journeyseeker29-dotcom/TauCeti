import TauCeti.MeasureTheory.Integral.Extrapolation.RubioDeFrancia
import TauCeti.MeasureTheory.Function.LpSeminorm.WithDensity

/-! # Use test (scratch, not filed) -/

open MeasureTheory TauCeti
open scoped ENNReal

#check @lintegral_rpow_mul_le_of_extrapolation
#check @lintegral_rpow_enorm_mul_eq_eLpNorm_withDensity_rpow
#print axioms lintegral_rpow_mul_le_of_extrapolation
#print axioms lintegral_rpow_enorm_mul_eq_eLpNorm_withDensity_rpow

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The hypotheses on `M` can be met: `M = id`, `K₁ = K₂ = 1`, `p₀ = 2`. -/
example {p q : ℝ} (hpq : p.HolderConjugate q) {w : X → ℝ≥0∞} (hw : AEMeasurable w μ)
    (h0 : ∀ᵐ x ∂μ, 0 < w x) (ht : ∀ᵐ x ∂μ, w x ≠ ∞) {f g : X → ℝ≥0∞} (hf : AEMeasurable f μ)
    (hg : AEMeasurable g μ) (hfg : ∀ x, f x ≤ g x) (hfin : ∫⁻ x, f x ^ p * w x ∂μ ≠ ∞) :
    ∫⁻ x, f x ^ p * w x ∂μ ≤ (4 * 1 ^ (1 / (2 : ℝ))) ^ p * ∫⁻ x, g x ^ p * w x ∂μ :=
  lintegral_rpow_mul_le_of_extrapolation (M := id) (K₁ := 1) (K₂ := 1) (fun _ h ↦ h) hpq hw h0 ht
    (fun _ _ ↦ by simp) hf (fun _ _ _ ↦ le_rfl) (fun _ _ _ _ _ ↦ le_rfl) one_le_two one_ne_zero
    ENNReal.one_ne_top one_ne_zero ENNReal.one_ne_top (fun _ _ ↦ by simp) hg
    (fun _ _ _ _ _ _ _ _ _ ↦ by
      rw [one_mul]
      exact lintegral_mono fun x ↦ mul_le_mul_left
        (ENNReal.rpow_le_rpow (hfg x) zero_le_two) _) hfin

/-- The conclusion as a bound of weighted seminorms, for functions with values in normed groups. -/
example {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] {p : ℝ} {N : ℝ≥0∞}
    (hp : 0 < p) {w : X → ℝ≥0∞} (hw : AEMeasurable w μ) {f : X → E} {g : X → F}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (h : ∫⁻ x, ‖f x‖ₑ ^ p * w x ∂μ ≤ (4 * N) ^ p * ∫⁻ x, ‖g x‖ₑ ^ p * w x ∂μ) :
    eLpNorm f (.ofReal p) (μ.withDensity w) ≤ 4 * N * eLpNorm g (.ofReal p) (μ.withDensity w) := by
  rwa [lintegral_rpow_enorm_mul_eq_eLpNorm_withDensity_rpow hw hf hp,
    lintegral_rpow_enorm_mul_eq_eLpNorm_withDensity_rpow hw hg hp,
    ← ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.rpow_le_rpow_iff hp] at h
