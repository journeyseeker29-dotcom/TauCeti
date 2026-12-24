module

public import TauCeti.MeasureTheory.Integral.CalderonZygmund.CalderonCommutator
import TauCeti.MeasureTheory.Integral.NormRpow

/-! # Use test -/

public section

open Complex MeasureTheory Metric Set TauCeti
open scoped NNReal ENNReal

/-- The kernel `(x - y)⁻¹` is integrable against `L²` functions off a ball. -/
theorem use_integrable {f : ℝ → ℂ} (hf : MemLp f 2) {η : ℝ} (hη : 0 < η) (x : ℝ) :
    IntegrableOn (fun y : ℝ ↦ ((x : ℂ) - y)⁻¹ • f y) {y | η < |x - y|} := by
  have hs : {y : ℝ | η < |x - y|} = (closedBall x η)ᶜ := by
    ext y; simp [dist_comm y x, Real.dist_eq]
  have hK : MemLp (fun y : ℝ ↦ ((x : ℂ) - y)⁻¹) 2 (volume.restrict {y | η < |x - y|}) := by
    rw [hs, memLp_two_iff_integrable_sq_norm (by fun_prop)]
    refine (integrableOn_norm_sub_rpow_compl_closedBall (mu := volume) (s := -2) (by simp) hη x).congr
      (.of_forall fun y ↦ ?_)
    simp only [← ofReal_sub, norm_inv, norm_real, inv_pow]
    rw [Real.rpow_neg (norm_nonneg _), Real.rpow_two]
  exact hK.integrable_mul (hf.restrict _)

/-- The truncated operators of the roadmap, for `f ∈ L²` and real `h`: `T_lam = ∑ (-lam)^k C_k`. -/
theorem use_truncation {h : ℝ → ℝ} {L : ℝ≥0} (hh : LipschitzWith L h) {lam : ℂ}
    (hlam : ‖lam‖ * L < 1) {f : ℝ → ℂ} (hf : MemLp f 2) {η : ℝ} (hη : 0 < η) (x : ℝ) :
    HasSum (fun k : ℕ ↦ (-lam) ^ k * ∫ y in {y : ℝ | η < |x - y|},
        ((((h x - h y) / (x - y)) ^ k / (x - y) : ℝ) : ℂ) * f y)
      (∫ y in {y : ℝ | η < |x - y|}, f y / ((x + lam * h x) - (y + lam * h y))) := by
  have hh' : LipschitzWith L fun s ↦ (h s : ℂ) := by
    simpa only [one_mul, Function.comp_def] using isometry_ofReal.lipschitzWith.comp hh
  simpa [cauchyCurveKernel_apply, div_eq_mul_inv, mul_comm (f _)] using
    hh'.hasSum_integral_cauchyCurveKernel_ofReal_add_mul hlam (use_integrable hf hη x)
