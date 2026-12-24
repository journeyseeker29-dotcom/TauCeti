import TauCeti.MeasureTheory.Integral.HaarToSphere.Line
import TauCeti.MeasureTheory.Integral.CalderonZygmund.MethodOfRotations

/-! # Use test (scratch, not filed) -/

open MeasureTheory Metric Set TauCeti
open scoped RealInnerProductSpace

#check @MeasureTheory.Integrable.ae_integrable_abs_pow_smul_toSphere
#check @TauCeti.integral_eq_inv_two_smul_integral_toSphere_integral
#check @TauCeti.setIntegral_methodOfRotationsKernel_smul
#print axioms MeasureTheory.Integrable.ae_integrable_abs_pow_smul_toSphere
#print axioms TauCeti.integral_eq_inv_two_smul_integral_toSphere_integral
#print axioms TauCeti.setIntegral_methodOfRotationsKernel_smul

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- The roadmap's graph Riesz kernel, complex-valued `f`, in the roadmap's `*` form. -/
example (h : E → ℝ) (ℓ : E →ₗ[ℝ] ℝ) (f : E → ℂ) (x : E) (ε : ℝ)
    (hint : IntegrableOn (fun y ↦ ((ℓ (x - y) : ℝ) : ℂ) *
        (((‖x - y‖ ^ 2 + (h x - h y) ^ 2) ^
          (-(((Module.finrank ℝ E : ℝ) + 1) / 2)) : ℝ) : ℂ) * f y) {y | ε < ‖x - y‖} μ) :
    ∫ y in {y | ε < ‖x - y‖}, ((ℓ (x - y) : ℝ) : ℂ) *
        (((‖x - y‖ ^ 2 + (h x - h y) ^ 2) ^
          (-(((Module.finrank ℝ E : ℝ) + 1) / 2)) : ℝ) : ℂ) * f y ∂μ =
      (2 : ℝ)⁻¹ • ∫ θ : sphere (0 : E) 1, (ℓ θ : ℂ) * (∫ s in {s : ℝ | ε < |s|},
        (((1 + ((h x - h (x - s • (θ : E))) / s) ^ 2) ^
          (-(((Module.finrank ℝ E : ℝ) + 1) / 2)) : ℝ) : ℂ) * (s : ℂ)⁻¹ *
            f (x - s • (θ : E))) ∂μ.toSphere := by
  simp only [← methodOfRotationsKernel_riesz, ← smul_eq_mul (_ : ℂ) (f _)] at hint ⊢
  exact setIntegral_methodOfRotationsKernel_smul (fun θ w ↦ by simp) h f x ε hint

/-- The untruncated identity: take `ε = -1`. -/
example {Ω : E → ℂ} {F : ℝ → ℂ} (hpar : ∀ θ w, Ω (-θ) * F (-w) = -(Ω θ * F w))
    (h : E → ℝ) (f : E → ℂ) (x : E)
    (hint : Integrable (fun y ↦ methodOfRotationsKernel h Ω F x y • f y) μ) :
    ∫ y, methodOfRotationsKernel h Ω F x y • f y ∂μ =
      (2 : ℝ)⁻¹ • ∫ θ : sphere (0 : E) 1, Ω θ • (∫ s : ℝ,
        (F ((h x - h (x - s • (θ : E))) / s) * (s : ℂ)⁻¹) • f (x - s • (θ : E))) ∂μ.toSphere := by
  have hE (y : E) : (-1 : ℝ) < ‖x - y‖ := neg_one_lt_zero.trans_le (norm_nonneg _)
  have hR (s : ℝ) : (-1 : ℝ) < |s| := neg_one_lt_zero.trans_le (abs_nonneg _)
  simpa [hE, hR] using setIntegral_methodOfRotationsKernel_smul (μ := μ) hpar h f x (-1)
    (by simpa [hE] using hint)

/-- The next step: a bound `B θ` for the line integrals bounds the truncated integral. -/
example {Ω : E → ℂ} {F : ℝ → ℂ} (hpar : ∀ θ w, Ω (-θ) * F (-w) = -(Ω θ * F w))
    (h : E → ℝ) (f : E → ℂ) (x : E) (ε : ℝ) (B : sphere (0 : E) 1 → ℝ) (hB : Integrable B μ.toSphere)
    (hint : IntegrableOn (fun y ↦ methodOfRotationsKernel h Ω F x y • f y) {y | ε < ‖x - y‖} μ)
    (hline : ∀ θ : sphere (0 : E) 1, ‖Ω θ • ∫ s in {s : ℝ | ε < |s|},
      (F ((h x - h (x - s • (θ : E))) / s) * (s : ℂ)⁻¹) • f (x - s • (θ : E))‖ ≤ B θ) :
    ‖∫ y in {y | ε < ‖x - y‖}, methodOfRotationsKernel h Ω F x y • f y ∂μ‖ ≤
      2⁻¹ * ∫ θ, B θ ∂μ.toSphere := by
  rw [setIntegral_methodOfRotationsKernel_smul hpar h f x ε hint, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le hB (ae_of_all _ hline))
    (by positivity)
end
