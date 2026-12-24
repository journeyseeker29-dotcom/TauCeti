module

public import TauCeti.Analysis.Sobolev.W1p.Complex

/-! Use test. -/

public section

open MeasureTheory TauCeti WithLp TopologicalSpace

#check @ComplexW12.gradient
#check @ComplexW12.reCLM_compLp_gradient
#check @ComplexW12.imCLM_compLp_gradient
#check @ComplexW12.norm_sq_eq_norm_value_sq_add_norm_gradient_sq

variable {ι : Type*} [Fintype ι] {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure]
  {Ω : Opens (EuclideanSpace ℝ ι)}

/-- The gradient is a contraction. -/
theorem use_norm_gradient_le (u : ComplexW12 μ Ω) : ‖ComplexW12.gradient u‖ ≤ ‖u‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [u.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- pointwise -/
theorem use_gradient_ae (u : ComplexW12 μ Ω) :
    ∀ᵐ x ∂μ.restrict Ω, ComplexW12.gradient u x =
      EuclideanSpace.ofRealCLM (W1p.gradient u.ofLp.re x) +
        Complex.I • EuclideanSpace.ofRealCLM (W1p.gradient u.ofLp.im x) := by
  rw [← ComplexW12.reCLM_compLp_gradient, ← ComplexW12.imCLM_compLp_gradient]
  filter_upwards [EuclideanSpace.reCLM.coeFn_compLp (ComplexW12.gradient u),
    EuclideanSpace.imCLM.coeFn_compLp (ComplexW12.gradient u)] with x h₁ h₂
  rw [h₁, h₂, EuclideanSpace.ofRealCLM_reCLM_add_I_smul]

/-- real functions -/
theorem use_real (v : W1p μ Ω 2) :
    EuclideanSpace.reCLM.compLp (ComplexW12.gradient (toLp 2 (Complexification.ofReal v))) =
      W1p.gradient v := by simp
