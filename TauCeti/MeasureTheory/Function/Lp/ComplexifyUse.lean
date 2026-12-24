module

public import TauCeti.MeasureTheory.Function.Lp.Complexify
import TauCeti.MeasureTheory.Integral.RieszThorin.RealEuclidean

/-! Use test. -/

public section

open MeasureTheory TauCeti WithLp

#check @Lp.complexificationEuclideanEquiv
#check @Lp.complexificationEuclideanEquiv_apply
#check @Lp.complexificationEuclideanEquiv_symm_apply
#check @ContinuousLinearMap.complexifyLp_complexificationEuclideanEquiv

variable {α β ι κ : Type*} {_ : MeasurableSpace α} {_ : MeasurableSpace β} {μ : Measure α}
  {ν : Measure β} [Fintype ι] [Fintype κ]

/-- parts -/
theorem use_re (z : WithLp 2 (Complexification (Lp (EuclideanSpace ℝ ι) 2 μ))) :
    EuclideanSpace.reCLM.compLp (Lp.complexificationEuclideanEquiv μ z) = z.ofLp.re := by
  simpa only [Lp.complexificationEuclideanEquiv_symm_apply] using
    congrArg (fun w ↦ w.ofLp.re) ((Lp.complexificationEuclideanEquiv μ).symm_apply_apply z)

/-- pointwise -/
theorem use_coeFn (z : WithLp 2 (Complexification (Lp (EuclideanSpace ℝ ι) 2 μ))) :
    Lp.complexificationEuclideanEquiv μ z =ᵐ[μ] fun x ↦ EuclideanSpace.ofRealCLM (z.ofLp.re x) +
      Complex.I • EuclideanSpace.ofRealCLM (z.ofLp.im x) := by
  rw [Lp.complexificationEuclideanEquiv_apply]
  filter_upwards [Lp.coeFn_add (EuclideanSpace.ofRealCLM.compLp z.ofLp.re)
      (Complex.I • EuclideanSpace.ofRealCLM.compLp z.ofLp.im),
    Lp.coeFn_smul Complex.I (EuclideanSpace.ofRealCLM.compLp z.ofLp.im),
    EuclideanSpace.ofRealCLM.coeFn_compLp z.ofLp.re,
    EuclideanSpace.ofRealCLM.coeFn_compLp z.ofLp.im] with x h₁ h₂ h₃ h₄
  rw [h₁, Pi.add_apply, h₂, Pi.smul_apply, h₃, h₄]

/-- pythagoras -/
theorem use_norm (F : Lp (EuclideanSpace ℂ ι) 2 μ) :
    ‖F‖ ^ 2 = ‖EuclideanSpace.reCLM.compLp F‖ ^ 2 + ‖EuclideanSpace.imCLM.compLp F‖ ^ 2 := by
  rw [← (Lp.complexificationEuclideanEquiv μ).symm.norm_map,
    Lp.complexificationEuclideanEquiv_symm_apply, complexification_norm_sq_eq]

/-- Exact operator norm on `L²`. -/
theorem use_opNorm (S : Lp (EuclideanSpace ℝ ι) 2 μ →L[ℝ] Lp (EuclideanSpace ℝ κ) 2 ν) :
    ‖S.complexifyLp‖ = ‖S‖ := by
  refine le_antisymm (S.complexifyLp.opNorm_le_bound (norm_nonneg _)
    S.norm_complexifyLp_apply_le_of_two) (S.opNorm_le_bound (norm_nonneg _) fun f ↦ ?_)
  simpa using S.complexifyLp.le_opNorm (EuclideanSpace.ofRealCLM.compLp f)
