/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Euclidean.Complex
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.MeasureTheory.Function.Lp.Complexification
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.Complexify

/-!
# Complex-valued Sobolev space `W^{1,2}(Ω)`

For a real inner product space `E` with an additive Haar measure `μ` and an open subset `Ω ⊆ E`,
the complex-valued Sobolev space `W^{1,2}(Ω; ℂ)` (`TauCeti.ComplexW12 μ Ω`) is the `L²`
complexification `WithLp 2 (Complexification (W1p μ Ω 2))` of the real Sobolev space
`W1p μ Ω 2`.

It inherits a complex inner product space structure from `W1p μ Ω 2` (a Hilbert space when `E` is
complete) together with the `WithLp` / `Complexification` API for real and imaginary parts
(`u.ofLp.re`, `u.ofLp.im`) and squared norms (`WithLp.complexification_norm_sq_eq`), and
`TauCeti.ComplexW12.value` is a continuous `ℂ`-linear map into `L²(Ω; ℂ)`. When `E` is
finite-dimensional with its Borel σ-algebra, this value map is injective with dense range.

On a Euclidean space `ℝ^ι` the weak gradient `∇(u + i v) = ∇u + i ∇v` is likewise a continuous
`ℂ`-linear map `TauCeti.ComplexW12.gradient` into `L²(Ω; ℂ^ι)`, and
`‖u‖² = ‖value u‖² + ‖gradient u‖²`.

## Main declarations

* `TauCeti.ComplexW12`: the complex Sobolev space `W^{1,2}(Ω; ℂ)`.
* `TauCeti.ComplexW12.value`: the continuous `ℂ`-linear value map
  `ComplexW12 μ Ω →L[ℂ] Lp ℂ 2 (μ.restrict Ω)`, with defining equation (`ComplexW12.value_def`),
  exact real/imaginary parts
  (`ComplexW12.reCLM_compLp_value`, `ComplexW12.imCLM_compLp_value`), pointwise a.e. formula
  (`ComplexW12.value_apply_ae`), squared-norm splitting (`ComplexW12.norm_value_sq`),
  injectivity (`ComplexW12.value_injective`), and dense range (`ComplexW12.denseRange_value`).
* `TauCeti.ComplexW12.gradient`: the continuous `ℂ`-linear weak gradient
  `ComplexW12 μ Ω →L[ℂ] Lp (EuclideanSpace ℂ ι) 2 (μ.restrict Ω)`, with its formula in `L²`
  (`ComplexW12.gradient_def`), exact real/imaginary parts
  (`ComplexW12.reCLM_compLp_gradient`, `ComplexW12.imCLM_compLp_gradient`), pointwise a.e. formula
  (`ComplexW12.gradient_apply_ae`), and squared-norm splitting (`ComplexW12.norm_gradient_sq`).
* `TauCeti.ComplexW12.norm_sq_eq_norm_value_sq_add_norm_gradient_sq`: the squared `W^{1,2}` norm is
  the sum of the squared `L²` norms of the value and of the weak gradient.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace

namespace TauCeti

section General

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [OpensMeasurableSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}

/-- The complex-valued first-order `L²` Sobolev space `W^{1,2}(Ω; ℂ)`, defined as the
`L²` complexification of the real Sobolev space `W1p μ Ω 2`. -/
abbrev ComplexW12 (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Opens E) : Type _ :=
  WithLp 2 (Complexification (W1p μ Ω 2))

namespace ComplexW12

/-- The `L²(Ω; ℂ)` value component of a complex Sobolev function, as a continuous `ℂ`-linear map. -/
def value : ComplexW12 μ Ω →L[ℂ] Lp ℂ 2 (μ.restrict Ω) :=
  (Lp.complexificationEquiv 2 (μ.restrict Ω)).toContinuousLinearMap.comp
    (W1p.value (mu := μ) (Omega := Ω) (p := 2)).complexifyL2

/-- Defining equation for `ComplexW12.value`. -/
theorem value_def (u : ComplexW12 μ Ω) :
    value u = Lp.complexificationEquiv 2 (μ.restrict Ω) ((W1p.value (p := 2)).complexifyL2 u) :=
  (rfl)

/-- The real part of `ComplexW12.value u` in `L²(Ω; ℝ)` is `W1p.value u.ofLp.re`. -/
@[simp]
theorem reCLM_compLp_value (u : ComplexW12 μ Ω) :
    (RCLike.reCLM (K := ℂ)).compLp (value u) = W1p.value u.ofLp.re := by
  simp only [value_def, Lp.reCLM_compLp_complexificationEquiv,
    ContinuousLinearMap.ofLp_complexifyL2_apply, ContinuousLinearMap.complexify_apply]

/-- The imaginary part of `ComplexW12.value u` in `L²(Ω; ℝ)` is `W1p.value u.ofLp.im`. -/
@[simp]
theorem imCLM_compLp_value (u : ComplexW12 μ Ω) :
    (RCLike.imCLM (K := ℂ)).compLp (value u) = W1p.value u.ofLp.im := by
  simp only [value_def, Lp.imCLM_compLp_complexificationEquiv,
    ContinuousLinearMap.ofLp_complexifyL2_apply, ContinuousLinearMap.complexify_apply]

/-- Pointwise a.e. formula for `ComplexW12.value`. -/
theorem value_apply_ae (u : ComplexW12 μ Ω) :
    ∀ᵐ x ∂μ.restrict Ω,
      value u x = (W1p.value u.ofLp.re x : ℂ) + Complex.I * (W1p.value u.ofLp.im x : ℂ) := by
  filter_upwards [Lp.coeFn_complexificationEquiv
    ((W1p.value (mu := μ) (Omega := Ω) (p := 2)).complexifyL2 u)] with x hx
  simpa only [value_def, ContinuousLinearMap.ofLp_complexifyL2_apply,
    ContinuousLinearMap.complexify_apply] using hx

/-- Squared `L²` norm of `ComplexW12.value u`. -/
theorem norm_value_sq (u : ComplexW12 μ Ω) :
    ‖value u‖ ^ 2 = ‖W1p.value u.ofLp.re‖ ^ 2 + ‖W1p.value u.ofLp.im‖ ^ 2 := by
  simp only [value_def, Lp.norm_complexificationEquiv_two, WithLp.complexification_norm_sq_eq,
    ContinuousLinearMap.ofLp_complexifyL2_apply, ContinuousLinearMap.complexify_apply]

section FiniteDimensional

variable [FiniteDimensional ℝ E] [BorelSpace E]

/-- `ComplexW12.value` is injective: a complex Sobolev function is determined by its `L²` value. -/
theorem value_injective : Function.Injective (value (μ := μ) (Ω := Ω)) :=
  (Lp.complexificationEquiv 2 (μ.restrict Ω)).injective.comp
    (ContinuousLinearMap.injective_complexifyL2_iff.2 W1p.value_injective)

/-- `ComplexW12.value` has dense range in `L²(Ω; ℂ)`. -/
theorem denseRange_value : DenseRange (value (μ := μ) (Ω := Ω)) := by
  refine (Lp.complexificationEquiv 2 (μ.restrict Ω)).surjective.denseRange.comp
    (ContinuousLinearMap.denseRange_complexifyL2_iff.2 ?_)
    (Lp.complexificationEquiv 2 (μ.restrict Ω)).continuous
  exact (W1p0.denseRange_valueL_two (mu := μ) (Omega := Ω)).mono <| by
    rintro _ ⟨u, rfl⟩
    exact ⟨u.val, (W1p0.valueL_apply u).symm⟩

end FiniteDimensional

end ComplexW12

end General

namespace ComplexW12

/-- The `ℂ`-linear extension of a real-linear map `g` to the `L²` complexification sends `x + i y`
to `g x + i g y`. -/
private theorem lift_comp_linearEquiv_apply {X Q : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommMonoid Q] [Module ℝ Q] [Module ℂ Q] [IsScalarTower ℝ ℂ Q] (g : X →ₗ[ℝ] Q)
    (z : WithLp 2 (Complexification X)) :
    ((Complexification.isBaseChange X).lift g ∘ₗ
      (WithLp.linearEquiv 2 ℂ (Complexification X)).toLinearMap) z =
      g z.ofLp.re + Complex.I • g z.ofLp.im := by
  have h (x : X) : (Complexification.isBaseChange X).lift g (Complexification.ofReal x) = g x := by
    simpa only [Complexification.ofRealLm_apply] using
      (Complexification.isBaseChange X).lift_eq g x
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, WithLp.coe_linearEquiv]
  conv_lhs => rw [← Complexification.re_add_I_smul_im z.ofLp]
  rw [map_add, map_smul, h, h]

section Euclidean

variable {ι : Type*} [Fintype ι] {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure]
  {Ω : Opens (EuclideanSpace ℝ ι)}

/-- The `L²(Ω; ℂ^ι)` weak gradient `∇(u + i v) = ∇u + i ∇v` of a complex Sobolev function on an
open subset of `ℝ^ι`, as a continuous `ℂ`-linear map. It is the complexified real gradient
followed by the isometric `ℂ`-linear extension of the inclusion `L²(Ω; ℝ^ι) → L²(Ω; ℂ^ι)`. -/
def gradient : ComplexW12 μ Ω →L[ℂ] Lp (EuclideanSpace ℂ ι) 2 (μ.restrict Ω) :=
  (LinearIsometry.toContinuousLinearMap
    { toLinearMap := (Complexification.isBaseChange (Lp (EuclideanSpace ℝ ι) 2 (μ.restrict Ω))).lift
          (EuclideanSpace.ofRealCLM.compLpₗ 2 (μ.restrict Ω)) ∘ₗ
        (WithLp.linearEquiv 2 ℂ _).toLinearMap
      norm_map' z := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), lift_comp_linearEquiv_apply]
        simp only [ContinuousLinearMap.compLpₗ_apply, WithLp.complexification_norm_sq_eq,
          ContinuousLinearMap.norm_ofRealCLM_compLp_add_I_smul_sq] }).comp
    (W1p.gradient (mu := μ) (Omega := Ω) (p := 2)).complexifyL2

/-- Defining equation for `ComplexW12.gradient`: in `L²(Ω; ℂ^ι)`, the weak gradient of `u` is
`∇(Re u) + i ∇(Im u)`. -/
theorem gradient_def (u : ComplexW12 μ Ω) :
    gradient u = EuclideanSpace.ofRealCLM.compLp (W1p.gradient u.ofLp.re) +
      Complex.I • EuclideanSpace.ofRealCLM.compLp (W1p.gradient u.ofLp.im) := by
  rw [gradient, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometry.coe_mk, lift_comp_linearEquiv_apply]
  -- Read off the real and imaginary parts of the complexified real gradient.
  simp only [ContinuousLinearMap.compLpₗ_apply, ContinuousLinearMap.ofLp_complexifyL2_apply,
    ContinuousLinearMap.complexify_apply]

/-- The real part of `ComplexW12.gradient u` in `L²(Ω; ℝ^ι)` is `W1p.gradient u.ofLp.re`. -/
@[simp]
theorem reCLM_compLp_gradient (u : ComplexW12 μ Ω) :
    EuclideanSpace.reCLM.compLp (gradient u) = W1p.gradient u.ofLp.re := by
  rw [← ContinuousLinearMap.compLpL_apply, gradient_def, map_add,
    ContinuousLinearMap.reCLM_compLpL_smul]
  -- `Re (f + i g) = f`, since `f` and `g` are real.
  simp

/-- The imaginary part of `ComplexW12.gradient u` in `L²(Ω; ℝ^ι)` is `W1p.gradient u.ofLp.im`. -/
@[simp]
theorem imCLM_compLp_gradient (u : ComplexW12 μ Ω) :
    EuclideanSpace.imCLM.compLp (gradient u) = W1p.gradient u.ofLp.im := by
  rw [← ContinuousLinearMap.compLpL_apply, gradient_def, map_add,
    ContinuousLinearMap.imCLM_compLpL_smul]
  -- `Im (f + i g) = g`, since `f` and `g` are real.
  simp

/-- Pointwise a.e. formula for `ComplexW12.gradient`. -/
theorem gradient_apply_ae (u : ComplexW12 μ Ω) :
    ∀ᵐ x ∂μ.restrict Ω,
      gradient u x = EuclideanSpace.ofRealCLM (W1p.gradient u.ofLp.re x) +
        Complex.I • EuclideanSpace.ofRealCLM (W1p.gradient u.ofLp.im x) := by
  rw [gradient_def]
  filter_upwards [Lp.coeFn_add (EuclideanSpace.ofRealCLM.compLp (W1p.gradient u.ofLp.re))
      (Complex.I • EuclideanSpace.ofRealCLM.compLp (W1p.gradient u.ofLp.im)),
    Lp.coeFn_smul Complex.I (EuclideanSpace.ofRealCLM.compLp (W1p.gradient u.ofLp.im)),
    EuclideanSpace.ofRealCLM.coeFn_compLp (W1p.gradient u.ofLp.re),
    EuclideanSpace.ofRealCLM.coeFn_compLp (W1p.gradient u.ofLp.im)] with x hadd hsmul hre him
  -- The class of a sum or multiple is a.e. the pointwise one.
  rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply]
  rw [hre, him]

/-- Squared `L²` norm of `ComplexW12.gradient u`. -/
theorem norm_gradient_sq (u : ComplexW12 μ Ω) :
    ‖gradient u‖ ^ 2 = ‖W1p.gradient u.ofLp.re‖ ^ 2 + ‖W1p.gradient u.ofLp.im‖ ^ 2 := by
  rw [gradient_def, ContinuousLinearMap.norm_ofRealCLM_compLp_add_I_smul_sq]

/-- The squared `W^{1,2}` norm of a complex Sobolev function is the sum of the squared `L²` norms
of its value and of its weak gradient. -/
theorem norm_sq_eq_norm_value_sq_add_norm_gradient_sq (u : ComplexW12 μ Ω) :
    ‖u‖ ^ 2 = ‖value u‖ ^ 2 + ‖gradient u‖ ^ 2 := by
  rw [WithLp.complexification_norm_sq_eq, norm_value_sq, norm_gradient_sq,
    W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u.ofLp.re,
    W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u.ofLp.im]
  ring

end Euclidean

end ComplexW12

end TauCeti
