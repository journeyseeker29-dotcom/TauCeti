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

section Euclidean

variable {ι : Type*} [Fintype ι] {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure]
  {Ω : Opens (EuclideanSpace ℝ ι)}

namespace ComplexW12

/-- The `L²(Ω; ℂ^ι)` weak gradient `∇(u + i v) = ∇u + i ∇v` of a complex Sobolev function on an
open subset of `ℝ^ι`, as a continuous `ℂ`-linear map. -/
def gradient : ComplexW12 μ Ω →L[ℂ] Lp (EuclideanSpace ℂ ι) 2 (μ.restrict Ω) :=
  (Lp.complexificationEuclideanEquiv
      (μ.restrict Ω)).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (W1p.gradient (mu := μ) (Omega := Ω) (p := 2)).complexifyL2

/-- Defining equation for `ComplexW12.gradient`: in `L²(Ω; ℂ^ι)`, the weak gradient of `u` is
`∇(Re u) + i ∇(Im u)`. -/
theorem gradient_def (u : ComplexW12 μ Ω) :
    gradient u = EuclideanSpace.ofRealCLM.compLp (W1p.gradient u.ofLp.re) +
      Complex.I • EuclideanSpace.ofRealCLM.compLp (W1p.gradient u.ofLp.im) := by
  rw [gradient, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, Lp.complexificationEuclideanEquiv_apply]
  simp only [ContinuousLinearMap.ofLp_complexifyL2_apply, ContinuousLinearMap.complexify_apply]

/-- The real part of `ComplexW12.gradient u` in `L²(Ω; ℝ^ι)` is `W1p.gradient u.ofLp.re`. -/
@[simp]
theorem reCLM_compLp_gradient (u : ComplexW12 μ Ω) :
    EuclideanSpace.reCLM.compLp (gradient u) = W1p.gradient u.ofLp.re := by
  simpa only [gradient_def, Lp.complexificationEuclideanEquiv_apply] using
    Lp.reCLM_compLp_complexificationEuclideanEquiv
      (WithLp.toLp 2 ⟨W1p.gradient u.ofLp.re, W1p.gradient u.ofLp.im⟩)

/-- The imaginary part of `ComplexW12.gradient u` in `L²(Ω; ℝ^ι)` is `W1p.gradient u.ofLp.im`. -/
@[simp]
theorem imCLM_compLp_gradient (u : ComplexW12 μ Ω) :
    EuclideanSpace.imCLM.compLp (gradient u) = W1p.gradient u.ofLp.im := by
  simpa only [gradient_def, Lp.complexificationEuclideanEquiv_apply] using
    Lp.imCLM_compLp_complexificationEuclideanEquiv
      (WithLp.toLp 2 ⟨W1p.gradient u.ofLp.re, W1p.gradient u.ofLp.im⟩)

/-- Pointwise a.e. formula for `ComplexW12.gradient`. -/
theorem gradient_apply_ae (u : ComplexW12 μ Ω) :
    ∀ᵐ x ∂μ.restrict Ω,
      gradient u x = EuclideanSpace.ofRealCLM (W1p.gradient u.ofLp.re x) +
        Complex.I • EuclideanSpace.ofRealCLM (W1p.gradient u.ofLp.im x) := by
  filter_upwards [Lp.coeFn_complexificationEuclideanEquiv
    (WithLp.toLp 2 ⟨W1p.gradient u.ofLp.re, W1p.gradient u.ofLp.im⟩)] with x hx
  simpa only [gradient_def, Lp.complexificationEuclideanEquiv_apply] using hx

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

end ComplexW12

end Euclidean

end TauCeti
