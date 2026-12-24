/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.MaximalFunction.Smooth
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Convolution.Convergence
import TauCeti.MeasureTheory.Integral.Dilation

/-!
# Lower semicontinuity of the smooth maximal function

For an additive Haar measure on a finite-dimensional real space and an essentially bounded kernel
`φ`, this file proves that the smooth maximal function `M_φ f` of `TauCeti.smoothMaximalFunction` is
lower semicontinuous in the point and in `f`. For integrable `f` the function `x ↦ M_φ f x` is lower
semicontinuous, hence Borel measurable. If `f i → g` in `L¹`, then `M_φ g ≤ liminf M_φ (f i)`
pointwise, and by Fatou's lemma also for the integrals. The last statement is the lower
semicontinuity of `f ↦ ‖M_φ f‖₁` under `L¹` convergence.

## Main results

For an essentially bounded kernel `φ` and an additive Haar measure on a finite-dimensional real
space:

* `MeasureTheory.MemLp.lowerSemicontinuous_smoothMaximalFunction`: `M_φ f` is lower semicontinuous
  if `f` is integrable.
* `MeasureTheory.MemLp.smoothMaximalFunction_le_liminf`: `M_φ g x ≤ liminf M_φ (f i) x` for every
  `x`, if `∫⁻ ‖f i - g‖ₑ → 0` and `g` and eventually all `f i` are a.e. strongly measurable.
* `MeasureTheory.MemLp.lintegral_smoothMaximalFunction_le_liminf`:
  `∫⁻ M_φ g ≤ liminf ∫⁻ M_φ (f i)`, if moreover `g` is integrable.

## References

* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton University Press, 1993, Chapter III.
-/

public section

open MeasureTheory Module Filter ContinuousLinearMap
open scoped ENNReal Convolution Topology

namespace TauCeti

variable {E 𝕜 F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NontriviallyNormedField 𝕜] [NormedSpace ℝ 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedSpace ℝ F] {φ : E → 𝕜} {l : Filter ι}

/-- If `f i → g` in `L¹`, then at every scale `t` the convolutions with the dilate of an
essentially bounded `φ` converge uniformly. -/
private theorem tendstoUniformly_convolution_dilation (hφ : MemLp φ ∞ μ) {f : ι → E → F} {g : E → F}
    (hf : ∀ᶠ i in l, AEStronglyMeasurable (f i) μ) (hg : AEStronglyMeasurable g μ)
    (hfg : Tendsto (fun i ↦ ∫⁻ y, ‖f i y - g y‖ₑ ∂μ) l (𝓝 0)) (t : ℝ) :
    TendstoUniformly
      (fun i ↦ (fun y ↦ (t ^ finrank ℝ E)⁻¹ • φ (t⁻¹ • y)) ⋆[lsmul 𝕜 𝕜, μ] f i)
      ((fun y ↦ (t ^ finrank ℝ E)⁻¹ • φ (t⁻¹ • y)) ⋆[lsmul 𝕜 𝕜, μ] g) l :=
  tendstoUniformly_convolution_right_of_tendsto_lintegral _
    (hφ.aestronglyMeasurable.inv_pow_finrank_smul_comp_inv_smul t)
    (ae_norm_inv_pow_finrank_smul_comp_inv_smul_le (ae_le_lpNorm_exponent_top hφ) t) hf hg hfg

/-- For an additive Haar measure on a finite-dimensional real space, an essentially bounded kernel
`φ` (`φ ∈ L^∞`) and an integrable `f`, the smooth maximal function `M_φ f` is lower
semicontinuous. -/
theorem _root_.MeasureTheory.MemLp.lowerSemicontinuous_smoothMaximalFunction
    (hφ : MemLp φ ∞ μ) {f : E → F} (hf : Integrable f μ) :
    LowerSemicontinuous (smoothMaximalFunction μ φ f) := by
  -- Approximate `f` in `L¹` by continuous functions `u n` with compact support.
  choose u hu hle hcont hint using fun n : ℕ ↦
    hf.exists_hasCompactSupport_lintegral_sub_le (ε := (n : ℝ≥0∞)⁻¹) (by simp)
  have hlim : Tendsto (fun n ↦ ∫⁻ y, ‖u n y - f y‖ₑ ∂μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ENNReal.tendsto_inv_nat_nhds_zero (fun _ ↦ zero_le)
      fun n ↦ (lintegral_congr fun _ ↦ eNorm_sub_rev _ _).trans_le (hle n)
  rw [funext (smoothMaximalFunction_def μ φ f)]
  refine lowerSemicontinuous_biSup fun t _ ↦ Continuous.lowerSemicontinuous ?_
  have hloc : LocallyIntegrable (fun y ↦ (t ^ finrank ℝ E)⁻¹ • φ (t⁻¹ • y)) μ :=
    (memLp_top_of_bound (hφ.aestronglyMeasurable.inv_pow_finrank_smul_comp_inv_smul t) _
      (ae_norm_inv_pow_finrank_smul_comp_inv_smul_le
        (ae_le_lpNorm_exponent_top hφ) t)).locallyIntegrable le_top
  exact ((tendstoUniformly_convolution_dilation hφ
    (.of_forall fun n ↦ (hint n).aestronglyMeasurable) hf.aestronglyMeasurable hlim t).continuous
      (.of_forall fun n ↦ (hu n).continuous_convolution_right _ hloc (hcont n))).eNorm

/-- **Pointwise lower semicontinuity of the smooth maximal function.** Let `φ` be essentially
bounded for an additive Haar measure on a finite-dimensional real space. If `∫⁻ ‖f i - g‖ₑ → 0`,
where `g` and eventually all `f i` are a.e. strongly measurable, then
`M_φ g x ≤ liminf M_φ (f i) x` for every `x`. -/
theorem _root_.MeasureTheory.MemLp.smoothMaximalFunction_le_liminf
    (hφ : MemLp φ ∞ μ) {f : ι → E → F} {g : E → F}
    (hf : ∀ᶠ i in l, AEStronglyMeasurable (f i) μ) (hg : AEStronglyMeasurable g μ)
    (hfg : Tendsto (fun i ↦ ∫⁻ y, ‖f i y - g y‖ₑ ∂μ) l (𝓝 0)) (x : E) :
    smoothMaximalFunction μ φ g x ≤ liminf (fun i ↦ smoothMaximalFunction μ φ (f i) x) l := by
  refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
  obtain ⟨t, ht, hat⟩ := lt_smoothMaximalFunction_iff.1 ha
  have h := ((tendstoUniformly_convolution_dilation hφ hf hg hfg t).tendsto_at x).eNorm
  exact le_liminf_of_le (by isBoundedDefault) ((h.eventually (lt_mem_nhds hat)).mono fun i hi ↦
    hi.le.trans (eNorm_convolution_le_smoothMaximalFunction μ φ (f i) x ht))

/-- **Fatou's lemma for the smooth maximal function.** Let `φ` be essentially bounded for an
additive Haar measure on a finite-dimensional real space. If `∫⁻ ‖f i - g‖ₑ → 0` along any filter,
where `g` is integrable and eventually all `f i` are a.e. strongly measurable, then
`∫⁻ M_φ g ≤ liminf ∫⁻ M_φ (f i)`. -/
theorem _root_.MeasureTheory.MemLp.lintegral_smoothMaximalFunction_le_liminf
    (hφ : MemLp φ ∞ μ) {f : ι → E → F} {g : E → F}
    (hf : ∀ᶠ i in l, AEStronglyMeasurable (f i) μ) (hg : Integrable g μ)
    (hfg : Tendsto (fun i ↦ ∫⁻ y, ‖f i y - g y‖ₑ ∂μ) l (𝓝 0)) :
    ∫⁻ x, smoothMaximalFunction μ φ g x ∂μ ≤
      liminf (fun i ↦ ∫⁻ x, smoothMaximalFunction μ φ (f i) x ∂μ) l := by
  classical
  -- Fatou's lemma needs a countably generated filter: `l'` is the largest one with `hf` and `hfg`.
  let l' : Filter ι := comap (fun i ↦ ∫⁻ y, ‖f i y - g y‖ₑ ∂μ) (𝓝 0) ⊓
    𝓟 {i | AEStronglyMeasurable (f i) μ}
  have hl : l ≤ l' := le_inf hfg.le_comap (le_principal_iff.2 hf)
  refine le_trans ?_ (liminf_le_liminf_of_le hl)
  have hfg' : Tendsto (fun i ↦ ∫⁻ y, ‖f i y - g y‖ₑ ∂μ) l' (𝓝 0) :=
    tendsto_comap.mono_left inf_le_left
  -- Along `l'`, eventually `f i` is integrable; replace the other `f i` by `0`.
  have hint : ∀ᶠ i in l', Integrable (f i) μ := by
    filter_upwards [mem_inf_of_right (mem_principal_self _),
      hfg'.eventually (gt_mem_nhds ENNReal.zero_lt_top)] with i hi hlt
    have hsub : Integrable (fun y ↦ f i y - g y) μ :=
      ⟨hi.fun_sub hg.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.2 hlt⟩
    exact (hsub.add hg).congr (.of_forall fun y ↦ by simp)
  let v (i : ι) : E → F := if Integrable (f i) μ then f i else 0
  have hv (i : ι) : Integrable (v i) μ := by
    by_cases h : Integrable (f i) μ <;> simp [v, h]
  have hvf : ∀ᶠ i in l', v i = f i := hint.mono fun i hi ↦ by simp [v, hi]
  calc ∫⁻ x, smoothMaximalFunction μ φ g x ∂μ
      ≤ ∫⁻ x, liminf (fun i ↦ smoothMaximalFunction μ φ (v i) x) l' ∂μ :=
        lintegral_mono fun x ↦ hφ.smoothMaximalFunction_le_liminf
          (.of_forall fun i ↦ (hv i).aestronglyMeasurable) hg.aestronglyMeasurable
          (hfg'.congr' (hvf.mono fun i hi ↦ by simp only [hi])) x
    _ ≤ liminf (fun i ↦ ∫⁻ x, smoothMaximalFunction μ φ (v i) x ∂μ) l' :=
        lintegral_liminf_le fun i ↦
          (hφ.lowerSemicontinuous_smoothMaximalFunction (hv i)).measurable
    _ = liminf (fun i ↦ ∫⁻ x, smoothMaximalFunction μ φ (f i) x ∂μ) l' :=
        liminf_congr (hvf.mono fun i hi ↦ by simp only [hi])

end TauCeti
