/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Carleson.Embedding
public import TauCeti.MeasureTheory.Measure.Carleson.Poisson
public import TauCeti.Analysis.PDE.PoissonIntegral.Nontangential
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The Poisson test for Carleson measures on `ℝⁿ`

For `ν` on `ℝⁿ × ℝ` supported on `{q | 0 < q.2}` and `1 < p < ∞`, `ν` is a Carleson measure
for Lebesgue measure if and only if the Poisson integral of `f` is bounded from `Lᵖ(ℝⁿ)` to
`Lᵖ(ν)`. The necessary direction combines Carleson's embedding, the bound of the Poisson
integral by the maximal function on cones, and the strong-type maximal inequality.
-/

public section

open MeasureTheory Metric Set TauCeti TauCeti.Carleson
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

variable {n : ℕ}

private theorem isDoubling_volume_euclideanSpace :
    IsDoubling (volume : Measure (EuclideanSpace ℝ (Fin n))) (2 ^ n) := by
  rw [isDoubling_iff]
  intro x r
  rw [volume.addHaar_ball_two_mul, finrank_euclideanSpace_fin]
  gcongr
  simp

private theorem aestronglyMeasurable_integral_euclideanPoissonKernel_mul
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (fun q : EuclideanSpace ℝ (Fin n) × ℝ =>
      ∫ z, euclideanPoissonKernel q.2 (q.1 - z) * f z) volume := by
  have hk : Measurable fun qz : (EuclideanSpace ℝ (Fin n) × ℝ) × EuclideanSpace ℝ (Fin n) =>
      euclideanPoissonKernel qz.1.2 (qz.1.1 - qz.2) := by
    simp only [euclideanPoissonKernel_def]
    fun_prop
  have hfm : AEStronglyMeasurable
      (fun qz : (EuclideanSpace ℝ (Fin n) × ℝ) × EuclideanSpace ℝ (Fin n) => f qz.2)
      ((volume : Measure (EuclideanSpace ℝ (Fin n) × ℝ)).prod volume) :=
    hf.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  exact (hk.aestronglyMeasurable.mul hfm).integral_prod_right'

/-- **The Poisson test, necessity.** Let `ν` be a measure on `ℝⁿ × ℝ` supported on
`{q | 0 < q.2}`,
let `1 < p < ∞` and let `f ∈ Lᵖ(ℝⁿ)` be real-valued. Then
`∫⁻ |∫ P_t(y - z) f(z) dz|ᵖ dν(y, t)` is at most
`2²ⁿ 2^{(n+1)p} C(n, p)ᵖ ‖ν‖_C ∫⁻ |f|ᵖ`, where
`C(n, p)` is the constant of the strong-type maximal inequality. -/
theorem lintegral_enorm_integral_euclideanPoissonKernel_mul_rpow_le
    {ν : Measure (EuclideanSpace ℝ (Fin n) × ℝ)} (hν : ν {q | q.2 ≤ 0} = 0) {p : ℝ}
    (hp : 1 < p) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemLp f (ENNReal.ofReal p) volume) :
    ∫⁻ q, ‖∫ z, euclideanPoissonKernel q.2 (q.1 - z) * f z‖ₑ ^ p ∂ν ≤
      ((2 : ℝ≥0∞) ^ n) ^ 2 * (2 : ℝ≥0∞) ^ ((n + 1) * p) *
        maximalFunctionConst n p ^ p * ν.carlesonNorm volume * ∫⁻ z, ‖f z‖ₑ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  set F : EuclideanSpace ℝ (Fin n) × ℝ → ℝ :=
    fun q => ∫ z, euclideanPoissonKernel q.2 (q.1 - z) * f z
  have hFm : AEMeasurable (fun q => ‖F q‖ₑ) ν :=
    (aestronglyMeasurable_integral_euclideanPoissonKernel_mul hf.aestronglyMeasurable).enorm
      |>.mono_measure le_top |>.aemeasurable
  have hcar := IsDoubling.lintegral_enorm_rpow_le_carlesonNorm_mul_lintegral_iSup_coneAt_rpow
    (E := ℝ) isDoubling_volume_euclideanSpace hν hFm hp0.le
  have hN : ∫⁻ x, (⨆ q ∈ coneAt 1 x, ‖F q‖ₑ) ^ p ≤
      (2 : ℝ≥0∞) ^ ((n + 1) * p) * ∫⁻ x, maximalFunction volume f x ^ p := by
    rw [← lintegral_const_mul' _ _ (by finiteness)]
    refine lintegral_mono fun x => ?_
    have h := iSup_coneAt_eNorm_integral_euclideanPoissonKernel_smul_le_mul_maximalFunction
      f (α := 1) zero_le_one x
    simp only [smul_eq_mul] at h
    calc (⨆ q ∈ coneAt 1 x, ‖F q‖ₑ) ^ p
        ≤ ((1 + 1 : ℝ≥0∞) ^ (n + 1) * maximalFunction volume f x) ^ p := by
          gcongr
          simpa using h
      _ = (2 : ℝ≥0∞) ^ ((n + 1) * p) * maximalFunction volume f x ^ p := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_natCast,
            ← ENNReal.rpow_mul]
          norm_num
  have hpE : 1 < ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff hp0).2 hp
  have hmax := eLpNorm_maximalFunction_le (F := ℝ) (volume : Measure (EuclideanSpace ℝ (Fin n)))
    hf.aestronglyMeasurable.enorm hpE ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp0.le, finrank_euclideanSpace_fin] at hmax
  have hMp : ∫⁻ x, maximalFunction volume f x ^ p ≤
      maximalFunctionConst n p ^ p * ∫⁻ z, ‖f z‖ₑ ^ p := by
    have h1 := ENNReal.rpow_le_rpow hmax hp0.le
    rw [eLpNorm_eq_eLpNorm' (by positivity) ENNReal.ofReal_ne_top
        (measurable_maximalFunction volume f).aestronglyMeasurable,
      eLpNorm_eq_eLpNorm' (by positivity) ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le] at h1
    simp only [eLpNorm'_eq_lintegral_eNorm] at h1
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le] at h1
    have hpow : ∀ a : ℝ≥0∞, (a ^ p⁻¹) ^ p = a := fun a => by
      rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one]
    rw [hpow, hpow] at h1
    simpa only [eLpNorm_enorm] using h1
  calc ∫⁻ q, ‖∫ z, euclideanPoissonKernel q.2 (q.1 - z) * f z‖ₑ ^ p ∂ν
      ≤ ((2 ^ n : ℝ≥0) : ℝ≥0∞) ^ 2 * ν.carlesonNorm volume *
          ∫⁻ x, (⨆ q ∈ coneAt 1 x, ‖F q‖ₑ) ^ p := hcar
    _ ≤ ((2 : ℝ≥0∞) ^ n) ^ 2 * ν.carlesonNorm volume *
          ((2 : ℝ≥0∞) ^ ((n + 1) * p) *
            (maximalFunctionConst n p ^ p * ∫⁻ z, ‖f z‖ₑ ^ p)) := by
        push_cast
        gcongr
        exact hN.trans (by gcongr)
    _ = ((2 : ℝ≥0∞) ^ n) ^ 2 * (2 : ℝ≥0∞) ^ ((n + 1) * p) *
          maximalFunctionConst n p ^ p * ν.carlesonNorm volume *
            ∫⁻ z, ‖f z‖ₑ ^ p := by ring


/-- **The Poisson test for Carleson measures.** Let `ν` be a measure on `ℝⁿ × ℝ` supported
on
`{q | 0 < q.2}` and let `1 < p < ∞`. Then `ν` is a Carleson measure with respect to Lebesgue
measure if and only if there is `C < ∞` such that
`∫⁻ |∫ P_t(y - z) f(z) dz|ᵖ dν ≤ C ∫⁻ |f|ᵖ` for
every real-valued `f ∈ Lᵖ(ℝⁿ)`. -/
theorem isCarlesonMeasure_iff_forall_memLp_lintegral_euclideanPoissonKernel_le
    {ν : Measure (EuclideanSpace ℝ (Fin n) × ℝ)} (hν : ν {q | q.2 ≤ 0} = 0) {p : ℝ}
    (hp : 1 < p) :
    ν.IsCarlesonMeasure volume ↔
      ∃ C : ℝ≥0∞, C ≠ ∞ ∧
        ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, MemLp f (ENNReal.ofReal p) volume →
        ∫⁻ q, ‖∫ z, euclideanPoissonKernel q.2 (q.1 - z) * f z‖ₑ ^ p ∂ν ≤
          C * ∫⁻ z, ‖f z‖ₑ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  constructor
  · intro hcar
    refine ⟨((2 : ℝ≥0∞) ^ n) ^ 2 * (2 : ℝ≥0∞) ^ ((n + 1) * p) *
      maximalFunctionConst n p ^ p * ν.carlesonNorm volume, ?_, fun f hf => ?_⟩
    · rw [isCarlesonMeasure_iff] at hcar
      refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by finiteness) ?_)
        (ENNReal.rpow_ne_top_of_nonneg hp0.le (maximalFunctionConst_ne_top n p))) hcar.ne
    · exact lintegral_enorm_integral_euclideanPoissonKernel_mul_rpow_le hν hp hf
  · rintro ⟨C, hC, h⟩
    exact isCarlesonMeasure_of_forall_memLp_lintegral_euclideanPoissonKernel_le
      (p := p.toNNReal) (by simpa using hp0.ne') hC fun f hf => by
        simpa only [Real.coe_toNNReal p hp0.le] using h f hf

end MeasureTheory.Measure
