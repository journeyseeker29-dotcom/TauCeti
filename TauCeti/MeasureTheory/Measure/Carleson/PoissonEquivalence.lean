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
# The Poisson characterisation of Carleson measures on `ℝⁿ`

For `ν` on `ℝⁿ × ℝ` supported on `{q | 0 < q.2}` and `1 < p < ∞`, `ν` is a Carleson measure
for Lebesgue measure if and only if the Poisson integral of `f` is bounded from `Lᵖ(ℝⁿ)` to
`Lᵖ(ν)`. The necessary direction combines Carleson's embedding, the bound of the Poisson
integral by the maximal function on cones, and the strong-type maximal inequality.

## Main results

In the namespace `MeasureTheory.Measure`:

* `lintegral_enorm_integral_euclideanPoissonKernel_mul_rpow_le`: the necessity bound,
  `∫⁻ |P_t * f|ᵖ dν ≤
  2²ⁿ 2^{(n+1)p} C(n, p) ‖ν‖_C ∫⁻ |f|ᵖ`.
* `isCarlesonMeasure_iff_forall_memLp_lintegral_euclideanPoissonKernel_le`: the equivalence.

## References

* L. Carleson, *Interpolations by bounded analytic functions and the corona problem*, Ann. of
  Math. (2) **76** (1962), 547–559.
* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton University Press, 1993, Chapter II, §2.2.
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

private theorem stronglyMeasurable_integral_euclideanPoissonKernel_mul
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : AEStronglyMeasurable f volume) :
    StronglyMeasurable fun q : EuclideanSpace ℝ (Fin n) × ℝ =>
      ∫ z, euclideanPoissonKernel q.2 (q.1 - z) * f z := by
  have hEq : (fun q : EuclideanSpace ℝ (Fin n) × ℝ =>
      ∫ z, euclideanPoissonKernel q.2 (q.1 - z) * f z) =
      fun q => ∫ z, euclideanPoissonKernel q.2 (q.1 - z) * hf.mk f z :=
    funext fun q => integral_congr_ae (hf.ae_eq_mk.mono fun z hz => by dsimp only; rw [hz])
  rw [hEq]
  have hker : Measurable fun qz : (EuclideanSpace ℝ (Fin n) × ℝ) × EuclideanSpace ℝ (Fin n) =>
      euclideanPoissonKernel qz.1.2 (qz.1.1 - qz.2) := by
    simp only [euclideanPoissonKernel_def]
    fun_prop
  have hjoint : StronglyMeasurable
      fun qz : (EuclideanSpace ℝ (Fin n) × ℝ) × EuclideanSpace ℝ (Fin n) =>
        euclideanPoissonKernel qz.1.2 (qz.1.1 - qz.2) * hf.mk f qz.2 :=
    hker.stronglyMeasurable.mul (hf.stronglyMeasurable_mk.comp_measurable measurable_snd)
  exact hjoint.integral_prod_right' (ν := (volume : Measure (EuclideanSpace ℝ (Fin n))))

/-- **The Poisson test, necessity.** Let `ν` be a measure on `ℝⁿ × ℝ` supported on
`{q | 0 < q.2}`,
let `1 < p < ∞` and let `f ∈ Lᵖ(ℝⁿ)` be real-valued. Then
`∫⁻ |∫ P_t(y - z) f(z) dz|ᵖ dν(y, t)` is at most
`2²ⁿ 2^{(n+1)p} C(n, p) ‖ν‖_C ∫⁻ |f|ᵖ`, where
`C(n, p)` is the constant of the strong-type maximal inequality. -/
theorem lintegral_enorm_integral_euclideanPoissonKernel_mul_rpow_le
    {ν : Measure (EuclideanSpace ℝ (Fin n) × ℝ)} (hν : ν {q | q.2 ≤ 0} = 0) {p : ℝ}
    (hp : 1 < p) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemLp f (ENNReal.ofReal p) volume) :
    ∫⁻ q, ‖∫ z, euclideanPoissonKernel q.2 (q.1 - z) * f z‖ₑ ^ p ∂ν ≤
      ((2 : ℝ≥0∞) ^ n) ^ 2 * (2 : ℝ≥0∞) ^ ((n + 1) * p) *
        maximalFunctionConst n p * ν.carlesonNorm volume * ∫⁻ z, ‖f z‖ₑ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  set F : EuclideanSpace ℝ (Fin n) × ℝ → ℝ :=
    fun q => ∫ z, euclideanPoissonKernel q.2 (q.1 - z) * f z
  have hFm : AEMeasurable (fun q => ‖F q‖ₑ) ν :=
    (stronglyMeasurable_integral_euclideanPoissonKernel_mul
      hf.aestronglyMeasurable).eNorm.aemeasurable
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
          simpa only [ENNReal.ofReal_ofNat] using h
      _ = (2 : ℝ≥0∞) ^ ((n + 1) * p) * maximalFunction volume f x ^ p := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_natCast,
            ← ENNReal.rpow_mul]
          norm_num
  have hMp := lintegral_rpow_maximalFunction_le volume hf.aestronglyMeasurable.eNorm hp
  rw [finrank_euclideanSpace_fin] at hMp
  calc ∫⁻ q, ‖∫ z, euclideanPoissonKernel q.2 (q.1 - z) * f z‖ₑ ^ p ∂ν
      ≤ ((2 ^ n : ℝ≥0) : ℝ≥0∞) ^ 2 * ν.carlesonNorm volume *
          ∫⁻ x, (⨆ q ∈ coneAt 1 x, ‖F q‖ₑ) ^ p := hcar
    _ ≤ ((2 : ℝ≥0∞) ^ n) ^ 2 * ν.carlesonNorm volume *
          ((2 : ℝ≥0∞) ^ ((n + 1) * p) *
            (maximalFunctionConst n p * ∫⁻ z, ‖f z‖ₑ ^ p)) := by
        push_cast
        gcongr
        exact hN.trans (by gcongr)
    _ = ((2 : ℝ≥0∞) ^ n) ^ 2 * (2 : ℝ≥0∞) ^ ((n + 1) * p) *
          maximalFunctionConst n p * ν.carlesonNorm volume *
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
      maximalFunctionConst n p * ν.carlesonNorm volume, ?_, fun f hf => ?_⟩
    · rw [isCarlesonMeasure_iff] at hcar
      refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by finiteness)
        (ENNReal.rpow_ne_top_of_nonneg (by positivity) (by norm_num)))
        (maximalFunctionConst_ne_top n p)) hcar.ne
    · exact lintegral_enorm_integral_euclideanPoissonKernel_mul_rpow_le hν hp hf
  · rintro ⟨C, hC, h⟩
    exact isCarlesonMeasure_of_forall_memLp_lintegral_euclideanPoissonKernel_le
      (p := p.toNNReal) (by simpa using hp0) hC fun f hf => by
        simpa only [Real.coe_toNNReal p hp0.le] using h f hf

end MeasureTheory.Measure
