/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-!
# Integration of Schwartz functions against an integrable function

Let `h` be integrable for a measure `μ`. No growth condition on `μ` is assumed.

* `SchwartzMap.integrable_smul`: `x ↦ h x • g x` is integrable for every Schwartz function `g`.
* `SchwartzMap.integralSMulCLM`: `g ↦ ∫ x, h x • g x ∂μ` is a continuous linear map on the Schwartz
  space.
-/

public section

open MeasureTheory

namespace SchwartzMap

variable {E F 𝕜 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [SecondCountableTopologyEither E F] [NormedField 𝕜] [NormedSpace 𝕜 F] {μ : Measure E}
  {h : E → 𝕜}

/-- The product of an integrable function and a Schwartz function is integrable. -/
theorem integrable_smul (hh : Integrable h μ) (g : 𝓢(E, F)) :
    Integrable (fun x ↦ h x • g x) μ :=
  hh.smul_bdd _ g.continuous.aestronglyMeasurable (.of_forall (g.norm_le_seminorm ℝ))

variable [SMulCommClass ℝ 𝕜 F]

/-- **Integration against an integrable function.** For `h` integrable for a measure `μ` on a real
normed space with measurable open sets, the continuous linear map `g ↦ ∫ x, h x • g x ∂μ` from the
Schwartz space `𝓢(E, F)` to `F`. -/
noncomputable def integralSMulCLM (hh : Integrable h μ) : 𝓢(E, F) →L[𝕜] F :=
  mkCLMtoNormedSpace (fun g ↦ ∫ x, h x • g x ∂μ)
    (fun f g ↦ by
      simp only [add_apply, smul_add]
      exact integral_add (integrable_smul hh f) (integrable_smul hh g))
    (fun a g ↦ by
      simp only [RingHom.id_apply, smul_apply]
      rw [← (integrable_smul hh g).integral_smul]
      exact integral_congr_ae (.of_forall fun x ↦ smul_comm (h x) a (g x)))
    ⟨{0}, ∫ x, ‖h x‖ ∂μ, integral_nonneg fun x ↦ norm_nonneg _, fun g ↦ by
      simp only [Finset.sup_singleton, schwartzSeminormFamily_apply_zero, ← integral_mul_const]
      refine norm_integral_le_of_norm_le (hh.norm.mul_const _) (.of_forall fun x ↦ ?_)
      rw [norm_smul]
      gcongr
      exact g.norm_le_seminorm 𝕜 x⟩

/-- The value of `SchwartzMap.integralSMulCLM` at `g` is `∫ x, h x • g x ∂μ`. -/
@[simp]
theorem integralSMulCLM_apply (hh : Integrable h μ) (g : 𝓢(E, F)) :
    integralSMulCLM hh g = ∫ x, h x • g x ∂μ :=
  (rfl)

end SchwartzMap
