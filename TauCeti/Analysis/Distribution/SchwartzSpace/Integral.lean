/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-!
# Integration of Schwartz functions against an integrable function

If `h` is integrable for a measure `μ`, then `g ↦ ∫ x, h x • g x ∂μ` is a continuous linear map on
the Schwartz space (`MeasureTheory.Integrable.exists_clm_apply_eq_integral_smul`). No growth
condition on `μ` is assumed.
-/

public section

open SchwartzMap

namespace MeasureTheory

/-- Let `h` be integrable for a measure `μ` on a real normed space with measurable open sets. Then
`g ↦ ∫ x, h x • g x ∂μ` is a continuous linear map from the Schwartz space `𝓢(E, F)` to `F`. -/
theorem Integrable.exists_clm_apply_eq_integral_smul {E F 𝕜 : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [SecondCountableTopologyEither E F] [NormedField 𝕜] [NormedSpace 𝕜 F]
    [SMulCommClass ℝ 𝕜 F] {μ : Measure E} {h : E → 𝕜} (hh : Integrable h μ) :
    ∃ u : 𝓢(E, F) →L[𝕜] F, ∀ g : 𝓢(E, F), u g = ∫ x, h x • g x ∂μ := by
  have hi (g : 𝓢(E, F)) : Integrable (fun x ↦ h x • g x) μ :=
    hh.smul_bdd _ g.continuous.aestronglyMeasurable (.of_forall (g.norm_le_seminorm 𝕜))
  refine ⟨mkCLMtoNormedSpace (fun g ↦ ∫ x, h x • g x ∂μ) (fun f g ↦ ?_) (fun a g ↦ ?_)
    ⟨{0}, ∫ x, ‖h x‖ ∂μ, integral_nonneg fun x ↦ norm_nonneg _, fun g ↦ ?_⟩, fun g ↦ rfl⟩
  · simp only [add_apply, smul_add]
    exact integral_add (hi f) (hi g)
  · simp only [RingHom.id_apply, smul_apply]
    rw [← (hi g).integral_smul]
    exact integral_congr_ae (.of_forall fun x ↦ smul_comm (h x) a (g x))
  · simp only [Finset.sup_singleton, schwartzSeminormFamily_apply_zero, ← integral_mul_const]
    refine norm_integral_le_of_norm_le (hh.norm.mul_const _) (.of_forall fun x ↦ ?_)
    rw [norm_smul]
    gcongr
    exact g.norm_le_seminorm 𝕜 x

end MeasureTheory
