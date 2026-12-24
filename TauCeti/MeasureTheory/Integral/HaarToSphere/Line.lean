/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.Analysis.Normed.MulAction
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# Polar coordinates along the lines through the origin

Let `E` be a nontrivial finite-dimensional real normed space of dimension `d` with an additive Haar
measure `μ`. Polar coordinates (`TauCeti.integral_eq_integral_toSphere_integral_Ioi`) integrate
over the rays `r ↦ r • u`, `r > 0`. The two opposite rays of the directions `u` and `-u` form a
line, so an integrable function `f` can also be integrated over the lines `s ↦ s • u`, `s ∈ ℝ`:

`∫ x, f x ∂μ = (1 / 2) ∫ u ∈ S, ∫ s, |s| ^ (d - 1) • f (s • u) ∂μ.toSphere`.

The factor `1 / 2` is there because every line belongs to two directions. The formula is polar
coordinates for the function `x ↦ f x + f (-x)`.

## Main results

* `MeasureTheory.Integrable.ae_integrable_abs_pow_smul_toSphere`: for `f` integrable and almost
  every direction `u`, the function `s ↦ |s| ^ (d - 1) • f (s • u)` is integrable on `ℝ`.
* `TauCeti.integral_eq_inv_two_smul_integral_toSphere_integral`: integration of an integrable
  function over the lines through the origin of a nontrivial space.
-/

public section

open MeasureTheory Metric Set Filter

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- On a finite-dimensional real normed space of dimension `d` with an additive Haar measure, an
integrable function `f` is integrable along almost every line through the origin: for almost every
direction `u`, the function `s ↦ |s| ^ (d - 1) • f (s • u)` is integrable on `ℝ`. -/
theorem _root_.MeasureTheory.Integrable.ae_integrable_abs_pow_smul_toSphere {f : E → F}
    (hf : Integrable f μ) :
    ∀ᵐ u : sphere (0 : E) 1 ∂μ.toSphere,
      Integrable fun s : ℝ ↦ |s| ^ (Module.finrank ℝ E - 1) • f (s • (u : E)) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact ae_of_all _ fun u ↦ absurd (Subsingleton.elim (u : E) 0) (ne_zero_of_mem_unit_sphere u)
  -- Along the ray of almost every direction the weighted function is integrable.
  have hray : ∀ g : E → F, Integrable g μ → ∀ᵐ u : sphere (0 : E) 1 ∂μ.toSphere,
      IntegrableOn (fun r : ℝ ↦ r ^ (Module.finrank ℝ E - 1) • g (r • (u : E))) (Ioi 0) := by
    intro g hg
    filter_upwards [((integrable_iff_integrable_prod_toSphere g).1 hg).prod_right_ae] with u hu
    rw [← integrable_fun_norm_addHaar μ (f := fun r ↦ g (r • (u : E))),
      integrable_iff_integrable_prod_toSphere]
    refine (hu.comp_snd μ.toSphere).congr (ae_of_all _ fun p ↦ ?_)
    simp only [norm_smul_of_mem_sphere (le_of_lt p.2.property)]
  filter_upwards [hray f hf, hray (fun x ↦ f (-x)) hf.comp_neg] with u hpos hneg
  have hneg' : IntegrableOn (fun r : ℝ ↦ r ^ (Module.finrank ℝ E - 1) • f (-(r • (u : E))))
      (Ioi (-0)) := by simpa only [neg_zero] using hneg
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union,
    integrableOn_Iic_iff_integrableOn_Iio]
  refine ⟨?_, ?_⟩
  · refine hneg'.comp_neg_Iio.congr_fun (fun s hs ↦ ?_) measurableSet_Iio
    simp only [neg_smul, neg_neg, abs_of_neg (mem_Iio.1 hs)]
  · refine hpos.congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
    simp only [abs_of_pos (mem_Ioi.1 hr)]

/-- **Polar coordinates along lines.** On a nontrivial finite-dimensional real normed space of
dimension `d` with an additive Haar measure `μ`, the integral of an integrable function `f` is half
the integral over the directions `u` of the unit sphere, against `μ.toSphere`, of the integrals of
`|s| ^ (d - 1) • f (s • u)` over the whole line `s ∈ ℝ`. -/
theorem integral_eq_inv_two_smul_integral_toSphere_integral [Nontrivial E] (f : E → F)
    (hf : Integrable f μ) :
    ∫ x, f x ∂μ = (2 : ℝ)⁻¹ • ∫ u : sphere (0 : E) 1,
      (∫ s : ℝ, |s| ^ (Module.finrank ℝ E - 1) • f (s • (u : E))) ∂μ.toSphere := by
  have hsum : ∫ x, (f x + f (-x)) ∂μ = (2 : ℝ) • ∫ x, f x ∂μ := by
    rw [integral_add hf hf.comp_neg, integral_neg_eq_self, two_smul]
  rw [eq_inv_smul_iff₀ two_ne_zero, ← hsum,
    integral_eq_integral_toSphere_integral_Ioi (fun x ↦ f x + f (-x)) (hf.add hf.comp_neg)]
  refine integral_congr_ae ?_
  filter_upwards [hf.ae_integrable_abs_pow_smul_toSphere] with u hu
  rw [integral_eq_setIntegral_Ioi_add_comp_neg hu]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  simp only [abs_neg, abs_of_pos (mem_Ioi.1 hr), neg_smul, smul_add]

end TauCeti
