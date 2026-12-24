/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Carleson.Cone
public import TauCeti.MeasureTheory.Measure.Carleson.Tent
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Carleson's embedding

Let `μ` be a doubling measure with constant `D` on a pseudometric space `X` whose open sets are
measurable, let `μ` be locally finite and positive on nonempty open sets, and let `ν` be a measure
on `X × ℝ`. For `F : X × ℝ → [0, ∞]` let
`N F x = sup {F (y, t) | d(y, x) < t}` be the supremum of `F` over the cone of aperture `1` with
vertex `x`. **Carleson's embedding** is the bound `∫ F dν ≤ D² ‖ν‖_C ∫ N F dμ`, in which the left
integral is over the upper half-space `X × (0, ∞)`.

The proof integrates the bound on the measure of a tent over the superlevel sets of `N F`. If
`ν (S(B)) ≤ C * μ B` for the Carleson box over every ball `B`, the same bound holds with `C` in
place of `‖ν‖_C`, for every doubling `μ`.

It is the tool for the Poisson test for Carleson measures, where `F` is a power of an extension of
a function on `X` to the half-space.

## Main results

In the namespace `TauCeti.IsDoubling`:

* `setLIntegral_le_lintegral_biSup_coneAt_of_forall_measure_carlesonBox_le`: the embedding, from a
  bound `ν (S(B)) ≤ C * μ B` on the Carleson boxes over all balls `B`.
* `setLIntegral_le_carlesonNorm_mul_lintegral_biSup_coneAt`: the embedding with the Carleson norm
  of `ν`, for a locally finite `μ` that is positive on nonempty open sets.

## References

* L. Carleson, *Interpolations by bounded analytic functions and the corona problem*, Ann. of
  Math. (2) **76** (1962), 547–559.
* R. R. Coifman, Y. Meyer, E. M. Stein, *Some new function spaces and their applications to
  harmonic analysis*, J. Funct. Anal. **62** (1985), 304–335.
* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton University Press, 1993, Chapter II, §2.2.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace TauCeti.IsDoubling

open Carleson

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} {D : ℝ≥0}

/-- **Carleson's embedding**, from a bound on Carleson boxes. Let open subsets of `X` be
measurable, let `μ` be a doubling measure with constant `D`, and let `ν` be a measure on `X × ℝ`
whose value on the Carleson box over each ball `B(x, r)`, `r > 0`, is at most `C * μ (B(x, r))`.
Then the integral of any `F : X × ℝ → [0, ∞]`, measurable or not, over the upper half-space is at
most `D² * C` times the integral of `x ↦ sup {F (y, t) | d(y, x) < t}`. -/
theorem setLIntegral_le_lintegral_biSup_coneAt_of_forall_measure_carlesonBox_le
    (hD : IsDoubling μ D) {ν : Measure (X × ℝ)} {C : ℝ≥0∞}
    (hν : ∀ (x : X) (r : ℝ), 0 < r → ν (carlesonBox x r) ≤ C * μ (ball x r)) (F : X × ℝ → ℝ≥0∞) :
    ∫⁻ p in univ ×ˢ Ioi 0, F p ∂ν ≤ D ^ 2 * C * ∫⁻ x, ⨆ p ∈ coneAt 1 x, F p ∂μ := by
  -- It is enough to treat a measurable function below `F` with the same integral.
  obtain ⟨G, hG, hGF, hint⟩ := exists_measurable_le_lintegral_eq (ν.restrict (univ ×ˢ Ioi 0)) F
  have hN : Measurable fun x => ⨆ p ∈ coneAt 1 x, G p :=
    (lowerSemicontinuous_biSup_coneAt 1 G).measurable
  have hanti : Antitone fun s : ℝ => μ {x | ENNReal.ofReal s ≤ ⨆ p ∈ coneAt 1 x, G p} :=
    fun _ _ h => measure_mono fun _ hx => (ENNReal.ofReal_le_ofReal h).trans hx
  calc ∫⁻ p in univ ×ˢ Ioi 0, F p ∂ν
      = ∫⁻ s in Ioi (0 : ℝ), ν.restrict (univ ×ˢ Ioi 0) {p | ENNReal.ofReal s ≤ G p} := by
        rw [hint, lintegral_eq_lintegral_measure_ofReal_le _ hG.aemeasurable]
    _ ≤ ∫⁻ s in Ioi (0 : ℝ), D ^ 2 * C * μ {x | ENNReal.ofReal s ≤ ⨆ p ∈ coneAt 1 x, G p} := by
        refine lintegral_mono fun s => ?_
        rw [Measure.restrict_apply' (MeasurableSet.univ.prod measurableSet_Ioi)]
        -- If `s ≤ G (y, t)` and `t > 0`, then `B(y, t)` lies in the superlevel set of `N G`.
        refine le_trans (measure_mono fun p hp => ?_)
          (hD.measure_tent_le_of_forall_measure_carlesonBox_le hν
            {x | ENNReal.ofReal s ≤ ⨆ p ∈ coneAt 1 x, G p})
        exact mem_tent.2 ⟨(mem_prod.1 hp.2).2, fun x hx => le_trans (b := G p) hp.1 <|
          le_iSup₂_of_le p (mem_coneAt_iff_mem_ball.2 (by rwa [one_mul])) le_rfl⟩
    _ = D ^ 2 * C * ∫⁻ x, ⨆ p ∈ coneAt 1 x, G p ∂μ := by
        rw [lintegral_const_mul _ hanti.measurable,
          ← lintegral_eq_lintegral_measure_ofReal_le μ hN.aemeasurable]
    _ ≤ D ^ 2 * C * ∫⁻ x, ⨆ p ∈ coneAt 1 x, F p ∂μ :=
        mul_le_mul_right (lintegral_mono fun _ => iSup₂_mono fun p _ => hGF p) _

/-- **Carleson's embedding.** Let open subsets of `X` be measurable, and let `μ` be a locally finite
doubling measure with constant `D` that is positive on nonempty open sets. Then, for every measure
`ν` on `X × ℝ` and every `F : X × ℝ → [0, ∞]`, measurable or not, the integral of `F` over the upper
half-space is at most `D² ‖ν‖_C` times the integral of `x ↦ sup {F (y, t) | d(y, x) < t}`, where
`‖ν‖_C` is the Carleson norm of `ν` with respect to `μ`. -/
theorem setLIntegral_le_carlesonNorm_mul_lintegral_biSup_coneAt [IsLocallyFiniteMeasure μ]
    [μ.IsOpenPosMeasure] (hD : IsDoubling μ D) (ν : Measure (X × ℝ)) (F : X × ℝ → ℝ≥0∞) :
    ∫⁻ p in univ ×ˢ Ioi 0, F p ∂ν ≤
      D ^ 2 * ν.carlesonNorm μ * ∫⁻ x, ⨆ p ∈ coneAt 1 x, F p ∂μ :=
  hD.setLIntegral_le_lintegral_biSup_coneAt_of_forall_measure_carlesonBox_le (fun x _ hr =>
    ν.measure_carlesonBox_le_carlesonNorm_mul μ (measure_ball_pos μ x hr).ne'
      (hD.measure_ball_ne_top x _)) F

end TauCeti.IsDoubling
