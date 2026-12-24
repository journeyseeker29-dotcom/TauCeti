/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Haar.MultHaar.UpperHalfSpace
import Mathlib.MeasureTheory.Measure.Support

/-!
# Nontangential cones

Let `X` be a pseudometric space. As in `TauCeti.MeasureTheory.Measure.Carleson.Basic`, we use
`X × ℝ` as the ambient space for the upper half-space `X × (0, ∞)`. The **nontangential cone** of
aperture `α` with vertex `x` is `Γ_α(x) = {(y, t) | dist y x < α * t}`
(`TauCeti.Carleson.coneAt`); the cone `Γ(x) = {(y, t) | dist y x < t}` of aperture one is
`coneAt 1 x`. For `0 ≤ α` all points of `Γ_α(x)` have height `t > 0`. For every `α`,
`(y, t) ∈ Γ_α(x)` exactly when `x ∈ B(y, α * t)`. Nontangential maximal functions are suprema, and
Lusin area functionals are integrals, over these cones.

This is the cone of aperture `α` over a point of a pseudometric space, distinct from the cone
`TauCeti.nontangentialCone` in the complex upper half-plane.

## Main definitions

* `TauCeti.Carleson.coneAt`: the cone `Γ_α(x)`, as a subset of `X × ℝ`.

## Main results

* `TauCeti.Carleson.mem_coneAt_iff_mem_ball`: `(y, t) ∈ Γ_α(x)` if and only if
  `x ∈ B(y, α * t)`.
* `TauCeti.Carleson.coneAt_mono`: for `0 ≤ α ≤ β`, `Γ_α(x) ⊆ Γ_β(x)`.
* `TauCeti.Carleson.isOpen_coneAt`, `TauCeti.Carleson.measurableSet_coneAt`: nontangential cones
  are open and measurable.
* `TauCeti.Carleson.setLIntegral_lintegral_coneAt`: for s-finite measures and a measurable distance,
  integrating the integrals of an a.e. measurable `f` over the cones with vertex `x ∈ E` is
  integrating `f (y, t)` against the measure of `B(y, α * t) ∩ E`.
* `TauCeti.Carleson.lintegral_lintegral_coneAt_div_measure_ball`: the integrals of
  `f (y, t) / μ (B(y, α * t))` over the cones with vertex `x` integrate to the integral of `f` for
  `dμ(y) dt / t`, if `0 < α`, `μ` is finite on balls, and `X` is second countable with measurable
  open sets. For `f = |F|²` this is the identity `T²₂ = L²(dμ dt / t)` for the area functional.

## References

* R. R. Coifman, Y. Meyer, E. M. Stein, *Some new function spaces and their applications to
  harmonic analysis*, J. Funct. Anal. **62** (1985), 304–335.
* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton University Press, 1993, Chapter II, §2.2.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal

namespace TauCeti.Carleson

section Dist

variable {X : Type*} [Dist X]

/-- The **nontangential cone** of aperture `α` with vertex `x`:
`Γ_α(x) = {(y, t) | dist y x < α * t}`, a subset of `X × ℝ`. The cone
`Γ(x) = {(y, t) | dist y x < t}` of aperture one is `coneAt 1 x`. -/
def coneAt (α : ℝ) (x : X) : Set (X × ℝ) :=
  {p | dist p.1 x < α * p.2}

/-- The nontangential cone `Γ_α(x)` is the set of all `(y, t)` in `X × ℝ` with
`dist y x < α * t`. -/
theorem coneAt_def (α : ℝ) (x : X) : coneAt α x = {p | dist p.1 x < α * p.2} := (rfl)

/-- A point `(y, t)` lies in the nontangential cone `Γ_α(x)` if and only if `dist y x < α * t`. -/
@[simp]
theorem mem_coneAt {α : ℝ} {x : X} {p : X × ℝ} :
    p ∈ coneAt α x ↔ dist p.1 x < α * p.2 := Iff.rfl

end Dist

variable {X : Type*} [PseudoMetricSpace X]

/-- The nontangential cone of aperture `0` is empty. -/
@[simp]
theorem coneAt_zero (x : X) : coneAt 0 x = ∅ := by
  refine eq_empty_of_forall_notMem fun p hp => ?_
  rw [mem_coneAt, zero_mul] at hp
  exact absurd hp (not_lt.2 dist_nonneg)

/-- Every point `(y, t)` of a nontangential cone of aperture `α ≥ 0` has positive height `t`. -/
theorem snd_pos_of_mem_coneAt {α : ℝ} {x : X} {p : X × ℝ} (hα : 0 ≤ α)
    (hp : p ∈ coneAt α x) : 0 < p.2 :=
  pos_of_mul_pos_right (dist_nonneg.trans_lt (mem_coneAt.1 hp)) hα

/-- A point `(y, t)` lies in the nontangential cone `Γ_α(x)` if and only if `x` lies in the open
ball `B(y, α * t)`. -/
theorem mem_coneAt_iff_mem_ball {α : ℝ} {x : X} {p : X × ℝ} :
    p ∈ coneAt α x ↔ x ∈ ball p.1 (α * p.2) := by
  rw [mem_coneAt, mem_ball']

/-- Nontangential cones grow with the aperture: `Γ_α(x) ⊆ Γ_β(x)` for `0 ≤ α ≤ β`. -/
@[gcongr]
theorem coneAt_mono {α β : ℝ} {x : X} (hα : 0 ≤ α) (hαβ : α ≤ β) :
    coneAt α x ⊆ coneAt β x := fun _ hp =>
  mem_coneAt.2 <| (mem_coneAt.1 hp).trans_le <|
    mul_le_mul_of_nonneg_right hαβ (snd_pos_of_mem_coneAt hα hp).le

/-- Nontangential cones are open in `X × ℝ`. -/
@[simp]
theorem isOpen_coneAt (α : ℝ) (x : X) : IsOpen (coneAt α x) := by
  rw [coneAt_def]
  exact isOpen_lt (continuous_fst.dist continuous_const) (continuous_const.mul continuous_snd)

/-- Nontangential cones are measurable in `X × ℝ` when the open sets of `X` are measurable. -/
@[simp, measurability]
theorem measurableSet_coneAt [MeasurableSpace X] [OpensMeasurableSpace X] (α : ℝ)
    (x : X) : MeasurableSet (coneAt α x) :=
  (isOpen_coneAt α x).measurableSet

/-- **Integration over cones.** Let `μ` and `ν` be s-finite measures on `X` and `X × ℝ`, let the
distance be a measurable function on `X × X`, as it is when `X` is second countable and its open
sets are measurable, and let `f` be `ν`-a.e. measurable. Then integrating over `x ∈ E` the integral
of `f` over the cone `Γ_α(x)` gives the integral of `f (y, t) * μ (B(y, α * t) ∩ E)`, for every
aperture `α` and every set `E`. -/
theorem setLIntegral_lintegral_coneAt [MeasurableSpace X] {μ : Measure X} {ν : Measure (X × ℝ)}
    [SFinite μ] [SFinite ν] (hd : Measurable fun q : X × X => dist q.1 q.2) {f : X × ℝ → ℝ≥0∞}
    (hf : AEMeasurable f ν) (α : ℝ) (E : Set X) :
    ∫⁻ x in E, ∫⁻ p in coneAt α x, f p ∂ν ∂μ = ∫⁻ p, f p * μ (ball p.1 (α * p.2) ∩ E) ∂ν := by
  have hS : MeasurableSet {q : X × (X × ℝ) | q.2 ∈ coneAt α q.1} := by
    simp only [mem_coneAt]
    exact measurableSet_lt (hd.comp (measurable_snd.fst.prodMk measurable_fst))
      (measurable_snd.snd.const_mul α)
  have hcone (x : X) : MeasurableSet (coneAt α x) := by
    simpa only [preimage_ofPred_eq, ofPred_mem_eq] using measurable_prodMk_left (x := x) hS
  have hball (p : X × ℝ) : MeasurableSet (ball p.1 (α * p.2)) := by
    simpa only [preimage_ofPred_eq, mem_coneAt_iff_mem_ball, ofPred_mem_eq] using
      measurable_prodMk_right (y := p) hS
  have hjoint : AEMeasurable (Function.uncurry fun x => (coneAt α x).indicator f)
      ((μ.restrict E).prod ν) := by
    convert (hf.comp_snd (μ := μ.restrict E)).indicator hS using 1
    ext ⟨x, p⟩
    simp only [Function.uncurry_apply_pair, indicator, mem_ofPred_eq]
  calc ∫⁻ x in E, ∫⁻ p in coneAt α x, f p ∂ν ∂μ
      = ∫⁻ x in E, ∫⁻ p, (coneAt α x).indicator f p ∂ν ∂μ := by
        simp_rw [lintegral_indicator (hcone _)]
    _ = ∫⁻ p, ∫⁻ x in E, (coneAt α x).indicator f p ∂μ ∂ν := lintegral_lintegral_swap hjoint
    _ = ∫⁻ p, ∫⁻ x in E, (ball p.1 (α * p.2)).indicator (fun _ => f p) x ∂μ ∂ν := by
        refine lintegral_congr fun p => lintegral_congr fun x => ?_
        by_cases h : p ∈ coneAt α x
        · rw [indicator_of_mem h, indicator_of_mem (mem_coneAt_iff_mem_ball.1 h)]
        · rw [indicator_of_notMem h, indicator_of_notMem (mt mem_coneAt_iff_mem_ball.2 h)]
    _ = ∫⁻ p, f p * μ (ball p.1 (α * p.2) ∩ E) ∂ν := by
        simp_rw [lintegral_indicator_const (hball _), Measure.restrict_apply (hball _)]

/-- **The `T²₂` identity.** Let `X` be second countable with measurable open sets, let `μ` be finite
on balls, and let `0 < α`. For every `f : X × ℝ → ℝ≥0∞`, measurable or not, the integrals of
`f (y, t) / μ (B(y, α * t))` over the cones `Γ_α(x)`, taken for `dμ(y) dt / t`, integrate in `x` to
the integral of `f`. For `f = ‖F ·‖ₑ ^ 2` the inner integral is the square of the area functional
of `F` at `x`. -/
theorem lintegral_lintegral_coneAt_div_measure_ball [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] {μ : Measure X} (hfin : ∀ (x : X) (r : ℝ), μ (ball x r) ≠ ∞)
    {α : ℝ} (hα : 0 < α) (f : X × ℝ → ℝ≥0∞) :
    ∫⁻ x, ∫⁻ p in coneAt α x, f p / μ (ball p.1 (α * p.2)) ∂μ.upperHalfSpaceMeasure ∂μ =
      ∫⁻ p, f p ∂μ.upperHalfSpaceMeasure := by
  have : IsLocallyFiniteMeasure μ :=
    ⟨fun x => ⟨ball x 1, ball_mem_nhds x one_pos, (hfin x 1).lt_top⟩⟩
  have hswap {g : X × ℝ → ℝ≥0∞} (hg : Measurable g) :
      ∫⁻ x, ∫⁻ p in coneAt α x, g p ∂μ.upperHalfSpaceMeasure ∂μ =
        ∫⁻ p, g p * μ (ball p.1 (α * p.2)) ∂μ.upperHalfSpaceMeasure := by
    simpa only [Measure.restrict_univ, inter_univ] using
      setLIntegral_lintegral_coneAt measurable_dist hg.aemeasurable α univ
  refine le_antisymm ?_ ?_
  · -- `g ≤ f / μ(B)` is measurable with the same integral over every set.
    obtain ⟨g, hg, hgf, hint⟩ := exists_measurable_le_forall_setLIntegral_eq
      μ.upperHalfSpaceMeasure fun p => f p / μ (ball p.1 (α * p.2))
    simp_rw [hint, hswap hg]
    exact lintegral_mono fun p => ENNReal.mul_le_of_le_div (hgf p)
  · -- `g ≤ f` is measurable with the same integral, and almost every ball has positive measure.
    obtain ⟨g, hg, hgf, hint⟩ := exists_measurable_le_lintegral_eq μ.upperHalfSpaceMeasure f
    have hball : Measurable fun p : X × ℝ => μ (ball p.1 (α * p.2)) := by
      have hS : MeasurableSet {q : (X × ℝ) × X | dist q.2 q.1.1 < α * q.1.2} :=
        measurableSet_lt (measurable_snd.dist measurable_fst.fst) (measurable_fst.snd.const_mul α)
      simpa only [preimage_ofPred_eq, ball] using measurable_measure_prodMk_left (ν := μ) hS
    have hsupp : ∀ᵐ p ∂μ.upperHalfSpaceMeasure, p.1 ∈ μ.support := by
      rw [Measure.upperHalfSpaceMeasure_def]
      exact Measure.quasiMeasurePreserving_fst.ae Measure.support_mem_ae
    calc ∫⁻ p, f p ∂μ.upperHalfSpaceMeasure = ∫⁻ p, g p ∂μ.upperHalfSpaceMeasure := hint
      _ = ∫⁻ p, g p / μ (ball p.1 (α * p.2)) * μ (ball p.1 (α * p.2)) ∂μ.upperHalfSpaceMeasure := by
          refine lintegral_congr_ae ?_
          filter_upwards [hsupp, μ.ae_snd_pos_upperHalfSpaceMeasure] with p hp ht
          exact (ENNReal.div_mul_cancel ((Measure.mem_support_iff_forall p.1).1 hp _
            (ball_mem_nhds p.1 (mul_pos hα ht))).ne' (hfin _ _)).symm
      _ = ∫⁻ x, ∫⁻ p in coneAt α x, g p / μ (ball p.1 (α * p.2)) ∂μ.upperHalfSpaceMeasure ∂μ :=
          (hswap (hg.div hball)).symm
      _ ≤ _ := by
          gcongr with x p
          exact hgf p

end TauCeti.Carleson
