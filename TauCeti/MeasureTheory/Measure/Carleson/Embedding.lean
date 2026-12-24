/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Carleson.Cone
public import TauCeti.MeasureTheory.Measure.Carleson.Tent
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Carleson's embedding theorem

Let `X` be a pseudometric space whose open sets are measurable, and let `μ` be a locally finite
doubling measure on `X` with constant `D` that is positive on nonempty open sets. For a measure
`ν` on `X × ℝ` that gives no mass to `{p | p.2 ≤ 0}` and a function `F` on `X × ℝ` with
values in a type with an extended norm, whose extended norm is `ν`-a.e. measurable,
`∫⁻ ‖F p‖ₑ ∂ν ≤ D² ‖ν‖_C ∫⁻ x, N F(x) ∂μ`, where `‖ν‖_C` is the Carleson norm of `ν` with
respect to `μ` and `N F(x) = ⨆ p ∈ Γ(x), ‖F p‖ₑ` is the nontangential maximal function over the
cone `Γ(x)` of aperture one (`TauCeti.Carleson.coneAt`). The proof integrates the tent bound
`ν (T(O)) ≤ D² ‖ν‖_C μ O` (`TauCeti.IsDoubling.measure_tent_le_carlesonNorm_mul`) against the
distribution functions, using `{|F| ≥ s} ⊆ T({N F ≥ s})` up to `{p | p.2 ≤ 0}`.

## Main results

In the namespace `TauCeti.IsDoubling`:

* `lintegral_enorm_le_carlesonNorm_mul_lintegral_iSup_coneAt`: Carleson's embedding.
* `lintegral_enorm_rpow_le_carlesonNorm_mul_lintegral_iSup_coneAt_rpow`: the same for the
  `r`-th powers, for `0 ≤ r`.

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

variable {X E : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [ENorm E]
  {μ : Measure X} {D : ℝ≥0}

omit [MeasurableSpace X] [OpensMeasurableSpace X] in
/-- The nontangential maximal function `x ↦ ⨆ p ∈ Γ(x), ‖F p‖ₑ` is lower semicontinuous: the set
where it exceeds `s` is the union of the balls `B(p.1, p.2)` over the points `p` with
`s < ‖F p‖ₑ`. -/
private theorem lowerSemicontinuous_iSup_coneAt_enorm (F : X × ℝ → E) :
    LowerSemicontinuous fun x => ⨆ p ∈ coneAt 1 x, ‖F p‖ₑ := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro s
  have hEq : (fun x => ⨆ p ∈ coneAt 1 x, ‖F p‖ₑ) ⁻¹' Ioi s =
      ⋃ (p : X × ℝ) (_ : s < ‖F p‖ₑ), ball p.1 (1 * p.2) := by
    ext x
    simp only [mem_preimage, mem_Ioi, lt_iSup_iff, mem_iUnion, exists_prop,
      mem_coneAt_iff_mem_ball, and_comm]
  rw [hEq]
  exact isOpen_iUnion fun p => isOpen_iUnion fun _ => isOpen_ball

/-- **Carleson's embedding theorem.** Let open subsets of `X` be measurable, and let `μ` be a
locally finite doubling measure with constant `D` that is positive on nonempty open sets. Let `ν`
be a measure on `X × ℝ` with `ν {p | p.2 ≤ 0} = 0`, and let `F` have `ν`-a.e. measurable
extended norm. Then `∫⁻ ‖F p‖ₑ ∂ν ≤ D² ‖ν‖_C ∫⁻ x, ⨆ p ∈ Γ(x), ‖F p‖ₑ ∂μ`, where `Γ(x)` is the
cone of aperture one with vertex `x`. -/
theorem lintegral_enorm_le_carlesonNorm_mul_lintegral_iSup_coneAt [IsLocallyFiniteMeasure μ]
    [μ.IsOpenPosMeasure] (hD : IsDoubling μ D) {ν : Measure (X × ℝ)}
    (hν : ν {p : X × ℝ | p.2 ≤ 0} = 0) {F : X × ℝ → E}
    (hF : AEMeasurable (fun p => ‖F p‖ₑ) ν) :
    ∫⁻ p, ‖F p‖ₑ ∂ν ≤ D ^ 2 * ν.carlesonNorm μ * ∫⁻ x, ⨆ p ∈ coneAt 1 x, ‖F p‖ₑ ∂μ := by
  have hN : Measurable fun x => ⨆ p ∈ coneAt 1 x, ‖F p‖ₑ :=
    (lowerSemicontinuous_iSup_coneAt_enorm F).measurable
  rw [lintegral_eq_lintegral_measure_ofReal_le ν hF,
    lintegral_eq_lintegral_measure_ofReal_le μ hN.aemeasurable]
  calc ∫⁻ s in Ioi (0 : ℝ), ν {p : X × ℝ | ENNReal.ofReal s ≤ ‖F p‖ₑ}
      ≤ ∫⁻ s in Ioi (0 : ℝ), D ^ 2 * ν.carlesonNorm μ *
          μ {x : X | ENNReal.ofReal s ≤ ⨆ p ∈ coneAt 1 x, ‖F p‖ₑ} := by
        refine setLIntegral_mono' measurableSet_Ioi fun s _ => ?_
        have hsub : {p : X × ℝ | ENNReal.ofReal s ≤ ‖F p‖ₑ} ⊆
            Set.tent {x : X | ENNReal.ofReal s ≤ ⨆ p ∈ coneAt 1 x, ‖F p‖ₑ} ∪
              {p : X × ℝ | p.2 ≤ 0} := by
          intro p hp
          rcases lt_or_ge 0 p.2 with hpos | hnonpos
          · refine Or.inl (mem_tent.2 ⟨hpos, fun x hx => ?_⟩)
            exact hp.trans (le_biSup (fun q => ‖F q‖ₑ)
              (mem_coneAt_iff_mem_ball.2 (by rwa [one_mul])))
          · exact Or.inr hnonpos
        calc ν {p : X × ℝ | ENNReal.ofReal s ≤ ‖F p‖ₑ}
            ≤ ν (Set.tent {x : X | ENNReal.ofReal s ≤ ⨆ p ∈ coneAt 1 x, ‖F p‖ₑ} ∪
                {p | p.2 ≤ 0}) := measure_mono hsub
          _ ≤ ν (Set.tent {x : X | ENNReal.ofReal s ≤ ⨆ p ∈ coneAt 1 x, ‖F p‖ₑ}) +
                ν {p | p.2 ≤ 0} := measure_union_le _ _
          _ = ν (Set.tent {x : X | ENNReal.ofReal s ≤ ⨆ p ∈ coneAt 1 x, ‖F p‖ₑ}) := by
                rw [hν, add_zero]
          _ ≤ D ^ 2 * ν.carlesonNorm μ *
                μ {x : X | ENNReal.ofReal s ≤ ⨆ p ∈ coneAt 1 x, ‖F p‖ₑ} :=
              hD.measure_tent_le_carlesonNorm_mul ν _
    _ = D ^ 2 * ν.carlesonNorm μ *
          ∫⁻ s in Ioi (0 : ℝ), μ {x : X | ENNReal.ofReal s ≤ ⨆ p ∈ coneAt 1 x, ‖F p‖ₑ} := by
        have hant : Antitone fun s : ℝ =>
            μ {x : X | ENNReal.ofReal s ≤ ⨆ p ∈ coneAt 1 x, ‖F p‖ₑ} :=
          fun _ _ h => measure_mono fun _ hx => (ENNReal.ofReal_le_ofReal h).trans hx
        rw [lintegral_const_mul _ hant.measurable]

/-- **Carleson's embedding theorem for powers.** Under the hypotheses of
`TauCeti.IsDoubling.lintegral_enorm_le_carlesonNorm_mul_lintegral_iSup_coneAt`, for every `r ≥ 0`,
`∫⁻ ‖F p‖ₑ ^ r ∂ν ≤ D² ‖ν‖_C ∫⁻ x, (⨆ p ∈ Γ(x), ‖F p‖ₑ) ^ r ∂μ`. -/
theorem lintegral_enorm_rpow_le_carlesonNorm_mul_lintegral_iSup_coneAt_rpow
    [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] (hD : IsDoubling μ D) {ν : Measure (X × ℝ)}
    (hν : ν {p : X × ℝ | p.2 ≤ 0} = 0) {F : X × ℝ → E}
    (hF : AEMeasurable (fun p => ‖F p‖ₑ) ν) {r : ℝ} (hr : 0 ≤ r) :
    ∫⁻ p, ‖F p‖ₑ ^ r ∂ν ≤
      D ^ 2 * ν.carlesonNorm μ * ∫⁻ x, (⨆ p ∈ coneAt 1 x, ‖F p‖ₑ) ^ r ∂μ := by
  have h1 := lintegral_enorm_le_carlesonNorm_mul_lintegral_iSup_coneAt hD hν
    (F := fun p => ‖F p‖ₑ ^ r) (by simpa using hF.pow_const r)
  simp only [eNorm_eq_self] at h1
  refine h1.trans ?_
  gcongr with x
  refine iSup₂_le fun p hp => ?_
  exact ENNReal.rpow_le_rpow (le_biSup (fun q => ‖F q‖ₑ) hp) hr

end TauCeti.IsDoubling
