/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Average
public import TauCeti.MeasureTheory.Covering.DyadicCubes.Basic
import TauCeti.MeasureTheory.Measure.DisjointUnion

/-!
# The maximal function of a dyadic system

Let `𝒟` be a dyadic system on a pseudometric measurable space `X`. The dyadic maximal function of
`f : X → F` with respect to a measure `ν` on `X` is
`M_𝒟 f x = ⨆ k, ⨍⁻ y in 𝒟.cube k (𝒟.centerOf k x), ‖f y‖ₑ ∂ν`, the supremum of the averages of
`‖f‖ₑ` over the cubes containing `x`, one of each level. It is of weak type `(1, 1)` with constant
`1`, for every measure `ν` and every `f` with values in a type with an extended norm: neither a
doubling condition nor measurability of `f` is assumed. For the dyadic cubes of `ℝⁿ` and Lebesgue
measure the corresponding function is `TauCeti.dyadicMaximalFunction`.

## Main definitions

* `TauCeti.DyadicSystem.maximalFunction`: the maximal function `M_𝒟 f` with respect to `ν`.

## Main results

* `TauCeti.DyadicSystem.setLAverage_le_maximalFunction`, `TauCeti.DyadicSystem.maximalFunction_le`,
  `TauCeti.DyadicSystem.lt_maximalFunction_iff`: `M_𝒟 f x` is the least upper bound of the averages
  of `‖f‖ₑ` over the cubes containing `x`.
* `TauCeti.DyadicSystem.setOf_lt_maximalFunction_eq`: `{M_𝒟 f > t}` is the union of the cubes on
  which `‖f‖ₑ` has average above `t`.
* `TauCeti.DyadicSystem.measurable_maximalFunction`: `M_𝒟 f` is measurable.
* `TauCeti.DyadicSystem.mul_measure_lt_maximalFunction_le_setLIntegral`:
  `t ν {M_𝒟 f > t} ≤ ∫⁻_{M_𝒟 f > t} ‖f‖ₑ dν`, the bound localized to the superlevel set.
* `TauCeti.DyadicSystem.mul_measure_lt_maximalFunction_le`: `t ν {M_𝒟 f > t} ≤ ∫⁻ ‖f‖ₑ dν`.

## References

* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory Integrals*,
  Princeton University Press, 1993, Chapter IV.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.DyadicSystem

variable {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X} [ENorm F]

/-- The **maximal function of a dyadic system** `𝒟` with respect to a measure `ν`: the supremum of
the `ν`-averages of `‖f‖ₑ` over the cubes of `𝒟` containing `x`, one of each level. If `f` is not
measurable, the averages are lower integrals. -/
noncomputable def maximalFunction (𝒟 : DyadicSystem X μ) (ν : Measure X) (f : X → F) (x : X) :
    ℝ≥0∞ :=
  ⨆ k : ℤ, ⨍⁻ y in 𝒟.cube k (𝒟.centerOf k x), ‖f y‖ₑ ∂ν

/-- The maximal function of a dyadic system as a supremum over the levels. -/
theorem maximalFunction_def (𝒟 : DyadicSystem X μ) (ν : Measure X) (f : X → F) (x : X) :
    𝒟.maximalFunction ν f x = ⨆ k : ℤ, ⨍⁻ y in 𝒟.cube k (𝒟.centerOf k x), ‖f y‖ₑ ∂ν :=
  (rfl)

/-- The average of `‖f‖ₑ` over a cube containing `x` is at most the maximal function at `x`. -/
theorem setLAverage_le_maximalFunction (𝒟 : DyadicSystem X μ) (ν : Measure X) (f : X → F) {k : ℤ}
    {z : 𝒟.centers k} {x : X} (hx : x ∈ 𝒟.cube k z) :
    ⨍⁻ y in 𝒟.cube k z, ‖f y‖ₑ ∂ν ≤ 𝒟.maximalFunction ν f x := by
  rw [𝒟.mem_cube_iff_eq_centerOf.1 hx, maximalFunction_def]
  exact le_iSup (fun k ↦ ⨍⁻ y in 𝒟.cube k (𝒟.centerOf k x), ‖f y‖ₑ ∂ν) k

/-- The maximal function at `x` is at most any bound for the averages of `‖f‖ₑ` over the cubes
containing `x`. -/
theorem maximalFunction_le {𝒟 : DyadicSystem X μ} {ν : Measure X} {f : X → F} {x : X} {a : ℝ≥0∞}
    (h : ∀ k (z : 𝒟.centers k), x ∈ 𝒟.cube k z → ⨍⁻ y in 𝒟.cube k z, ‖f y‖ₑ ∂ν ≤ a) :
    𝒟.maximalFunction ν f x ≤ a := by
  rw [maximalFunction_def]
  exact iSup_le fun k ↦ h k _ (𝒟.mem_cube_centerOf k x)

/-- The maximal function exceeds `t` at `x` exactly when the average of `‖f‖ₑ` over some cube
containing `x` does. -/
theorem lt_maximalFunction_iff {𝒟 : DyadicSystem X μ} {ν : Measure X} {f : X → F} {x : X}
    {t : ℝ≥0∞} : t < 𝒟.maximalFunction ν f x ↔
      ∃ k, ∃ z : 𝒟.centers k, x ∈ 𝒟.cube k z ∧ t < ⨍⁻ y in 𝒟.cube k z, ‖f y‖ₑ ∂ν := by
  refine ⟨fun h ↦ ?_, fun ⟨k, z, hx, hlt⟩ ↦
    hlt.trans_le (𝒟.setLAverage_le_maximalFunction ν f hx)⟩
  rw [maximalFunction_def, lt_iSup_iff] at h
  obtain ⟨k, hk⟩ := h
  exact ⟨k, _, 𝒟.mem_cube_centerOf k x, hk⟩

/-- The set where the maximal function exceeds `t` is the union of the cubes on which `‖f‖ₑ` has
average above `t`. -/
theorem setOf_lt_maximalFunction_eq (𝒟 : DyadicSystem X μ) (ν : Measure X) (f : X → F)
    (t : ℝ≥0∞) : {x | t < 𝒟.maximalFunction ν f x} =
      ⋃ p ∈ {p : Σ k, 𝒟.centers k | t < ⨍⁻ y in 𝒟.cube p.fst p.snd, ‖f y‖ₑ ∂ν},
        𝒟.cube p.fst p.snd := by
  ext x
  rw [mem_ofPred_eq, lt_maximalFunction_iff, mem_iUnion₂]
  exact ⟨fun ⟨k, z, hx, hz⟩ ↦ ⟨⟨k, z⟩, hz, hx⟩, fun ⟨⟨k, z⟩, hz, hx⟩ ↦ ⟨k, z, hx, hz⟩⟩

/-- The maximal function of a dyadic system is measurable. No hypothesis on `f` is needed. -/
@[fun_prop]
theorem measurable_maximalFunction (𝒟 : DyadicSystem X μ) (ν : Measure X) (f : X → F) :
    Measurable (𝒟.maximalFunction ν f) := by
  refine measurable_of_Ioi fun t ↦ ?_
  have (k : ℤ) : Countable (𝒟.centers k) := (𝒟.countable_centers k).to_subtype
  have ht : MeasurableSet {x | t < 𝒟.maximalFunction ν f x} := by
    rw [setOf_lt_maximalFunction_eq]
    exact .biUnion (to_countable _) fun p _ ↦ 𝒟.measurableSet_cube p.fst p.snd
  exact ht

/-- **Weak type `(1, 1)` on the superlevel set.** Let `𝒟` be a dyadic system on a pseudometric
measurable space, `ν` any measure on it and `f` any function into a type with an extended norm.
Then `t * ν {M_𝒟 f > t}` is at most the integral of `‖f‖ₑ` over `{M_𝒟 f > t}`, where `M_𝒟 f` is the
maximal function of `𝒟` with respect to `ν`. If `f` is not measurable, the averages and the
integral are lower integrals. -/
theorem mul_measure_lt_maximalFunction_le_setLIntegral (𝒟 : DyadicSystem X μ) (ν : Measure X)
    (f : X → F) (t : ℝ≥0∞) :
    t * ν {x | t < 𝒟.maximalFunction ν f x} ≤
      ∫⁻ x in {x | t < 𝒟.maximalFunction ν f x}, ‖f x‖ₑ ∂ν := by
  have hs (p : Σ k, 𝒟.centers k) : MeasurableSet (𝒟.cube p.fst p.snd) :=
    𝒟.measurableSet_cube _ _
  have hnest (p q : Σ k, 𝒟.centers k) :
      NestedOrDisjoint (𝒟.cube p.fst p.snd) (𝒟.cube q.fst q.snd) := by
    obtain ⟨k, z⟩ := p
    obtain ⟨l, w⟩ := q
    rcases le_total k l with hkl | hlk
    · exact (𝒟.cube_subset_or_disjoint hkl w z).elim .of_ge fun hd ↦ .of_disjoint hd.symm
    · exact (𝒟.cube_subset_or_disjoint hlk z w).elim .of_le .of_disjoint
  have (k : ℤ) : Countable (𝒟.centers k) := (𝒟.countable_centers k).to_subtype
  rw [← withDensity_apply _ (measurableSet_lt measurable_const (𝒟.measurable_maximalFunction ν f)),
    setOf_lt_maximalFunction_eq, biUnion_eq_iUnion, ← smul_eq_mul, ← smul_apply]
  refine measure_iUnion_le_measure_iUnion_of_nestedOrDisjoint
    (fun p ↦ (hs p.val).nullMeasurableSet) (fun p q _ ↦ hnest p.val q.val) fun p ↦ ?_
  have hp : t < ⨍⁻ y in 𝒟.cube p.val.fst p.val.snd, ‖f y‖ₑ ∂ν := p.property
  rw [smul_apply, smul_eq_mul, withDensity_apply _ (hs p.val)]
  exact ENNReal.mul_le_of_le_div (hp.le.trans_eq (setLAverage_eq _ _ _))

/-- **Weak type `(1, 1)` of the dyadic maximal function.** Let `𝒟` be a dyadic system on a
pseudometric measurable space, `ν` any measure on it and `f` any function into a type with an
extended norm. Then `t * ν {M_𝒟 f > t} ≤ ∫⁻ x, ‖f x‖ₑ ∂ν`, where `M_𝒟 f` is the maximal function of
`𝒟` with respect to `ν`. If `f` is not measurable, the averages and the integral are lower
integrals. -/
theorem mul_measure_lt_maximalFunction_le (𝒟 : DyadicSystem X μ) (ν : Measure X) (f : X → F)
    (t : ℝ≥0∞) :
    t * ν {x | t < 𝒟.maximalFunction ν f x} ≤ ∫⁻ x, ‖f x‖ₑ ∂ν :=
  (𝒟.mul_measure_lt_maximalFunction_le_setLIntegral ν f t).trans (setLIntegral_le_lintegral _ _)

end TauCeti.DyadicSystem
