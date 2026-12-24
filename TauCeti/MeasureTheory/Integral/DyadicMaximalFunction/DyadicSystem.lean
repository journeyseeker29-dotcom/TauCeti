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
# The weak type bound for the maximal function of a dyadic system

Let `𝒟` be a dyadic system on a pseudometric measurable space `X`. The dyadic maximal function of
`f : X → F` with respect to a measure `ν` on `X` is
`M_𝒟 f x = ⨆ k, ⨍⁻ y in 𝒟.cube k (𝒟.centerOf k x), ‖f y‖ₑ ∂ν`, the supremum of the averages of
`‖f‖ₑ` over the cubes containing `x`, one of each level. It is of weak type `(1, 1)` with constant
`1`, for every measure `ν` and every `f` with values in a type with an extended norm: neither a
doubling condition nor measurability of `f` is assumed. For the dyadic cubes of `ℝⁿ` and Lebesgue
measure the corresponding function is `TauCeti.dyadicMaximalFunction`.

## Main results

* `TauCeti.DyadicSystem.mul_measure_lt_iSup_setLAverage_le_setLIntegral`:
  `t ν {M_𝒟 f > t} ≤ ∫⁻_{M_𝒟 f > t} ‖f‖ₑ dν`, the bound localized to the superlevel set.
* `TauCeti.DyadicSystem.mul_measure_lt_iSup_setLAverage_le`: `t ν {M_𝒟 f > t} ≤ ∫⁻ ‖f‖ₑ dν`.

## References

* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory Integrals*,
  Princeton University Press, 1993, Chapter IV.
-/

public section

open Function MeasureTheory Set
open scoped ENNReal

namespace TauCeti.DyadicSystem

variable {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X} [ENorm F]

/-- **Weak type `(1, 1)` on the superlevel set.** Let `𝒟` be a dyadic system on a pseudometric
measurable space, `ν` any measure on it and `f` any function into a type with an extended norm.
Then `t * ν {M > t}` is at most the integral of `‖f‖ₑ` over `{M > t}`, where `M x` is the supremum
of the `ν`-averages of `‖f‖ₑ` over the cubes containing `x`. If `f` is not measurable, the averages
and the integral are lower integrals. -/
theorem mul_measure_lt_iSup_setLAverage_le_setLIntegral (𝒟 : DyadicSystem X μ) (ν : Measure X)
    (f : X → F) (t : ℝ≥0∞) :
    t * ν {x | t < ⨆ k : ℤ, ⨍⁻ y in 𝒟.cube k (𝒟.centerOf k x), ‖f y‖ₑ ∂ν} ≤
      ∫⁻ x in {x | t < ⨆ k : ℤ, ⨍⁻ y in 𝒟.cube k (𝒟.centerOf k x), ‖f y‖ₑ ∂ν}, ‖f x‖ₑ ∂ν := by
  -- The superlevel set is the union of the cubes on which `‖f‖ₑ` has average above `t`.
  let s (p : {p : Σ k, 𝒟.centers k // t < ⨍⁻ y in 𝒟.cube p.fst p.snd, ‖f y‖ₑ ∂ν}) : Set X :=
    𝒟.cube p.val.fst p.val.snd
  have hU : {x | t < ⨆ k : ℤ, ⨍⁻ y in 𝒟.cube k (𝒟.centerOf k x), ‖f y‖ₑ ∂ν} = ⋃ p, s p := by
    ext x
    simp only [mem_ofPred_eq, lt_iSup_iff, mem_iUnion]
    refine ⟨fun ⟨k, hk⟩ ↦ ⟨⟨⟨k, 𝒟.centerOf k x⟩, hk⟩, 𝒟.mem_cube_centerOf k x⟩, ?_⟩
    rintro ⟨⟨⟨k, z⟩, hz⟩, hx⟩
    exact ⟨k, 𝒟.mem_cube_iff_eq_centerOf.1 hx ▸ hz⟩
  have hs (p) : MeasurableSet (s p) := 𝒟.measurableSet_cube _ _
  have hnest : Pairwise (NestedOrDisjoint on s) := by
    rintro ⟨⟨k, z⟩, hz⟩ ⟨⟨l, w⟩, hw⟩ -
    rcases le_total k l with hkl | hlk
    · exact (𝒟.cube_subset_or_disjoint hkl w z).elim .of_ge fun hd ↦ .of_disjoint hd.symm
    · exact (𝒟.cube_subset_or_disjoint hlk z w).elim .of_le .of_disjoint
  have (k : ℤ) : Countable (𝒟.centers k) := (𝒟.countable_centers k).to_subtype
  rw [hU, ← withDensity_apply _ (MeasurableSet.iUnion hs), ← smul_eq_mul, ← smul_apply]
  refine measure_iUnion_le_measure_iUnion_of_nestedOrDisjoint
    (fun p ↦ (hs p).nullMeasurableSet) hnest fun p ↦ ?_
  rw [smul_apply, smul_eq_mul, withDensity_apply _ (hs p)]
  exact ENNReal.mul_le_of_le_div (p.property.le.trans_eq (setLAverage_eq _ _ _))

/-- **Weak type `(1, 1)` of the dyadic maximal function.** Let `𝒟` be a dyadic system on a
pseudometric measurable space, `ν` any measure on it and `f` any function into a type with an
extended norm. Then `t * ν {M > t} ≤ ∫⁻ x, ‖f x‖ₑ ∂ν`, where `M x` is the supremum of the
`ν`-averages of `‖f‖ₑ` over the cubes containing `x`. If `f` is not measurable, the averages and the
integral are lower integrals. -/
theorem mul_measure_lt_iSup_setLAverage_le (𝒟 : DyadicSystem X μ) (ν : Measure X) (f : X → F)
    (t : ℝ≥0∞) :
    t * ν {x | t < ⨆ k : ℤ, ⨍⁻ y in 𝒟.cube k (𝒟.centerOf k x), ‖f y‖ₑ ∂ν} ≤ ∫⁻ x, ‖f x‖ₑ ∂ν :=
  (𝒟.mul_measure_lt_iSup_setLAverage_le_setLIntegral ν f t).trans
    (setLIntegral_le_lintegral _ _)

end TauCeti.DyadicSystem
