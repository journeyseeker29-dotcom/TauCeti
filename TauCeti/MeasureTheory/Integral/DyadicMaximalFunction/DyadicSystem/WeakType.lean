/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.DyadicMaximalFunction.DyadicSystem
import TauCeti.MeasureTheory.Measure.DisjointUnion

/-!
# The weak type bound for the maximal function of a dyadic system

Let `𝒟` be a dyadic system on a pseudometric measurable space `X`, `ν` a measure on `X` and `M_𝒟 f`
the dyadic maximal function `TauCeti.DyadicSystem.dyadicMaximalFunction` of `f : X → F` for `ν`. It
is of weak type `(1, 1)` with constant `1`, for every `ν` and every `f` with values in a type with
an extended norm: neither a doubling condition nor measurability of `f` is assumed.

## Main results

* `TauCeti.DyadicSystem.setOf_lt_dyadicMaximalFunction_eq`: `{M_𝒟 f > t}` is the union of the cubes
  on which `‖f‖ₑ` has average above `t`.
* `TauCeti.DyadicSystem.measurable_dyadicMaximalFunction`: `M_𝒟 f` is measurable.
* `TauCeti.DyadicSystem.mul_measure_lt_dyadicMaximalFunction_le_setLIntegral`:
  `t ν {M_𝒟 f > t} ≤ ∫⁻_{M_𝒟 f > t} ‖f‖ₑ dν`, the bound localized to the superlevel set.
* `TauCeti.DyadicSystem.mul_measure_lt_dyadicMaximalFunction_le`: `t ν {M_𝒟 f > t} ≤ ∫⁻ ‖f‖ₑ dν`.

## References

* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory Integrals*,
  Princeton University Press, 1993, Chapter IV.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.DyadicSystem

variable {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X} [ENorm F]

/-- The set where the dyadic maximal function exceeds `t` is the union of the cubes on which `‖f‖ₑ`
has average above `t`. -/
theorem setOf_lt_dyadicMaximalFunction_eq (𝒟 : DyadicSystem X μ) (ν : Measure X) (f : X → F)
    (t : ℝ≥0∞) : {x | t < 𝒟.dyadicMaximalFunction ν f x} =
      ⋃ p ∈ {p : Σ k, 𝒟.centers k | t < ⨍⁻ y in 𝒟.cube p.fst p.snd, ‖f y‖ₑ ∂ν},
        𝒟.cube p.fst p.snd := by
  ext x
  rw [mem_ofPred_eq, lt_dyadicMaximalFunction_iff, mem_iUnion₂]
  exact ⟨fun ⟨k, z, hx, hz⟩ ↦ ⟨⟨k, z⟩, hz, hx⟩, fun ⟨⟨k, z⟩, hz, hx⟩ ↦ ⟨k, z, hx, hz⟩⟩

/-- The dyadic maximal function is measurable. No hypothesis on `f` is needed. -/
@[fun_prop]
theorem measurable_dyadicMaximalFunction (𝒟 : DyadicSystem X μ) (ν : Measure X) (f : X → F) :
    Measurable (𝒟.dyadicMaximalFunction ν f) := by
  refine measurable_of_Ioi fun t ↦ ?_
  have (k : ℤ) : Countable (𝒟.centers k) := (𝒟.countable_centers k).to_subtype
  have ht : MeasurableSet {x | t < 𝒟.dyadicMaximalFunction ν f x} := by
    rw [setOf_lt_dyadicMaximalFunction_eq]
    exact .biUnion (to_countable _) fun p _ ↦ 𝒟.measurableSet_cube p.fst p.snd
  exact ht

/-- **Weak type `(1, 1)` on the superlevel set.** Let `𝒟` be a dyadic system on a pseudometric
measurable space, `ν` any measure on it and `f` any function into a type with an extended norm.
Then `t * ν {M_𝒟 f > t}` is at most the integral of `‖f‖ₑ` over `{M_𝒟 f > t}`, where `M_𝒟 f` is the
dyadic maximal function for `ν`. If `f` is not measurable, the averages and the integral are lower
integrals. -/
theorem mul_measure_lt_dyadicMaximalFunction_le_setLIntegral (𝒟 : DyadicSystem X μ)
    (ν : Measure X) (f : X → F) (t : ℝ≥0∞) :
    t * ν {x | t < 𝒟.dyadicMaximalFunction ν f x} ≤
      ∫⁻ x in {x | t < 𝒟.dyadicMaximalFunction ν f x}, ‖f x‖ₑ ∂ν := by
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
  have hU : MeasurableSet {x | t < 𝒟.dyadicMaximalFunction ν f x} :=
    measurableSet_lt measurable_const (𝒟.measurable_dyadicMaximalFunction ν f)
  rw [← withDensity_apply _ hU, setOf_lt_dyadicMaximalFunction_eq, biUnion_eq_iUnion,
    ← smul_eq_mul, ← smul_apply]
  refine measure_iUnion_le_measure_iUnion_of_nestedOrDisjoint
    (fun p ↦ (hs p.val).nullMeasurableSet) (fun p q _ ↦ hnest p.val q.val) fun p ↦ ?_
  have hp : t < ⨍⁻ y in 𝒟.cube p.val.fst p.val.snd, ‖f y‖ₑ ∂ν := p.property
  rw [smul_apply, smul_eq_mul, withDensity_apply _ (hs p.val)]
  exact ENNReal.mul_le_of_le_div (hp.le.trans_eq (setLAverage_eq _ _ _))

/-- **Weak type `(1, 1)` of the dyadic maximal function.** Let `𝒟` be a dyadic system on a
pseudometric measurable space, `ν` any measure on it and `f` any function into a type with an
extended norm. Then `t * ν {M_𝒟 f > t} ≤ ∫⁻ x, ‖f x‖ₑ ∂ν`, where `M_𝒟 f` is the dyadic maximal
function for `ν`. If `f` is not measurable, the averages and the integral are lower integrals. -/
theorem mul_measure_lt_dyadicMaximalFunction_le (𝒟 : DyadicSystem X μ) (ν : Measure X) (f : X → F)
    (t : ℝ≥0∞) :
    t * ν {x | t < 𝒟.dyadicMaximalFunction ν f x} ≤ ∫⁻ x, ‖f x‖ₑ ∂ν :=
  (𝒟.mul_measure_lt_dyadicMaximalFunction_le_setLIntegral ν f t).trans
    (setLIntegral_le_lintegral _ _)

end TauCeti.DyadicSystem
