/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.EscapeProbability
public import TauCeti.Combinatorics.ElectricalNetwork.Infinite.Basic

/-!
# Escape from a finite set of an infinite network

Header later.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

namespace TauCeti.ElectricalNetwork

variable {V : Type*} [DecidableEq V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
  (N : ElectricalNetwork V) {S : Finset V} [MeasurableSpace (Option S)]
  [MeasurableSingletonClass (Option S)]

/-- step -/
theorem map_walk_wired (x : S) (hfin : (Function.support (N.cond x)).Finite) :
    (N.walk x).map (fun y => if hy : y ∈ S then some ⟨y, hy⟩ else none) =
      (N.wired S).walk (some x) := by
  set φ : V → Option S := fun y => if hy : y ∈ S then some ⟨y, hy⟩ else none with hφ
  have hφm : Measurable φ := .of_discrete
  have hw := N.weight_wired_some S x hfin
  rcases (N.weight_nonneg x).eq_or_lt with h0 | hpos
  · rw [N.walk_apply_of_weight_eq_zero h0.symm hfin,
      (N.wired S).walk_apply_of_weight_eq_zero (hw.trans h0.symm), Measure.map_dirac hφm]
    simp [hφ]
  have hsome (y : S) : (N.walk x).map φ {some y} = (N.wired S).walk (some x) {some y} := by
    have hpre : φ ⁻¹' {some y} = {(y : V)} := by
      ext z
      by_cases hz : z ∈ S <;> simp [hφ, hz, Subtype.ext_iff]
      exact fun h => hz (h ▸ y.2)
    rw [Measure.map_apply hφm (measurableSet_singleton _), hpre, N.walk_apply_singleton hpos,
      (N.wired S).walk_apply_singleton (hw ▸ hpos), hw, wired_cond_some_some]
  -- Both are probability measures, so they also agree at `none`.
  have hprob := Measure.isProbabilityMeasure_map (μ := N.walk x) hφm.aemeasurable
  have hsum := (sum_measure_singleton (μ := (N.walk x).map φ) (s := Finset.univ)).trans
    (sum_measure_singleton (μ := (N.wired S).walk (some x)) (s := Finset.univ)).symm
  refine Measure.ext_of_singleton (Option.rec ?_ hsome)
  simp only [Finset.coe_univ, measure_univ] at hsum
  sorry

end TauCeti.ElectricalNetwork
