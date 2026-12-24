/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Covering.DyadicCubes.MaximalFunction
public import TauCeti.MeasureTheory.Integral.DyadicMaximalFunction
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.MetricSpace.Ultra.Basic
import TauCeti.MeasureTheory.Integral.Lebesgue.Superlevel
import TauCeti.MeasureTheory.Measure.DisjointUnion

/-! # Use test (throwaway) -/

public section

open Function MeasureTheory Metric Set
open scoped ENNReal

namespace TauCeti

section System

variable {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X}

/-- The roadmap form with `‖f‖₁` as a Lebesgue seminorm. -/
theorem use_roadmap [NormedAddCommGroup F] (𝒟 : DyadicSystem X μ) (f : X → F)
    (hf : AEStronglyMeasurable f μ) (t : ℝ≥0∞) :
    t * μ {x | t < ⨆ k : ℤ, ⨍⁻ y in 𝒟.cube k (𝒟.centerOf k x), ‖f y‖ₑ ∂μ} ≤ eLpNorm f 1 μ := by
  rw [eLpNorm_one_eq_lintegral_eNorm hf]
  exact 𝒟.mul_measure_lt_iSup_setLAverage_le μ f t

/-- The dyadic maximal function of an integrable function is finite almost everywhere. -/
theorem use_ae_lt_top [ENorm F] (𝒟 : DyadicSystem X μ) (ν : Measure X) (f : X → F)
    (hf : ∫⁻ x, ‖f x‖ₑ ∂ν ≠ ∞) :
    ∀ᵐ x ∂ν, ⨆ k : ℤ, ⨍⁻ y in 𝒟.cube k (𝒟.centerOf k x), ‖f y‖ₑ ∂ν < ∞ := by
  rw [ae_iff]
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le
  have hε' : (ε : ℝ≥0∞) ≠ 0 := by simpa using hε.ne'
  have ht : (∫⁻ x, ‖f x‖ₑ ∂ν) / ε ≠ ∞ := ENNReal.div_ne_top hf hε'
  set t := (∫⁻ x, ‖f x‖ₑ ∂ν) / ε + 1 with htdef
  have ht0 : t ≠ 0 := by simp [t]
  have htt : t ≠ ∞ := by simp [t, ht]
  have h := 𝒟.mul_measure_lt_iSup_setLAverage_le ν f t
  rw [zero_add]
  refine (measure_mono fun x hx ↦ ?_).trans ((ENNReal.le_div_iff_mul_le (.inl ht0) (.inl htt)).2
    ((mul_comm _ _).trans_le h) |>.trans (ENNReal.div_le_of_le_mul ?_))
  · simp only [mem_ofPred_eq, not_lt, top_le_iff] at hx ⊢
    rw [hx]
    exact htt.lt_top
  · rw [htdef, mul_add, ENNReal.mul_div_cancel hε' ENNReal.coe_ne_top]
    exact le_self_add

/-- Strong type `(p, p)` for `1 < p`, given measurability and finite superlevel sets. -/
theorem use_strong [ENorm F] (𝒟 : DyadicSystem X μ) (ν : Measure X) (f : X → F)
    (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) ν) {p : ℝ} (hp : 1 < p)
    (hM : AEMeasurable (fun x ↦ ⨆ k : ℤ, ⨍⁻ y in 𝒟.cube k (𝒟.centerOf k x), ‖f y‖ₑ ∂ν) ν)
    (hfin : ∀ t : ℝ, 0 < t → ν {x | ENNReal.ofReal t <
      ⨆ k : ℤ, ⨍⁻ y in 𝒟.cube k (𝒟.centerOf k x), ‖f y‖ₑ ∂ν} ≠ ∞) :
    ∫⁻ x, (⨆ k : ℤ, ⨍⁻ y in 𝒟.cube k (𝒟.centerOf k x), ‖f y‖ₑ ∂ν) ^ p ∂ν ≤
      ENNReal.ofReal (p / (p - 1)) ^ p * ∫⁻ x, ‖f x‖ₑ ^ p ∂ν :=
  lintegral_rpow_le_of_mul_meas_ofReal_lt_le_setLIntegral hp hM hf hfin fun t _ ↦
    𝒟.mul_measure_lt_iSup_setLAverage_le_setLIntegral ν f (ENNReal.ofReal t)

end System

/-- The localized weak type bound on `ℝⁿ` that is on main, from the lemma on nested families,
without Calderón–Zygmund cubes and without the case of dimension zero. -/
theorem use_standard {ι F : Type*} [Fintype ι] [ENorm F] (f : (ι → ℝ) → F) (t : ℝ≥0∞) :
    t * volume {x | t < dyadicMaximalFunction f x} ≤
      ∫⁻ x in {x | t < dyadicMaximalFunction f x}, ‖f x‖ₑ := by
  let s (q : {q : ℤ × (ι → ℤ) // t < ⨍⁻ y in dyadicCube q.1 q.2, ‖f y‖ₑ ∂volume}) :
    Set (ι → ℝ) := dyadicCube q.val.1 q.val.2
  have hU : {x | t < dyadicMaximalFunction f x} = ⋃ q, s q := by
    ext x
    simp only [mem_ofPred_eq, lt_dyadicMaximalFunction_iff, mem_iUnion]
    exact ⟨fun ⟨k, m, hx, h⟩ ↦ ⟨⟨(k, m), h⟩, hx⟩, fun ⟨q, hx⟩ ↦ ⟨_, _, hx, q.property⟩⟩
  have hs (q) : MeasurableSet (s q) := measurableSet_dyadicCube _ _
  have hnest : Pairwise (NestedOrDisjoint on s) := fun p q _ ↦ by
    rcases le_total p.val.1 q.val.1 with h | h
    · exact (dyadicCube_subset_or_disjoint h _ _).elim .of_le .of_disjoint
    · exact NestedOrDisjoint.symm
        ((dyadicCube_subset_or_disjoint h _ _).elim .of_le .of_disjoint)
  rw [hU, ← withDensity_apply _ (MeasurableSet.iUnion hs), ← smul_eq_mul, ← smul_apply]
  refine measure_iUnion_le_measure_iUnion_of_nestedOrDisjoint
    (fun p ↦ (hs p).nullMeasurableSet) hnest fun p ↦ ?_
  rw [smul_apply, smul_eq_mul, withDensity_apply _ (hs p)]
  exact ENNReal.mul_le_of_le_div (p.property.le.trans_eq (setLAverage_eq _ _ _))

/-- Countably many balls of an ultrametric space, covered with constant `1`. -/
theorem use_ultrametric {X κ : Type*} [PseudoMetricSpace X] [IsUltrametricDist X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [Countable κ] {μ ν : Measure X} (c : κ → X)
    (r : κ → ℝ) (h : ∀ i, μ (ball (c i) (r i)) ≤ ν (ball (c i) (r i))) :
    μ (⋃ i, ball (c i) (r i)) ≤ ν (⋃ i, ball (c i) (r i)) :=
  measure_iUnion_le_measure_iUnion_of_nestedOrDisjoint
    (fun _ ↦ measurableSet_ball.nullMeasurableSet)
    (fun _ _ _ ↦ nestedOrDisjoint_def.2 (IsUltrametricDist.ball_subset_trichotomy _ _ _ _)) h

end TauCeti
