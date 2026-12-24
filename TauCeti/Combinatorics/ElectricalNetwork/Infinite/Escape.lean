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
      (N.wired S).walk_apply_of_weight_eq_zero (hw.trans h0.symm), Measure.map_dirac' hφm]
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
  have hsum : ∑ o, (N.walk x).map φ {o} = ∑ o, (N.wired S).walk (some x) {o} := by
    simp_rw [sum_measure_singleton, Finset.coe_univ, measure_univ]
  rw [Fintype.sum_option, Fintype.sum_option, Finset.sum_congr rfl fun y _ => hsome y,
    ENNReal.add_left_inj (ENNReal.sum_ne_top.2 fun _ _ => measure_ne_top _ _)] at hsum
  exact Measure.ext_of_singleton (Option.rec hsum hsome)

variable {N}

/-- hit -/
theorem hitBefore_wired (hf : ∀ x ∈ S, (Function.support (N.cond x)).Finite) (A : Set S) (x : V)
    (hx : ∃ b ∈ {none} ∪ some '' A,
      (N.wired S).graph.Reachable (if hx : x ∈ S then some ⟨x, hx⟩ else none) b) :
    (N.wired S).hitBefore {none} (some '' A) (if hx : x ∈ S then some ⟨x, hx⟩ else none) =
      (markovChainLaw (Measure.dirac x) N.walk).real
        {ω | Function.hittingAfter ω (S : Set V)ᶜ 0 <
          Function.hittingAfter ω (Subtype.val '' A) 0} := by
  set φ : V → Option S := fun y => if hy : y ∈ S then some ⟨y, hy⟩ else none with hφ
  set h : V → ℝ := fun y => (markovChainLaw (Measure.dirac y) N.walk).real
    {ω | Function.hittingAfter ω (S : Set V)ᶜ 0 < Function.hittingAfter ω (Subtype.val '' A) 0}
    with hh
  -- `h` is `1` off `S`, so it descends to a potential `f` of the wired network.
  let f : Option S → ℝ := fun o => o.elim 1 fun y => h y
  have hfφ (y : V) : f (φ y) = h y := by
    by_cases hy : y ∈ S
    · simp [f, hφ, hy]
    · have hyA : y ∉ Subtype.val '' A := fun ⟨z, _, hz⟩ => hy (hz ▸ z.2)
      simp [f, hφ, hy, hh, measureReal_def,
        markovChainLaw_dirac_hittingAfter_lt_eq_one_of_mem_of_notMem (κ := N.walk)
          (show y ∈ (S : Set V)ᶜ from hy) hyA]
  rw [← hh, ← hfφ x]
  refine (N.wired S).apply_eq_of_eqOn_of_harmonicAt (B := {none} ∪ some '' A) (φ x) hx ?_
    (fun v _ hv => harmonicAt_hitBefore_of_notMem_union hv) fun v _ hv => ?_
  · rintro _ ⟨rfl | ⟨y, hy, rfl⟩, -⟩
    · simp [f]
    · rw [hitBefore_eq_zero_of_mem (Set.mem_image_of_mem _ hy)]
      simp [f, hh, measureReal_def, markovChainLaw_dirac_hittingAfter_lt_eq_zero_of_mem
        (κ := N.walk) (Set.mem_image_of_mem Subtype.val hy)]
  · obtain _ | y := v
    · simp at hv
    have hyA : (y : V) ∉ Subtype.val '' A := by simpa using hv
    rw [harmonicAt_iff_integral_walk, ← N.map_walk_wired y (hf y y.2),
      integral_map Measurable.of_discrete.aemeasurable (.of_discrete)]
    change ∫ z, f (φ z) ∂N.walk y = h y
    simp_rw [hfφ, hh, measureReal_def]
    rw [integral_toReal (.of_discrete) (by simp), markovChainLaw_dirac_hittingAfter_lt_of_notMem
      S.finite_toSet.measurableSet.compl (.of_discrete) (by simp) hyA]

/-- escape -/
theorem escapeProb_wired (hf : ∀ x ∈ S, (Function.support (N.cond x)).Finite) {A : Set S} {x : S}
    (hx : x ∈ A) :
    (N.wired S).escapeProb (some '' A) {none} (some x) =
      (markovChainLaw (Measure.dirac (x : V)) N.walk).real
        {ω | Function.hittingAfter ω (S : Set V)ᶜ 0 <
          Function.hittingAfter ω (Subtype.val '' A) 1} := by
  have hmap := N.map_walk_wired x (hf x x.2)
  have hreach := ae_of_ae_map (Measurable.of_discrete).aemeasurable
    (hmap ▸ (N.wired S).ae_walk_reachable (some x))
  rw [escapeProb_def, measureReal_def, measureReal_def,
    markovChainLaw_dirac_hittingAfter_lt_hittingAfter_one (.of_discrete) (.of_discrete) (by simp),
    markovChainLaw_dirac_hittingAfter_lt_hittingAfter_one (.of_discrete) (.of_discrete) (by simp),
    ← hmap, lintegral_map .of_discrete .of_discrete]
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [hreach] with y hy
  rw [← measureReal_eq_measureReal_iff]
  exact hitBefore_wired hf A y ⟨some x, Or.inr (Set.mem_image_of_mem _ hx), hy.symm⟩

omit [MeasurableSpace (Option S)] [MeasurableSingletonClass (Option S)] in
/-- headline -/
theorem markovChainLaw_hittingAfter_compl_lt {a : V} (ha : a ∈ S)
    (hf : ∀ x ∈ S, (Function.support (N.cond x)).Finite)
    (hconn : (N.wired S).graph.Preconnected) :
    markovChainLaw (Measure.dirac a) N.walk
        {ω | Function.hittingAfter ω (S : Set V)ᶜ 0 < Function.hittingAfter ω {a} 1} =
      (ENNReal.ofReal (N.weight a) * ENNReal.ofReal (N.wiredResistance S a))⁻¹ := by
  let _ : MeasurableSpace (Option S) := ⊤
  have _ : MeasurableSingletonClass (Option S) := ⟨fun _ => trivial⟩
  have hne : some ⟨a, ha⟩ ≠ (none : Option S) := Option.some_ne_none _
  have hw := N.weight_wired_some S ⟨a, ha⟩ (hf a ha)
  have : Nontrivial (Option S) := ⟨_, _, hne⟩
  have hpos := (N.wired S).weight_pos_of_preconnected hconn (some ⟨a, ha⟩)
  have hR := (N.wired S).effResistance_pos hconn hne
  have h := escapeProb_wired hf (Set.mem_singleton (⟨a, ha⟩ : S))
  rw [Set.image_singleton, Set.image_singleton, (N.wired S).escapeProb_eq hconn hne, hw,
    ← N.wiredResistance_of_mem ha] at h
  rw [hw] at hpos
  rw [← N.wiredResistance_of_mem ha] at hR
  rw [← ENNReal.ofReal_mul hpos.le, ← ENNReal.ofReal_inv_of_pos (mul_pos hpos hR), h,
    ofReal_measureReal]

end TauCeti.ElectricalNetwork
