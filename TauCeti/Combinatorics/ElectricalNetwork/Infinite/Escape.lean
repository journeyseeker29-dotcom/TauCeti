/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.EscapeProbability
public import TauCeti.Combinatorics.ElectricalNetwork.Infinite.Basic

/-!
# Escaping from a finite set of vertices

Let `N` be an electrical network on a possibly infinite vertex type `V` and let `S` be a finite set
of vertices at which only finitely many conductances are nonzero. Until it leaves `S`, the random
walk of `N` moves like the random walk of the finite wired network `N.wired S`, in which all
vertices outside `S` are merged into one vertex `none`. So the walk of `N` leaves `S` before it
enters a set `A ⊆ S` with the same probability as the walk of `N.wired S` reaches `none` before
`A`, and the formula `TauCeti.ElectricalNetwork.escapeProb_eq` for finite networks gives the
probability of leaving `S` before returning to a vertex `a ∈ S`.

The comparison uses no path coupling. One step of the walk of `N` from a vertex of `S`, followed by
the map `V → Option S` that merges the vertices outside `S`, has the law of one step of the walk
of `N.wired S`. Hence both hitting probabilities are harmonic for `N.wired S` off `none` and `A`,
and they agree there.

## Main results

* `TauCeti.ElectricalNetwork.map_walk_wired`: one step of the walk from `x ∈ S`, with the vertices
  outside `S` merged, is one step of the walk of `N.wired S`.
* `TauCeti.ElectricalNetwork.hitBefore_wired`: the probability of leaving `S` before entering
  `A ⊆ S` is a hitting probability of the wired network, at a vertex whose image in the wired
  network is joined to `none` or to `A`.
* `TauCeti.ElectricalNetwork.escapeProb_wired`: the probability, from a vertex of `A ⊆ S`, of
  leaving `S` before returning to `A` is an escape probability of the wired network.
* `TauCeti.ElectricalNetwork.markovChainLaw_dirac_hittingAfter_compl_lt_hittingAfter_one`: if the
  wired network is preconnected, the walk from `a ∈ S` leaves `S` before returning to `a` with
  probability `1 / (c a * R)`, where `c a` is the weight of `a` and `R` its wired resistance.

All results assume that the vertices of `S` have finitely many nonzero conductances (the first one
only at `x`) and that `V` carries a discrete measurable structure.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, CUP, 2016, §2.2.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

namespace TauCeti.ElectricalNetwork

variable {V : Type*} [MeasurableSpace V] [DiscreteMeasurableSpace V]
  (N : ElectricalNetwork V) {S : Finset V} [MeasurableSpace (Option S)]
  [MeasurableSingletonClass (Option S)]

/-- **One step of the wired walk.** Let `x ∈ S` have finitely many nonzero conductances. If the
walk of `N` makes one step from `x` and the vertices outside `S` are then merged into `none`, the
result has the law of one step of the walk of the wired network `N.wired S` from `x`. -/
theorem map_walk_wired [DecidableEq V] (x : S) (hfin : (Function.support (N.cond x)).Finite) :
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
      exact fun h => hz (h ▸ y.property)
    rw [Measure.map_apply hφm (measurableSet_singleton _), hpre, N.walk_apply_singleton hpos,
      (N.wired S).walk_apply_singleton (hw ▸ hpos), hw, wired_cond_some_some]
  -- Both are probability measures, so they also agree at `none`.
  have hsum : ∑ o, (N.walk x).map φ {o} = ∑ o, (N.wired S).walk (some x) {o} := by
    simp_rw [sum_measure_singleton, Finset.coe_univ, measure_univ]
  rw [Fintype.sum_option, Fintype.sum_option, Finset.sum_congr rfl fun y _ => hsome y,
    ENNReal.add_left_inj (ENNReal.sum_ne_top.2 fun _ _ => measure_ne_top _ _)] at hsum
  exact Measure.ext_of_singleton (Option.rec hsum hsome)

variable {N}

/-- **Leaving `S` before entering `A`.** Let every vertex of the finite set `S` have finitely many
nonzero conductances, let `A ⊆ S`, and let `x` be a vertex whose image in the wired network
`N.wired S` is joined there to `none` or to a vertex of `A`. The probability that the wired walk
reaches `none` before `A` is the probability that the walk of `N` started at `x` leaves `S` before
it enters `A`. For `x ∉ S` both are `1`. -/
theorem hitBefore_wired [DecidableEq V] (hf : ∀ x ∈ S, (Function.support (N.cond x)).Finite)
    (A : Set S) (x : V)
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
    · have hyA : y ∉ Subtype.val '' A := fun ⟨z, _, hz⟩ => hy (hz ▸ z.property)
      simp [f, hφ, hy, hh, measureReal_def,
        markovChainLaw_dirac_hittingAfter_lt_eq_one_of_mem_of_notMem (κ := N.walk)
          (show y ∈ (S : Set V)ᶜ from hy) hyA]
  refine .trans ?_ (hfφ x)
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
    rw [harmonicAt_iff_integral_walk, ← N.map_walk_wired y (hf y y.property),
      integral_map Measurable.of_discrete.aemeasurable (.of_discrete)]
    change ∫ z, f (φ z) ∂N.walk y = h y
    simp_rw [hfφ, hh, measureReal_def]
    rw [integral_toReal (.of_discrete) (by simp), markovChainLaw_dirac_hittingAfter_lt_of_notMem
      S.finite_toSet.measurableSet.compl (.of_discrete) (by simp) hyA]

/-- **Leaving `S` before returning to `A`.** Let every vertex of the finite set `S` have finitely
many nonzero conductances and let `x ∈ A ⊆ S`. The escape probability from `x` in the wired network
`N.wired S`, of reaching `none` before returning to `A`, is the probability that the walk of `N`
started at `x` leaves `S` before it returns to `A`. No connectivity is assumed. -/
theorem escapeProb_wired (hf : ∀ x ∈ S, (Function.support (N.cond x)).Finite) {A : Set S} {x : S}
    (hx : x ∈ A) :
    (N.wired S).escapeProb (some '' A) {none} (some x) =
      (markovChainLaw (Measure.dirac (x : V)) N.walk).real
        {ω | Function.hittingAfter ω (S : Set V)ᶜ 0 <
          Function.hittingAfter ω (Subtype.val '' A) 1} := by
  classical
  have hmap := N.map_walk_wired x (hf x x.property)
  have hreach := ae_of_ae_map (Measurable.of_discrete).aemeasurable
    (hmap ▸ (N.wired S).ae_walk_reachable (some x))
  rw [escapeProb_def, measureReal_def, measureReal_def,
    markovChainLaw_dirac_hittingAfter_lt_hittingAfter_one (.of_discrete) (.of_discrete) (by simp),
    markovChainLaw_dirac_hittingAfter_lt_hittingAfter_one (.of_discrete) (.of_discrete) (by simp),
    ← hmap, lintegral_map .of_discrete .of_discrete]
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [hreach] with y hy
  rw [← measureReal_eq_measureReal_iff, ← hitBefore_def]
  exact hitBefore_wired hf A y ⟨some x, Or.inr (Set.mem_image_of_mem _ hx), hy.symm⟩

omit [MeasurableSpace (Option S)] [MeasurableSingletonClass (Option S)] in
/-- **The probability of leaving `S` before returning to `a`.** Let every vertex of the finite set
`S` have finitely many nonzero conductances, let the wired network `N.wired S` be preconnected and
let `a ∈ S`. The walk of `N` started at `a` leaves `S` before it returns to `a` with probability
`1 / (c a * R)`, where `c a` is the weight of `a` and `R` is the wired resistance of `a`. -/
theorem markovChainLaw_dirac_hittingAfter_compl_lt_hittingAfter_one {a : V} (ha : a ∈ S)
    (hf : ∀ x ∈ S, (Function.support (N.cond x)).Finite)
    (hconn : (N.wired S).graph.Preconnected) :
    markovChainLaw (Measure.dirac a) N.walk
        {ω | Function.hittingAfter ω (S : Set V)ᶜ 0 < Function.hittingAfter ω {a} 1} =
      (ENNReal.ofReal (N.weight a) * ENNReal.ofReal (N.wiredResistance S a))⁻¹ := by
  classical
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
