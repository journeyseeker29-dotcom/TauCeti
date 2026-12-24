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

Until it leaves a finite set `S` of vertices with finitely many nonzero conductances, the random
walk of a possibly infinite network `N` moves like the walk of the finite wired network
`N.wired S`, in which the vertices outside `S` are merged into one vertex `none`. This transfers
hitting probabilities, and the formula `TauCeti.ElectricalNetwork.escapeProb_eq` for finite
networks gives the probability of leaving `S` before returning to a vertex `a ∈ S`.

No paths are coupled: merging the vertices outside `S` turns one step of the walk of `N` from a
vertex of `S` into one step of the walk of `N.wired S`, so both hitting probabilities are harmonic
for `N.wired S` and uniqueness of the harmonic extension applies.

## Main results

The vertex type `V` carries a discrete measurable structure.

* `TauCeti.ElectricalNetwork.map_walk_wired`: one step of the walk from `x ∈ S`, with the vertices
  outside `S` merged, is one step of the walk of `N.wired S`.
* `TauCeti.ElectricalNetwork.hitBefore_wired`: the probability of leaving `S` before entering
  `A ⊆ S` is a hitting probability of the wired network, at every vertex joined there to `none` or
  to `A`.
* `TauCeti.ElectricalNetwork.markovChainLaw_dirac_hittingAfter_compl_lt_hittingAfter_one`: if
  `N.wired S` is preconnected, the walk from `a ∈ S` leaves `S` before returning to `a` with
  probability `1 / (c a * R)`, where `c a` is the weight of `a` and `R` its wired resistance.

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
      by_cases hz : z ∈ S
      · simp [hφ, hz, Subtype.ext_iff]
      · simpa [hφ, hz] using fun h => hz (h ▸ y.property)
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
      have h1 := markovChainLaw_dirac_hittingAfter_lt_eq_one_of_mem_of_notMem (κ := N.walk)
        (show y ∈ (S : Set V)ᶜ from hy) hyA
      simp [f, hφ, hy, hh, measureReal_def, h1]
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
  have h : (N.wired S).escapeProb {some ⟨a, ha⟩} {none} (some ⟨a, ha⟩) =
      (markovChainLaw (Measure.dirac a) N.walk).real
        {ω | Function.hittingAfter ω (S : Set V)ᶜ 0 < Function.hittingAfter ω {a} 1} := by
    -- Take one step of each walk and compare the hitting probabilities after it.
    rw [escapeProb_def, measureReal_def, measureReal_def,
      markovChainLaw_dirac_hittingAfter_lt_hittingAfter_one .of_discrete .of_discrete (by simp),
      markovChainLaw_dirac_hittingAfter_lt_hittingAfter_one .of_discrete .of_discrete (by simpa),
      ← N.map_walk_wired ⟨a, ha⟩ (hf a ha), lintegral_map .of_discrete .of_discrete]
    refine congrArg _ (lintegral_congr fun y => ?_)
    have hy := hitBefore_wired hf {⟨a, ha⟩} y ⟨none, by simp, hconn _ _⟩
    rwa [Set.image_singleton, Set.image_singleton, hitBefore_def,
      measureReal_eq_measureReal_iff] at hy
  rw [(N.wired S).escapeProb_eq hconn hne, hw, ← N.wiredResistance_of_mem ha] at h
  rw [hw] at hpos
  rw [← N.wiredResistance_of_mem ha] at hR
  rw [← ENNReal.ofReal_mul hpos.le, ← ENNReal.ofReal_inv_of_pos (mul_pos hpos hR), h,
    ofReal_measureReal]

end TauCeti.ElectricalNetwork
