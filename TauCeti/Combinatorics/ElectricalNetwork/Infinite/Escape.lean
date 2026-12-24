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

Let `S` be a finite set of vertices of a possibly infinite network `N` on a discrete measurable
vertex type, each with finitely many nonzero conductances. Until it leaves `S`, the random walk of
`N` moves like the walk of the finite wired network `N.wired S`, in which the vertices outside `S`
are merged into one vertex `none`. So the hitting probabilities of both walks are the same harmonic
function on `N.wired S`, and the formula `TauCeti.ElectricalNetwork.escapeProb_eq` for finite
networks gives the probability of leaving `S` before returning to a vertex `a ∈ S`.

## Main results

* `TauCeti.ElectricalNetwork.wired_walk_some_some` and
  `TauCeti.ElectricalNetwork.wired_walk_some_none`: from `x ∈ S`, the wired walk steps to `y ∈ S`
  and to `none` with the probabilities that the walk of `N` steps to `y` and out of `S`.
* `TauCeti.ElectricalNetwork.hitBefore_wired`: the probability of leaving `S` before entering
  `A ⊆ S` is a hitting probability of the wired network, at every vertex joined there to `none` or
  to `A`.
* `TauCeti.ElectricalNetwork.markovChainLaw_hittingAfter_compl_lt_eq_inv_weight_mul_wiredResistance`:
  if `N.wired S` is preconnected, the walk from `a ∈ S` leaves `S` before returning to `a` with
  probability `1 / (c a * R)`, where `c a` is the weight of `a` and `R` its wired resistance.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, CUP, 2016, §2.2.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability

namespace TauCeti.ElectricalNetwork

variable {V : Type*} [MeasurableSpace V] [DiscreteMeasurableSpace V]
  (N : ElectricalNetwork V) {S : Finset V} [MeasurableSpace (Option S)]
  [MeasurableSingletonClass (Option S)]

/-- From a vertex `x ∈ S` with finitely many nonzero conductances, the walk of the wired network
`N.wired S` steps to `y ∈ S` with the same probability as the walk of `N`. -/
theorem wired_walk_some_some (x y : S) (hfin : (Function.support (N.cond x)).Finite) :
    (N.wired S).walk (some x) {some y} = N.walk x {(y : V)} := by
  have hw := N.weight_wired_some S x hfin
  rcases (N.weight_nonneg x).eq_or_lt with h0 | hpos
  · simp [N.walk_apply_of_weight_eq_zero h0.symm hfin, Set.indicator_apply,
      (N.wired S).walk_apply_of_weight_eq_zero (hw.trans h0.symm), Subtype.ext_iff]
  · rw [(N.wired S).walk_apply_singleton (hw ▸ hpos), N.walk_apply_singleton hpos, hw,
      wired_cond_some_some]

/-- From a vertex `x ∈ S` with finitely many nonzero conductances, the walk of the wired network
`N.wired S` steps to `none` with the probability that the walk of `N` steps out of `S`. -/
theorem wired_walk_some_none (x : S) (hfin : (Function.support (N.cond x)).Finite) :
    (N.wired S).walk (some x) {none} = N.walk x (S : Set V)ᶜ := by
  -- Both are the complement to `1` of the probability of stepping to a vertex of `S`.
  have h1 : (N.wired S).walk (some x) {none} + ∑ y : S, N.walk x {(y : V)} = 1 := by
    simp_rw [← N.wired_walk_some_some x _ hfin]
    rw [← Fintype.sum_option (f := fun o => (N.wired S).walk (some x) {o}), sum_measure_singleton,
      Finset.coe_univ, measure_univ]
  have h2 : N.walk x (S : Set V)ᶜ + ∑ y : S, N.walk x {(y : V)} = 1 := by
    rw [Finset.sum_coe_sort S fun y => N.walk x {y}, sum_measure_singleton, add_comm,
      measure_add_measure_compl .of_discrete, measure_univ]
  exact (ENNReal.add_left_inj (ENNReal.sum_ne_top.2 fun _ _ => measure_ne_top _ _)).1
    (h1.trans h2.symm)

/-- The mean after one step of the walk of `N` from `x ∈ S` of a function that is `1` off `S` is
the mean after one step of the wired walk. -/
private theorem lintegral_wired_walk (x : S) (hfin : (Function.support (N.cond x)).Finite)
    {h : V → ENNReal} (h1 : ∀ y ∉ S, h y = 1) :
    ∫⁻ o, o.elim 1 (fun y : S => h y) ∂(N.wired S).walk (some x) = ∫⁻ y, h y ∂N.walk x := by
  rw [lintegral_fintype, Fintype.sum_option, wired_walk_some_none _ _ hfin, add_comm,
    ← lintegral_add_compl h (.of_discrete : MeasurableSet (S : Set V)), lintegral_finset,
    setLIntegral_congr_fun .of_discrete h1, setLIntegral_const, ← Finset.sum_coe_sort S]
  simp_rw [Option.elim_none, Option.elim_some, N.wired_walk_some_some x _ hfin]

/-- **Leaving `S` before entering `A`.** Let `A` be a subset of the finite set `S` such that every
vertex of `S` outside `A` has finitely many nonzero conductances. Let `x ∈ S` be joined to `none`
or to a vertex of `A` in the wired network `N.wired S`. The probability that the wired walk from
`x` reaches `none` before `A` is the probability that the walk of `N` from `x` leaves `S` before
it enters `A`. -/
theorem hitBefore_wired {A : Set S}
    (hf : ∀ y : S, y ∉ A → (Function.support (N.cond y)).Finite) (x : S)
    (hx : ∃ b ∈ {none} ∪ some '' A, (N.wired S).graph.Reachable (some x) b) :
    (N.wired S).hitBefore {none} (some '' A) (some x) =
      (markovChainLaw (Measure.dirac (x : V)) N.walk).real
        {ω | Function.hittingAfter ω (S : Set V)ᶜ 0 <
          Function.hittingAfter ω (Subtype.val '' A) 0} := by
  let h (y : V) : ENNReal := markovChainLaw (Measure.dirac y) N.walk
    {ω | Function.hittingAfter ω (S : Set V)ᶜ 0 < Function.hittingAfter ω (Subtype.val '' A) 0}
  -- `h` is `1` off `S`, so it descends to a potential `f` of the wired network.
  let f (o : Option S) : ℝ := (o.elim 1 fun y : S => h y).toReal
  refine (N.wired S).apply_eq_of_eqOn_of_harmonicAt (g := f) (B := {none} ∪ some '' A) _ hx ?_
    (fun v _ hv => harmonicAt_hitBefore_of_notMem_union hv) fun v _ hv => ?_
  · rintro _ ⟨rfl | ⟨y, hy, rfl⟩, -⟩
    · simp [f]
    · rw [hitBefore_eq_zero_of_mem (Set.mem_image_of_mem _ hy)]
      simp [f, h, markovChainLaw_dirac_hittingAfter_lt_eq_zero_of_mem
        (κ := N.walk) (Set.mem_image_of_mem Subtype.val hy)]
  · obtain _ | y := v
    · simp at hv
    have hy : y ∉ A := by simpa using hv
    have h1 (z : V) (hz : z ∉ S) : h z = 1 :=
      markovChainLaw_dirac_hittingAfter_lt_eq_one_of_mem_of_notMem (by simpa) (by simp [hz])
    rw [harmonicAt_iff_integral_walk, integral_toReal (.of_discrete) (.of_forall ?_),
      N.lintegral_wired_walk y (hf y hy) h1]
    · exact congrArg _ (markovChainLaw_dirac_hittingAfter_lt_of_notMem .of_discrete .of_discrete
        (by simp) (by simpa)).symm
    · rintro (_ | z) <;> simp [h]

omit [MeasurableSpace (Option S)] [MeasurableSingletonClass (Option S)] in
/-- **The probability of leaving `S` before returning to `a`.** Let every vertex of the finite set
`S` have finitely many nonzero conductances, let the wired network `N.wired S` be preconnected and
let `a ∈ S`. The walk of `N` started at `a` leaves `S` before it returns to `a` with probability
`1 / (c a * R)`, where `c a` is the weight of `a` and `R` is the wired resistance of `a`. -/
theorem markovChainLaw_hittingAfter_compl_lt_eq_inv_weight_mul_wiredResistance {a : V} (ha : a ∈ S)
    (hf : ∀ x ∈ S, (Function.support (N.cond x)).Finite)
    (hconn : (N.wired S).graph.Preconnected) :
    markovChainLaw (Measure.dirac a) N.walk
        {ω | Function.hittingAfter ω (S : Set V)ᶜ 0 < Function.hittingAfter ω {a} 1} =
      (ENNReal.ofReal (N.weight a) * ENNReal.ofReal (N.wiredResistance S a))⁻¹ := by
  classical
  let _ : MeasurableSpace (Option S) := ⊤
  have _ : MeasurableSingletonClass (Option S) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have hne : some ⟨a, ha⟩ ≠ (none : Option S) := Option.some_ne_none _
  have : Nontrivial (Option S) := ⟨_, _, hne⟩
  have hw := N.weight_wired_some S ⟨a, ha⟩ (hf a ha)
  have hpos : 0 < N.weight a := hw ▸ (N.wired S).weight_pos_of_preconnected hconn _
  have hR : 0 < N.wiredResistance S a :=
    N.wiredResistance_of_mem ha ▸ (N.wired S).effResistance_pos hconn hne
  have h : (N.wired S).escapeProb {some ⟨a, ha⟩} {none} (some ⟨a, ha⟩) =
      (markovChainLaw (Measure.dirac a) N.walk).real
        {ω | Function.hittingAfter ω (S : Set V)ᶜ 0 < Function.hittingAfter ω {a} 1} := by
    -- Take one step of each walk and compare the hitting probabilities after it.
    rw [escapeProb_def, measureReal_def, measureReal_def,
      markovChainLaw_dirac_hittingAfter_lt_hittingAfter_one .of_discrete .of_discrete (by simp),
      markovChainLaw_dirac_hittingAfter_lt_hittingAfter_one .of_discrete .of_discrete (by simpa),
      ← N.lintegral_wired_walk ⟨a, ha⟩ (hf a ha) fun y hy =>
        markovChainLaw_dirac_hittingAfter_lt_eq_one_of_mem_of_notMem (by simpa) (by grind)]
    refine congrArg _ (lintegral_congr fun o => ?_)
    obtain _ | y := o
    · exact markovChainLaw_dirac_hittingAfter_lt_eq_one_of_mem_of_notMem (by simp) (by simp)
    have hy := N.hitBefore_wired (A := {⟨a, ha⟩}) (fun z _ => hf z z.property) y
      ⟨none, by simp, hconn _ _⟩
    rwa [Set.image_singleton, Set.image_singleton, hitBefore_def,
      measureReal_eq_measureReal_iff] at hy
  rw [(N.wired S).escapeProb_eq hconn hne, hw, ← N.wiredResistance_of_mem ha] at h
  rw [← ENNReal.ofReal_mul hpos.le, ← ENNReal.ofReal_inv_of_pos (mul_pos hpos hR), h,
    ofReal_measureReal]

end TauCeti.ElectricalNetwork
