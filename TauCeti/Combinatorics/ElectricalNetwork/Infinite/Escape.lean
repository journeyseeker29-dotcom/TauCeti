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

Let `S` be a finite set of vertices of a possibly infinite network `N`, each with finitely many
nonzero conductances. Until it leaves `S`, the walk of `N` moves like that of the finite network
`N.wired S`, in which the vertices outside `S` are merged into `none`, so `escapeProb_eq` applies.

## Main results, in the namespace `TauCeti.ElectricalNetwork`

* `wired_walk_some_some` and `wired_walk_some_none`: from `x ∈ S`, the wired walk steps to `y ∈ S`
  and to `none` with the probabilities that the walk of `N` steps to `y` and out of `S`.
* `hitBefore_wired`: from `x ∈ S` joined in `N.wired S` to `none` or to `A ⊆ S`, the walk leaves
  `S` before it enters `A` with the hitting probability of the wired walk.
* `markovChainLaw_dirac_hittingAfter_compl_lt_hittingAfter_one_eq_inv_weight_mul_wiredResistance`
  is the probability `1 / (c a * R)`, for `N.wired S` preconnected, of leaving `S` before returning
  to `a ∈ S`, with `c a` the weight and `R` the wired resistance of `a`.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, CUP, 2016, §2.2.
-/

public section

open Function MeasureTheory ProbabilityTheory TauCeti.Probability

namespace TauCeti.ElectricalNetwork

variable {V : Type*} [MeasurableSpace V] [DiscreteMeasurableSpace V]
  (N : ElectricalNetwork V) {S : Finset V} [MeasurableSpace (Option S)]
  [MeasurableSingletonClass (Option S)]

/-- From a vertex `x ∈ S` with finitely many nonzero conductances, the walk of the wired network
`N.wired S` steps to `y ∈ S` with the same probability as the walk of `N`. -/
theorem wired_walk_some_some (x y : S) (hfin : (support (N.cond x)).Finite) :
    (N.wired S).walk (some x) {some y} = N.walk x {(y : V)} := by
  sorry

/-- From a vertex `x ∈ S` with finitely many nonzero conductances, the walk of the wired network
`N.wired S` steps to `none` with the probability that the walk of `N` steps out of `S`. -/
theorem wired_walk_some_none (x : S) (hfin : (support (N.cond x)).Finite) :
    (N.wired S).walk (some x) {none} = N.walk x (S : Set V)ᶜ := by
  sorry

/-- The mean after one step of the walk of `N` from `x ∈ S` of a function that is `1` off `S` is
the mean after one step of the wired walk. -/
private theorem lintegral_wired_walk (x : S) (hfin : (support (N.cond x)).Finite)
    {h : V → ENNReal} (h1 : ∀ y ∉ S, h y = 1) :
    ∫⁻ o, o.elim 1 (fun y : S => h y) ∂(N.wired S).walk (some x) = ∫⁻ y, h y ∂N.walk x := by
  sorry

/-- **Leaving `S` before entering `A`.** Let every vertex of the finite set `S` outside `A ⊆ S` have
finitely many nonzero conductances, and let `x ∈ S` be joined to `none` or to a vertex of `A` in
the wired network `N.wired S`. The wired walk from `x` reaches `none` before `A` with the
probability that the walk of `N` from `x` leaves `S` before it enters `A`. -/
theorem hitBefore_wired {A : Set S} (hf : ∀ y : S, y ∉ A → (support (N.cond y)).Finite) (x : S)
    (hx : ∃ b ∈ {none} ∪ some '' A, (N.wired S).graph.Reachable (some x) b) :
    (N.wired S).hitBefore {none} (some '' A) (some x) =
      (markovChainLaw (Measure.dirac (x : V)) N.walk).real
        {ω | hittingAfter ω (S : Set V)ᶜ 0 < hittingAfter ω (Subtype.val '' A) 0} := by
  sorry

omit [MeasurableSpace (Option S)] [MeasurableSingletonClass (Option S)] in
/-- **Leaving `S` before returning to `a`.** Let the vertices of the finite set `S` have finitely
many nonzero conductances and let `N.wired S` be preconnected. From `a ∈ S`, the walk of `N` leaves
`S` before it returns to `a` with probability `1 / (c a * R)`, where `c a` is the weight and `R` the
wired resistance of `a`. -/
theorem
    markovChainLaw_dirac_hittingAfter_compl_lt_hittingAfter_one_eq_inv_weight_mul_wiredResistance
    {a : V} (ha : a ∈ S) (hf : ∀ x ∈ S, (support (N.cond x)).Finite)
    (hconn : (N.wired S).graph.Preconnected) :
    markovChainLaw (Measure.dirac a) N.walk
        {ω | hittingAfter ω (S : Set V)ᶜ 0 < hittingAfter ω {a} 1} =
      (ENNReal.ofReal (N.weight a) * ENNReal.ofReal (N.wiredResistance S a))⁻¹ := by
  sorry

end TauCeti.ElectricalNetwork
