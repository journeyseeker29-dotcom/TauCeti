/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.Infinite.Escape

/-! Throwaway use test. -/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability

namespace TauCeti.ElectricalNetwork

variable {V : Type*} [MeasurableSpace V] [DiscreteMeasurableSpace V] (N : ElectricalNetwork V)

/-- The walk that never returns has at most the probability of leaving a finite set first, once the
walk leaves the set almost surely. -/
theorem use_never_return_le {S : Finset V} {a : V} (ha : a ∈ S) (hlf : N.IsLocallyFiniteNetwork)
    (hconn : (N.wired S).graph.Preconnected)
    (hleave : ∀ᵐ ω ∂markovChainLaw (Measure.dirac a) N.walk,
      Function.hittingAfter ω {a} 1 = ⊤ → Function.hittingAfter ω (S : Set V)ᶜ 0 < ⊤) :
    markovChainLaw (Measure.dirac a) N.walk {ω | Function.hittingAfter ω {a} 1 = ⊤} ≤
      (ENNReal.ofReal (N.weight a) * ENNReal.ofReal (N.wiredResistance S a))⁻¹ := by
  rw [← N.markovChainLaw_dirac_hittingAfter_compl_lt_hittingAfter_one_eq_inv_weight_mul_wiredResistance ha
    (fun x _ => N.isLocallyFiniteNetwork_def.1 hlf x) hconn]
  refine measure_mono_ae ?_
  filter_upwards [hleave] with ω hω h
  exact (hω h).trans_eq (Eq.symm h)

/-- The edge `true — false` with conductance `c`, and `S = {true}`: the walk from `true` steps out
of `S` at once, and the formula gives `1`. -/
theorem use_edge (N : ElectricalNetwork Bool)
    (hc : 0 < N.cond true false) :
    markovChainLaw (Measure.dirac true) N.walk
      {ω | Function.hittingAfter ω ((({true} : Finset Bool) : Set Bool)ᶜ) 0 <
        Function.hittingAfter ω {true} 1} =
      (ENNReal.ofReal (N.weight true) *
        ENNReal.ofReal (N.wiredResistance {true} true))⁻¹ := by
  refine N.markovChainLaw_dirac_hittingAfter_compl_lt_hittingAfter_one_eq_inv_weight_mul_wiredResistance (by simp)
    (fun _ _ => Set.toFinite _) ?_
  have hadj : (N.wired {true}).graph.Adj (some ⟨true, by simp⟩) none := by
    rw [graph_adj, wired_cond_some_none]
    refine ⟨by simp, ?_⟩
    have : ∑ᶠ y ∈ (((({true} : Finset Bool) : Set Bool))ᶜ), N.cond true y = N.cond true false := by
      rw [show ((({true} : Finset Bool) : Set Bool))ᶜ = {false} by ext b; cases b <;> simp]
      exact finsum_mem_singleton
    rwa [this]
  have hall (o : Option ({true} : Finset Bool)) : (N.wired {true}).graph.Reachable o none := by
    obtain _ | ⟨x, hx⟩ := o
    · rfl
    · obtain rfl := Finset.mem_singleton.1 hx
      exact hadj.reachable
  exact fun u v => (hall u).trans (hall v).symm

end TauCeti.ElectricalNetwork
