/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.Infinite.Basic

/-!
# Restriction of an electrical network to a connected component

Given an electrical network `N : ElectricalNetwork V` and a base vertex `a : V`, we define the
restriction `N.component a` to the connected component `(N.graph.connectedComponentMk a).supp`
of `a` by reusing `ElectricalNetwork.induce`, and show that it inherits
`IsLocallyFiniteNetwork` and has a connected underlying graph.

## Main definitions

* `TauCeti.ElectricalNetwork.component`: `N.induce (N.graph.connectedComponentMk a).supp`.

## Main results

* `TauCeti.ElectricalNetwork.component_def`: unfolding lemma for `N.component a`.
* `TauCeti.ElectricalNetwork.mem_component_supp_iff`: membership in
  `(N.graph.connectedComponentMk a).supp` is reachability from `a` in `N.graph`.
* `TauCeti.ElectricalNetwork.component_cond`: conductances in `N.component a` agree with `N`.
* `TauCeti.ElectricalNetwork.IsLocallyFiniteNetwork.component`: local finiteness passes to
  `N.component a`.
* `TauCeti.ElectricalNetwork.component_connected`: the graph of `N.component a` is connected.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  §2.2.
-/

public section

namespace TauCeti.ElectricalNetwork

variable {V : Type*} (N : ElectricalNetwork V)

/-- The restriction of `N` to the connected component of `a` in `N.graph`. -/
def component (a : V) : ElectricalNetwork (N.graph.connectedComponentMk a).supp :=
  N.induce (N.graph.connectedComponentMk a).supp

/-- Unfolding lemma for `component`. -/
theorem component_def (a : V) :
    N.component a = N.induce (N.graph.connectedComponentMk a).supp := (rfl)

/-- A vertex `x` lies in the connected component of `a` in `N.graph` iff `a` reaches `x`. -/
theorem mem_component_supp_iff (a x : V) :
    x ∈ (N.graph.connectedComponentMk a).supp ↔ N.graph.Reachable a x := by
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq,
    SimpleGraph.reachable_comm]

/-- Conductances in `N.component a` agree with those in `N`. -/
@[simp]
theorem component_cond (a : V) (x y : (N.graph.connectedComponentMk a).supp) :
    (N.component a).cond x y = N.cond x.val y.val :=
  N.induce_cond _ x y

/-- Local finiteness is inherited by `N.component a`. -/
theorem IsLocallyFiniteNetwork.component {N : ElectricalNetwork V}
    (hlf : N.IsLocallyFiniteNetwork) (a : V) : (N.component a).IsLocallyFiniteNetwork := by
  rw [isLocallyFiniteNetwork_def]
  intro x
  have hsupp : Function.support ((N.component a).cond x) =
      Subtype.val ⁻¹' Function.support (N.cond x.val) := by
    ext y; simp only [Function.mem_support, Set.mem_preimage, component_cond]
  rw [hsupp]
  exact (N.isLocallyFiniteNetwork_def.1 hlf x.val).preimage Subtype.val_injective.injOn

/-- The graph of `N.component a` is connected. -/
theorem component_connected (a : V) : (N.component a).graph.Connected := by
  rw [component, graph_induce]
  exact (N.graph.connectedComponentMk a).connected_toSimpleGraph

end TauCeti.ElectricalNetwork
