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
restriction `N.component a` to the connected component `{x : V | N.graph.Reachable a x}` of `a`
by reusing `ElectricalNetwork.induce`, and show that it inherits `IsLocallyFiniteNetwork` and
has a connected underlying graph.

## Main definitions

* `TauCeti.ElectricalNetwork.component`: `N.induce {x : V | N.graph.Reachable a x}`.

## Main results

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
def component (a : V) : ElectricalNetwork {x : V | N.graph.Reachable a x} :=
  N.induce {x : V | N.graph.Reachable a x}

/-- Conductances in `N.component a` agree with those in `N`. -/
@[simp]
theorem component_cond (a : V) (x y : {x : V | N.graph.Reachable a x}) :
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
  have hwalk : ∀ (y z : V) (hy : N.graph.Reachable a y) (q : N.graph.Walk y z),
      (N.component a).graph.Reachable ⟨y, hy⟩ ⟨z, hy.trans q.reachable⟩ := by
    intro y z hy q
    induction q with
    | nil => exact .refl _
    | @cons s t r hst q' ihq =>
      have ht : N.graph.Reachable a t := hy.trans hst.reachable
      have hadj : (N.component a).graph.Adj ⟨s, hy⟩ ⟨t, ht⟩ := by
        rw [component, graph_induce, SimpleGraph.induce_adj]
        exact hst
      exact hadj.reachable.trans (ihq ht)
  have hreach : ∀ x : {x : V | N.graph.Reachable a x},
      (N.component a).graph.Reachable ⟨a, .refl a⟩ x := fun ⟨x, hx⟩ =>
    let ⟨p⟩ := hx; hwalk a x (.refl a) p
  exact { preconnected := fun x y => (hreach x).symm.trans (hreach y), nonempty := ⟨⟨a, .refl a⟩⟩ }

end TauCeti.ElectricalNetwork
