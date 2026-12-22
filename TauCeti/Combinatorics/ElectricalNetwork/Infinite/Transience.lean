/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.Infinite.RandomWalk

/-!
# Restriction of an electrical network to a connected component

Given an electrical network `N : ElectricalNetwork V` and a base vertex `a : V`, we define the
restriction `N.component a` to the connected component `{x : V // N.graph.Reachable a x}` of `a`
and show that it inherits local finiteness, is connected, and preserves vertex weights.

## Main definitions

* `TauCeti.ElectricalNetwork.component`: the restriction of `N` to the connected component of
  `a` in `N.graph`.

## Main results

* `TauCeti.ElectricalNetwork.IsLocallyFinite.component`: local finiteness passes to
  `N.component a`.
* `TauCeti.ElectricalNetwork.component_connected`: the graph of `N.component a` is connected.
* `TauCeti.ElectricalNetwork.component_vertexWeight`: vertex weights in `N.component a` agree
  with those in `N`.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  §2.2.
-/

public section

namespace TauCeti.ElectricalNetwork

variable {V : Type*} (N : ElectricalNetwork V)

/-! ### Restriction to a connected component -/

/-- The restriction of `N` to the connected component of `a` in `N.graph`. -/
def component (a : V) : ElectricalNetwork {x : V // N.graph.Reachable a x} where
  cond x y := N.cond x.val y.val
  symm x y := N.symm x.val y.val
  nonneg x y := N.nonneg x.val y.val

/-- Conductances in `N.component a` agree with those in `N`. -/
@[simp]
theorem component_cond (a : V) (x y : {x : V // N.graph.Reachable a x}) :
    (N.component a).cond x y = N.cond x.val y.val := (rfl)

/-- Local finiteness is inherited by `N.component a`. -/
theorem IsLocallyFinite.component {N : ElectricalNetwork V}
    (hlf : N.IsLocallyFinite) (a : V) : (N.component a).IsLocallyFinite := by
  rw [isLocallyFinite_def]
  intro x
  have hsupp : Function.support ((N.component a).cond x) =
      Subtype.val ⁻¹' Function.support (N.cond x.val) := by
    ext y; simp only [Function.mem_support, Set.mem_preimage, component_cond]
  rw [hsupp]
  exact (N.isLocallyFinite_def.1 hlf x.val).preimage Subtype.val_injective.injOn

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
        rw [graph_adj, component_cond]
        have h := N.graph_adj.1 hst
        exact ⟨fun hEq => h.1 (congrArg Subtype.val hEq), h.2⟩
      exact hadj.reachable.trans (ihq ht)
  have hreach : ∀ x : {x : V // N.graph.Reachable a x},
      (N.component a).graph.Reachable ⟨a, .refl a⟩ x := fun ⟨x, hx⟩ =>
    let ⟨p⟩ := hx; hwalk a x (.refl a) p
  exact { preconnected := fun x y => (hreach x).symm.trans (hreach y), nonempty := ⟨⟨a, .refl a⟩⟩ }

/-- The vertex weight in `N.component a` equals the vertex weight in `N`. -/
theorem component_vertexWeight (a : V) (x : {x : V // N.graph.Reachable a x}) :
    (N.component a).vertexWeight x = N.vertexWeight x.val := by
  simp only [vertexWeight_def, component_cond]
  rw [finsum_subtype_eq_finsum_cond (f := fun y => N.cond x.val y)]
  refine finsum_congr fun y => ?_
  by_cases hy : N.graph.Reachable a y
  · simp [hy]
  · have hc0 : N.cond x.val y = 0 := by
      by_contra hne
      exact hy (x.property.trans (N.reachable_of_cond_pos ((N.nonneg x.val y).lt_of_ne' hne)))
    simp [hy, hc0]

end TauCeti.ElectricalNetwork
