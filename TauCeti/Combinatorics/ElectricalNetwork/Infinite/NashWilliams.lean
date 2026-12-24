/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.Infinite.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.Combinatorics.ElectricalNetwork.Energy
import TauCeti.Combinatorics.SimpleGraph.Ray

/-!
# Cutsets of infinite electrical networks

Two facts about cutsets for the Nash-Williams criterion on infinite electrical networks. In a
locally finite network whose reachable component at a vertex `a` is infinite, every finite cutset
meeting each infinite simple (injective) path from `a` carries strictly positive total conductance.
For a finite set `S` of vertices containing `a` whose wired network is preconnected, `1 / R(a ↔ ∞)`
is at most the total conductance of the pairs leaving `S`; this is the Nash-Williams inequality for
one cutset, the edge boundary of `S`.

## Main results

* `TauCeti.ElectricalNetwork.sum_edgeCond_pos_of_cut`: in a locally finite network whose reachable
  component at `a` is infinite, a finite set of unordered pairs meeting every infinite simple
  (injective) path from `a` has strictly positive total conductance.
* `TauCeti.ElectricalNetwork.inv_resistanceToInfty_le_sum_tsum_cond`: if `a ∈ S` and the wired
  network of the finite set `S` is preconnected, then `1 / R(a ↔ ∞)` is at most the sum of the
  conductances from `S` to its complement.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  Section 2.5.
-/

public section

open scoped ENNReal

namespace TauCeti.ElectricalNetwork

variable {V : Type*}

/-- Every finite set of unordered pairs meeting each infinite simple (injective) path from `a`
has strictly positive total conductance in a locally finite network whose component at `a` is
infinite. -/
theorem sum_edgeCond_pos_of_cut {N : ElectricalNetwork V} (hlf : N.IsLocallyFiniteNetwork)
    {a : V} (hinf : {v | N.graph.Reachable a v}.Infinite) {cut : Finset (Sym2 V)}
    (hcut : ∀ p : ℕ → V, p 0 = a → Function.Injective p →
      (∀ n, N.graph.Adj (p n) (p (n + 1))) → ∃ n, s(p n, p (n + 1)) ∈ cut) :
    0 < ∑ e ∈ cut, N.edgeCond e := by
  obtain ⟨p, hp0, hpinj, hpadj⟩ := N.graph.exists_ray_of_infinite_reachable hlf.finite_adj hinf
  obtain ⟨n, hn⟩ := hcut p hp0 hpinj hpadj
  exact Finset.sum_pos' (fun e _ => N.edgeCond_nonneg e)
    ⟨_, hn, N.edgeCond_pos_of_mem_edgeSet (N.graph.mem_edgeSet.2 (hpadj n))⟩

/-- **The boundary bound**: if `S` is a finite set of vertices containing `a` whose wired network is
preconnected, then `1 / R(a ↔ ∞)` is at most the total conductance `∑ c x y` over `x ∈ S` and
`y ∉ S`, computed in `[0, ∞]`. The network need not be locally finite. -/
theorem inv_resistanceToInfty_le_sum_tsum_cond {N : ElectricalNetwork V} {S : Finset V}
    (hc : (N.wired S).graph.Preconnected) {a : V} (ha : a ∈ S) :
    (N.resistanceToInfty a)⁻¹ ≤
      ∑ x ∈ S, ∑' y : ↥((S : Set V)ᶜ), ENNReal.ofReal (N.cond x y) := by
  classical
  have hne : some (⟨a, ha⟩ : S) ≠ none := Option.some_ne_none _
  calc (N.resistanceToInfty a)⁻¹
      ≤ (ENNReal.ofReal (N.wiredResistance S a))⁻¹ :=
        ENNReal.inv_le_inv.2 (N.ofReal_wiredResistance_le_resistanceToInfty S a)
    _ = ENNReal.ofReal ((N.wired S).effResistance (some ⟨a, ha⟩) none)⁻¹ := by
        rw [N.wiredResistance_of_mem ha,
          ENNReal.ofReal_inv_of_pos ((N.wired S).effResistance_pos hc hne)]
    -- Dirichlet's principle for the potential `1` on `S` and `0` at the merged vertex.
    _ ≤ ENNReal.ofReal (∑ x : S, (N.wired S).cond (some x) none) := by
        refine ENNReal.ofReal_le_ofReal (((N.wired S).isLeast_dirichletEnergy hc hne).2
          ⟨fun o => o.elim 0 fun _ => 1, ⟨rfl, rfl⟩, ?_⟩)
        simp [dirichletEnergy_def, Fintype.sum_option]
    _ = ∑ x : S, ENNReal.ofReal ((N.wired S).cond (some x) none) :=
        ENNReal.ofReal_sum_of_nonneg fun _ _ => (N.wired S).nonneg _ _
    _ ≤ ∑ x : S, ∑' y : ↥((S : Set V)ᶜ), ENNReal.ofReal (N.cond x y) := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [wired_cond_some_none, ← finsum_set_coe_eq_finsum_mem]
        by_cases h : (Function.support fun y : ↥((S : Set V)ᶜ) => N.cond x y).Finite
        · rw [← tsum_eq_finsum (L := SummationFilter.unconditional _) h,
            ENNReal.ofReal_tsum_of_nonneg (fun _ => N.nonneg _ _) (summable_of_hasFiniteSupport h)]
        · simp [finsum_of_infinite_support h]
    _ = _ := Finset.sum_coe_sort S fun x => ∑' y : ↥((S : Set V)ᶜ), ENNReal.ofReal (N.cond x y)

end TauCeti.ElectricalNetwork
