/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.Infinite.Current
public import TauCeti.Combinatorics.Tree.MaxFlowMinCut
import Mathlib.Tactic.LinearCombination

/-!
# Tree flows as unit flows to infinity

Let a network on the vertices of a locally finite plane tree `T` have conductance `c y` on the edge
from the parent of `y` to `y`. A flow on `T` of positive strength that vanishes where `c` does,
divided by its strength, is a unit flow from the root to infinity in the network. Its energy is the
tree energy `∑ θ(x)² / c(x)` over the non-root vertices, divided by the square of the strength.

## Main results

* `TauCeti.LocallyFiniteTree.IsFlow.exists_isUnitFlowToInfty_and_flowEnergyToInfty_eq`: a flow of
  positive strength that vanishes where the conductance does gives a unit flow from the root to
  infinity, with its energy.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  Sections 2.5 and 3.2.
-/

public section

open scoped ENNReal NNReal

namespace TauCeti.LocallyFiniteTree

variable {T : LocallyFiniteTree}

/-- **A tree flow is a unit flow to infinity.** Let `N` be a network on the vertices of `T` with
conductance `c y` between each non-root vertex `y` and its parent, and let `θ` be a flow on `T` of
positive strength that vanishes at the non-root vertices where `c` does. Then `N` has a unit flow
from the root to infinity whose energy is `∑ θ(x)² / c(x)` over the non-root vertices `x`, divided
by the square of the strength of `θ`. The energy is computed in `[0, ∞]`, where `0 / 0 = 0`. -/
theorem IsFlow.exists_isUnitFlowToInfty_and_flowEnergyToInfty_eq {θ c : List ℕ → ℝ≥0}
    (hθ : T.IsFlow θ) (hs : 0 < T.strength θ) {N : ElectricalNetwork {u // T.IsVertex u}}
    (hN : ∀ (x y : {u // T.IsVertex u}) (j : ℕ), y.val = x.val ++ [j] → N.cond x y = c y.val)
    (hc : ∀ x, T.IsVertex x → x ≠ [] → c x = 0 → θ x = 0) :
    ∃ Θ, N.IsUnitFlowToInfty ⟨[], isVertex_nil⟩ Θ ∧ N.flowEnergyToInfty Θ =
      (∑' x : {u // T.IsVertex u ∧ u ≠ []}, (θ x.val : ℝ≥0∞) ^ 2 / c x.val) /
        (T.strength θ : ℝ≥0∞) ^ 2 := by
  classical
  -- `a y x` is `θ y` if `y` is a child of `x`; the unit flow is `(a y x - a x y) / strength θ`
  let a (y x : {u // T.IsVertex u}) : ℝ := if ∃ j, y.val = x.val ++ [j] then (θ y.val : ℝ) else 0
  have hsq (x y) : (N.cond x y = 0 → a y x = 0) ∧ ENNReal.ofReal (a y x ^ 2 / N.cond x y) =
      if ∃ j, y.val = x.val ++ [j] then (θ y.val : ℝ≥0∞) ^ 2 / c y.val else 0 := by
    by_cases h : ∃ j, y.val = x.val ++ [j]
    · have ⟨j, hj⟩ := h
      have h0 := hc y.val y.property (by simp [hj])
      simp only [a, ite_eq_left h, hN x y j hj, NNReal.coe_eq_zero]
      refine ⟨h0, ?_⟩
      obtain hcy | hcy := eq_zero_or_pos (c y.val)
      · simp [hcy, h0 hcy]
      · simp [ENNReal.ofReal_div_of_pos (NNReal.coe_pos.2 hcy), ENNReal.ofReal_pow]
    · simp [a, h]
  have hmul (x y) : a y x * a x y = 0 := by
    by_cases h : ∃ j, y.val = x.val ++ [j]
    · obtain ⟨j, hj⟩ := h
      simp [a, hj]
    · simp [a, h]
  have hfin (x : {u // T.IsVertex u}) :=
    hasFiniteSupport_ite_exists_eq_append_singleton (fun u ↦ (θ u : ℝ)) x
  have hrow (x : {u // T.IsVertex u}) :=
    finsum_ite_exists_eq_append_singleton (fun u ↦ (θ u : ℝ)) x
  refine ⟨(T.strength θ : ℝ)⁻¹ • fun x y ↦ a y x - a x y, ⟨fun x y ↦ ?_, fun x y h ↦ ?_,
    fun x hx ↦ ?_, ?_⟩, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    ring
  · simp [(hsq x y).1 h, (hsq y x).1 (N.symm x y ▸ h)]
  · have hx0 : x.val ≠ [] := fun h ↦ hx (Subtype.ext h)
    obtain ⟨p, hp⟩ : ∃ p : {u // T.IsVertex u}, ∀ y : {u // T.IsVertex u},
        (∃ j, x.val = y.val ++ [j]) ↔ y = p := ⟨_, fun _ ↦ exists_eq_append_singleton_iff hx0⟩
    simp only [Pi.smul_apply, ← smul_finsum]
    rw [finsum_sub_distrib (hfin x) ((Set.finite_singleton p).subset (by simp [a, hp])),
      hrow x, finsum_eq_single _ p (by simp +contextual [a, hp]),
      ← NNReal.coe_sum, ← hθ.apply_eq_sum x.property hx0]
    simp [a, hp]
  · have h0 (y) : a ⟨[], isVertex_nil⟩ y = 0 := by simp [a]
    simp only [Pi.smul_apply, ← smul_finsum, h0, sub_zero]
    rw [hrow, ← NNReal.coe_sum, ← rootDegree_eq]
    simp [← strength_eq, hs.ne']
  · have hE (x y) : ENNReal.ofReal ((a y x - a x y) ^ 2 / N.cond x y) =
        ENNReal.ofReal (a y x ^ 2 / N.cond x y) + ENNReal.ofReal (a x y ^ 2 / N.cond y x) := by
      have h : (a y x - a x y) ^ 2 = a y x ^ 2 + a x y ^ 2 := by linear_combination -2 * hmul x y
      rw [h, N.symm y x, add_div, ENNReal.ofReal_add
        (div_nonneg (sq_nonneg _) (N.nonneg _ _)) (div_nonneg (sq_nonneg _) (N.nonneg _ _))]
    -- each non-root vertex is counted once as a child and once as the first vertex of the pair
    have hchild := tsum_tsum_ite_exists_eq_append_singleton (T := T) fun u ↦ (θ u : ℝ≥0∞) ^ 2 / c u
    have hscale : ENNReal.ofReal ((T.strength θ : ℝ)⁻¹ ^ 2) = ((T.strength θ : ℝ≥0∞) ^ 2)⁻¹ := by
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (NNReal.coe_pos.2 hs),
        ENNReal.ofReal_coe_nnreal, ENNReal.inv_pow]
    rw [ElectricalNetwork.flowEnergyToInfty_smul, ElectricalNetwork.flowEnergyToInfty_def]
    simp only [hE, (hsq _ _).2, tsum_add]
    rw [hchild, tsum_comm.trans hchild, hscale]
    rw [ENNReal.add_div, ENNReal.add_halves, mul_comm, ← div_eq_mul_inv]

end TauCeti.LocallyFiniteTree
