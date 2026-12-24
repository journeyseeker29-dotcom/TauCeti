/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.Infinite.Tree
public import TauCeti.Combinatorics.Tree.BranchingNumber
import TauCeti.Combinatorics.ElectricalNetwork.Infinite.NashWilliams

/-!
# Biased networks on trees

The `λ`-biased network of a locally finite plane tree `T` has conductance `λ ^ (-|x|)` on the edge
between a non-root vertex `x` and its parent. For `0 < λ < br T`, where `br T` is the branching
number, its resistance from the root to infinity is finite. On an infinite tree the reciprocal of
this resistance is at most `∑ λ ^ (-|x|)` over every cutset, so the resistance is infinite for
`br T < λ`. These are the electrical parts of the two halves of Lyons's theorem; the random walk is
not treated here.

## Main definitions

* `TauCeti.LocallyFiniteTree.biasedNetwork`: the `λ`-biased network of a locally finite tree.

## Main results

* `TauCeti.LocallyFiniteTree.isLocallyFiniteNetwork_biasedNetwork`: the `λ`-biased network is
  locally finite, for every `λ ≥ 0`.
* `TauCeti.LocallyFiniteTree.exists_flowEnergyToInfty_biasedNetwork_lt_top`: for `0 < λ < br T`,
  the `λ`-biased network has a unit flow of finite energy from the root to infinity.
* `TauCeti.LocallyFiniteTree.resistanceToInfty_biasedNetwork_lt_top`: for `0 < λ < br T`, the
  resistance of the `λ`-biased network from the root to infinity is finite.
* `TauCeti.LocallyFiniteTree.connected_graph_biasedNetwork`: for `0 < λ`, the graph of the
  `λ`-biased network is connected.
* `TauCeti.LocallyFiniteTree.IsCutset.inv_resistanceToInfty_biasedNetwork_le_tsum`: on an infinite
  tree, the reciprocal of the resistance to infinity is at most the sum over a cutset.
* `TauCeti.LocallyFiniteTree.resistanceToInfty_biasedNetwork_eq_top`: on an infinite tree, for
  `br T < λ`, the resistance from the root to infinity is infinite.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  Section 3.2 and Theorem 3.5.
-/

public section

open scoped ENNReal NNReal

namespace TauCeti.LocallyFiniteTree

variable (T : LocallyFiniteTree) {lam : ℝ≥0}

/-- The `λ`-biased network on the vertices of `T`: the edge between a vertex `x ≠ []` and its
parent has conductance `λ ^ (-|x|)`, and other pairs have conductance `0`. For `λ = 0` all
conductances are `0`, since `0⁻¹ = 0`. -/
noncomputable def biasedNetwork (lam : ℝ≥0) : ElectricalNetwork {u : List ℕ // T.IsVertex u} where
  cond x y :=
    if (y.val ≠ [] ∧ y.val.dropLast = x.val) ∨ (x.val ≠ [] ∧ x.val.dropLast = y.val) then
      ((lam : ℝ) ^ max x.val.length y.val.length)⁻¹
    else 0
  symm x y := by simp only [or_comm, max_comm]
  nonneg x y := by split_ifs <;> positivity

/-- The conductance between two vertices of `T` in the `λ`-biased network. -/
theorem biasedNetwork_cond (lam : ℝ≥0) (x y : {u : List ℕ // T.IsVertex u}) :
    (T.biasedNetwork lam).cond x y =
      if (y.val ≠ [] ∧ y.val.dropLast = x.val) ∨ (x.val ≠ [] ∧ x.val.dropLast = y.val) then
        ((lam : ℝ) ^ max x.val.length y.val.length)⁻¹
      else 0 := (rfl)

/-- The `λ`-biased network of a locally finite tree is locally finite, for every `λ ≥ 0`. -/
theorem isLocallyFiniteNetwork_biasedNetwork (lam : ℝ≥0) :
    (T.biasedNetwork lam).IsLocallyFiniteNetwork := by
  refine (ElectricalNetwork.isLocallyFiniteNetwork_def _).2 fun x ↦
    ((T.finite_setOf_isVertex_length_le (x.val.length + 1)).preimage
      Subtype.val_injective.injOn).subset fun y hy ↦ ⟨y.property, ?_⟩
  by_contra h
  refine hy ?_
  rw [biasedNetwork_cond, ite_eq_right]
  rintro (⟨-, h1⟩ | ⟨-, h1⟩) <;>
  · have := congrArg List.length h1
    rw [List.length_dropLast] at this
    omega

variable {T}

/-- **Finite energy below the branching number**: for `0 < λ < br T`, the `λ`-biased network of a
locally finite tree `T` has a unit flow of finite energy from the root to infinity. -/
theorem exists_flowEnergyToInfty_biasedNetwork_lt_top (hlam : 0 < lam)
    (hbr : (lam : ℝ≥0∞) < T.branchingNumber) :
    ∃ Θ, (T.biasedNetwork lam).IsUnitFlowToInfty ⟨[], isVertex_nil⟩ Θ ∧
      (T.biasedNetwork lam).flowEnergyToInfty Θ < ⊤ := by
  obtain ⟨t, hlt, ht⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hbr
  rw [ENNReal.coe_lt_coe] at hlt
  have ht0 : 0 < t := hlam.trans hlt
  obtain ⟨θ, hθ, hs, hle⟩ := exists_isFlow_of_lt_branchingNumber ht0 ht
  let c (x : List ℕ) : ℝ≥0 := (lam ^ x.length)⁻¹
  have hc (x : List ℕ) : c x ≠ 0 := inv_ne_zero (pow_ne_zero _ hlam.ne')
  obtain ⟨Θ, hΘ, hE⟩ := hθ.exists_isUnitFlowToInfty_and_flowEnergyToInfty_eq (c := c) hs
    (N := T.biasedNetwork lam) (fun x y j h ↦ by simp [c, biasedNetwork_cond, h])
    fun x _ _ h ↦ absurd h (hc x)
  -- `θ x ≤ (λ / t) ^ |x| * c x`, and `∑ (λ / t) ^ n` converges.
  have hw (n : ℕ) : (t ^ n)⁻¹ = (lam / t) ^ n * (lam ^ n)⁻¹ := by
    have := hlam.ne'
    rw [div_pow]
    field_simp
  have hsum : ∑' n, (((lam / t) ^ n : ℝ≥0) : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.tsum_coe_ne_top_iff_summable.2 (NNReal.summable_geometric ((div_lt_one ht0).2 hlt))
  have hfin := (hθ.tsum_sq_div_le_tsum_mul_strength (w := fun n ↦ (lam / t) ^ n) (c := c)
    fun x hx hx0 ↦ (hle x hx hx0).trans_eq (hw x.length)).trans_lt
      (ENNReal.mul_lt_top hsum.lt_top ENNReal.coe_lt_top)
  refine ⟨Θ, hΘ, ?_⟩
  rw [hE]
  exact ENNReal.div_lt_top hfin.ne (by simp [hs.ne'])

/-- **Finite resistance below the branching number**: for `0 < λ < br T`, the resistance of the
`λ`-biased network of a locally finite tree `T` from the root to infinity is finite. -/
theorem resistanceToInfty_biasedNetwork_lt_top (hlam : 0 < lam)
    (hbr : (lam : ℝ≥0∞) < T.branchingNumber) :
    (T.biasedNetwork lam).resistanceToInfty ⟨[], isVertex_nil⟩ < ⊤ := by
  obtain ⟨Θ, hΘ, hE⟩ := exists_flowEnergyToInfty_biasedNetwork_lt_top hlam hbr
  exact (ElectricalNetwork.resistanceToInfty_le_flowEnergyToInfty
    (T.isLocallyFiniteNetwork_biasedNetwork lam) hΘ).trans_lt hE

/-- For `0 < λ`, the graph of the `λ`-biased network of a locally finite tree is connected. -/
theorem connected_graph_biasedNetwork (hlam : 0 < lam) :
    (T.biasedNetwork lam).graph.Connected := by
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨⟨[], isVertex_nil⟩, ?_⟩
  rintro ⟨u, hu⟩
  induction u using List.reverseRecOn with
  | nil => exact .rfl
  | append_singleton u j ih =>
    exact (ih hu.of_append).trans
      (ElectricalNetwork.reachable_of_cond_pos _ (by simp [biasedNetwork_cond, hlam]))

open scoped Classical in
/-- Let `0 < λ`, and let `x` have no prefix in `C` and `y` have one. If `x` and `y` are joined in the
`λ`-biased network, then `y` is a child of `x` and lies in `C`, and the conductance is
`λ ^ (-|y|)`. -/
private theorem ofReal_biasedNetwork_cond_le (hlam : 0 < lam) {C : Set (List ℕ)}
    {x y : {u // T.IsVertex u}} (hx : ∀ u ∈ C, ¬u <+: x.val) (hy : ∃ u ∈ C, u <+: y.val) :
    ENNReal.ofReal ((T.biasedNetwork lam).cond x y) ≤
      if ∃ j, y.val = x.val ++ [j] then
        C.indicator (fun u ↦ (lam : ℝ≥0∞)⁻¹ ^ u.length) y.val else 0 := by
  obtain ⟨u, hu, huy⟩ := hy
  by_cases h : ∃ j, y.val = x.val ++ [j]
  · have ⟨j, hj⟩ := h
    obtain rfl : u = y.val := by
      rw [hj, List.prefix_concat_iff] at huy
      exact (huy.resolve_right (hx u hu)).trans hj.symm
    have hc : (T.biasedNetwork lam).cond x y = ((lam ^ y.val.length)⁻¹ : ℝ≥0) := by
      simp [biasedNetwork_cond, hj]
    rw [hc, ENNReal.ofReal_coe_nnreal, ENNReal.coe_inv (pow_ne_zero _ hlam.ne')]
    simp [h, hu, ENNReal.inv_pow]
  · rw [biasedNetwork_cond, ite_eq_right]
    · simp
    rintro (⟨h0, h1⟩ | ⟨-, h1⟩)
    · exact h ((exists_eq_append_singleton_iff h0).2 (Subtype.ext h1.symm))
    · exact hx u hu (huy.trans (h1 ▸ List.dropLast_prefix _))

/-- **The cutset bound**: on an infinite locally finite tree, for every `λ ≥ 0` and every cutset
`C`, finite or not, the reciprocal of the resistance of the `λ`-biased network from the root to
infinity is at most the sum of `λ ^ (-|x|)` over `x ∈ C`, computed in `[0, ∞]`. -/
theorem IsCutset.inv_resistanceToInfty_biasedNetwork_le_tsum {C : Set (List ℕ)}
    (hC : T.IsCutset C) (hT : ¬T.IsFinite) (lam : ℝ≥0) :
    ((T.biasedNetwork lam).resistanceToInfty ⟨[], isVertex_nil⟩)⁻¹ ≤
      ∑' x : C, (lam : ℝ≥0∞)⁻¹ ^ (x : List ℕ).length := by
  classical
  obtain rfl | hlam := eq_zero_or_pos lam
  · obtain ⟨r, hr⟩ := (exists_isRay_iff T).2 hT
    obtain ⟨n, hn⟩ := hC.exists_apply_mem hr
    exact le_top.trans_eq (tsum_eq_top_of_eq_top ⟨⟨_, hn⟩, by simp [hC.ne_nil hn]⟩).symm
  have : Infinite {u // T.IsVertex u} := Set.infinite_coe_iff.2 (isFinite_iff.not.1 hT)
  -- `S` is the set of vertices above `C`.
  obtain ⟨S, hS⟩ : ∃ S : Finset {u // T.IsVertex u}, ∀ x, x ∈ S ↔ ∀ u ∈ C, ¬u <+: x.val := by
    obtain ⟨n, hn⟩ := hC.exists_level
    refine Set.Finite.exists_finset (s := {x | ∀ u ∈ C, ¬u <+: x.val})
      (((T.finite_setOf_isVertex_length_le n).preimage
        Subtype.val_injective.injOn).subset fun x hx ↦ ⟨x.property, ?_⟩)
    by_contra! h
    obtain ⟨k, -, -, hk⟩ := hn _ (x.property.of_prefix (List.take_prefix n _)) (by simp [h.le])
    exact hx _ hk ((List.take_prefix _ _).trans (List.take_prefix _ _))
  have hwired := ElectricalNetwork.connected_wired (connected_graph_biasedNetwork hlam).preconnected
    (fun x : S ↦ (ElectricalNetwork.isLocallyFiniteNetwork_def _).1
      (T.isLocallyFiniteNetwork_biasedNetwork lam) x) S.exists_notMem
  let G : List ℕ → ℝ≥0∞ := C.indicator fun u ↦ (lam : ℝ≥0∞)⁻¹ ^ u.length
  -- The conductance of an edge leaving `S` is at most `A x y`.
  let A (x y : {u // T.IsVertex u}) : ℝ≥0∞ := if ∃ j, y.val = x.val ++ [j] then G y.val else 0
  calc ((T.biasedNetwork lam).resistanceToInfty ⟨[], isVertex_nil⟩)⁻¹
      ≤ ∑ x ∈ S, ∑' y : ↥((S : Set {u // T.IsVertex u})ᶜ),
          ENNReal.ofReal ((T.biasedNetwork lam).cond x y) :=
        ElectricalNetwork.inv_resistanceToInfty_le_sum_tsum_cond hwired.preconnected
          ((hS _).2 fun u hu h ↦ hC.ne_nil hu (List.prefix_nil.1 h))
    _ ≤ ∑ x ∈ S, ∑' y : ↥((S : Set {u // T.IsVertex u})ᶜ), A x y := by
        gcongr with x hx y
        exact ofReal_biasedNetwork_cond_le hlam ((hS x).1 hx) (by simpa [hS] using y.property)
    _ ≤ ∑ x ∈ S, ∑' y, A x y :=
        Finset.sum_le_sum fun x _ ↦ tsum_comp_le_tsum_of_injective Subtype.val_injective (A x)
    _ ≤ ∑' x, ∑' y, A x y := sum_le_tsum S
    _ = ∑' y : {u // T.IsVertex u ∧ u ≠ []}, G y.val :=
        tsum_tsum_ite_exists_eq_append_singleton G
    _ ≤ ∑' u, G u := tsum_comp_le_tsum_of_injective Subtype.val_injective G
    _ = _ := (tsum_subtype _ _).symm

/-- **Infinite resistance above the branching number**: on an infinite locally finite tree, if
`br T < λ`, then the resistance of the `λ`-biased network from the root to infinity is infinite. -/
theorem resistanceToInfty_biasedNetwork_eq_top (hT : ¬T.IsFinite)
    (hbr : T.branchingNumber < lam) :
    (T.biasedNetwork lam).resistanceToInfty ⟨[], isVertex_nil⟩ = ⊤ := by
  rw [← ENNReal.inv_eq_zero]
  by_contra h0
  rw [branchingNumber_def] at hbr
  exact hbr.not_ge (le_sSup ((pos_iff_ne_zero.2 h0).trans_le (le_iInf₂ fun C hC ↦
    hC.inv_resistanceToInfty_biasedNetwork_le_tsum hT lam)))

end TauCeti.LocallyFiniteTree
