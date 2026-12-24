/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.Infinite.Basic
public import TauCeti.Combinatorics.Tree.BranchingNumber
import TauCeti.Combinatorics.ElectricalNetwork.Energy

/-!
# Biased networks on trees and the branching number

On an infinite locally finite plane tree `T`, the `λ`-biased network puts conductance `λ ^ (-|x|)`
on the edge between a non-root vertex `x` and its parent. This file bounds its resistance from the
root to infinity below by cutset sums, and shows that the resistance is infinite when `λ` exceeds
the branching number of `T`, the electrical half of the recurrence part of Lyons's theorem.

## Main definitions

* `TauCeti.LocallyFiniteTree.biasedNetwork`: the `λ`-biased network of a locally finite tree.

## Main results

* `TauCeti.LocallyFiniteTree.isLocallyFiniteNetwork_biasedNetwork`: this network is locally finite.
* `TauCeti.LocallyFiniteTree.IsCutset.inv_tsum_le_resistanceToInfty`: the cutset bound.
* `TauCeti.LocallyFiniteTree.resistanceToInfty_biasedNetwork_eq_top`: infinite resistance above the
  branching number.

## References

* R. Lyons, *Random walks and percolation on trees*, Ann. Probab. 18 (1990), 931–958.
* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  Theorem 3.5.
-/

public section

open scoped ENNReal NNReal

namespace TauCeti.LocallyFiniteTree

variable (T : LocallyFiniteTree)

/-- The `λ`-biased network on the vertices of `T`: the edge between a vertex `x ≠ []` and its parent
has conductance `λ ^ (-|x|)`, and other pairs have conductance `0`. For `λ = 0` all conductances are
`0`, since `0⁻¹ = 0`. -/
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

/-- The `λ`-biased network of a locally finite tree is locally finite, for every `λ`. -/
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

variable {T} {lam : ℝ≥0} {S : Finset {u : List ℕ // T.IsVertex u}}

/-- If `λ > 0` and `S` is a finite prefix-closed set of vertices of an infinite tree, then the wired
network of `S` is preconnected. -/
private theorem preconnected_wired (hT : ¬T.IsFinite) (hlam : 0 < lam)
    (hS : ∀ x ∈ S, ∀ y : {u : List ℕ // T.IsVertex u}, y.val <+: x.val → y ∈ S) :
    ((T.biasedNetwork lam).wired S).graph.Preconnected := by
  let φ (x : {u : List ℕ // T.IsVertex u}) : Option S := if hx : x ∈ S then some ⟨x, hx⟩ else none
  have key (u : List ℕ) : ∀ hu : T.IsVertex u, ((T.biasedNetwork lam).wired S).graph.Reachable
      (φ ⟨[], isVertex_nil⟩) (φ ⟨u, hu⟩) := by
    induction u using List.reverseRecOn with
    | nil => exact fun _ ↦ .rfl
    | append_singleton u j ih =>
      intro hj
      have hc : 0 < (T.biasedNetwork lam).cond ⟨u, hj.of_append⟩ ⟨u ++ [j], hj⟩ := by
        simp only [biasedNetwork_cond, List.dropLast_concat]
        simp [hlam]
      refine (ih hj.of_append).trans ?_
      by_cases h1 : (⟨u, hj.of_append⟩ : {u : List ℕ // T.IsVertex u}) ∈ S
      · refine ElectricalNetwork.reachable_of_cond_pos _ ?_
        by_cases h2 : (⟨u ++ [j], hj⟩ : {u : List ℕ // T.IsVertex u}) ∈ S
        · simpa [φ, h1, h2] using hc
        · simp only [φ, h1, h2, ↓reduceDIte, ElectricalNetwork.wired_cond_some_none]
          exact finsum_cond_pos (fun _ _ ↦ ElectricalNetwork.nonneg _ _ _) ⟨_, h2, hc⟩
            ((ElectricalNetwork.isLocallyFiniteNetwork_def _ |>.1 (T.isLocallyFiniteNetwork_biasedNetwork lam) _).subset Set.inter_subset_left)
      · have h2 : (⟨u ++ [j], hj⟩ : {u : List ℕ // T.IsVertex u}) ∉ S :=
          fun h ↦ h1 (hS _ h _ (List.prefix_append _ _))
        simp only [φ, h1, h2, ↓reduceDIte]
        rfl
  have hall (o : Option S) :
      ((T.biasedNetwork lam).wired S).graph.Reachable (φ ⟨[], isVertex_nil⟩) o := by
    obtain _ | x := o
    · have : Infinite {u : List ℕ // T.IsVertex u} := Set.infinite_coe_iff.2 (isFinite_iff.not.1 hT)
      obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset S
      simpa [φ, hy] using key y.val y.property
    · simpa [φ] using key x.val.val x.val.property
  exact fun a b ↦ (hall a).symm.trans (hall b)

/-- If `λ > 0`, `S` is a finite prefix-closed set of vertices of `T`, and every child outside `S` of
a vertex in `S` lies in `C`, then the conductance leaving `S` is at most the sum of `λ ^ (-|x|)` over
`x ∈ C`. -/
private theorem sum_ofReal_finsum_cond_le (hlam : 0 < lam) {C : Set (List ℕ)}
    (hS : ∀ x ∈ S, ∀ y : {u : List ℕ // T.IsVertex u}, y.val <+: x.val → y ∈ S)
    (hC : ∀ x ∈ S, ∀ y ∉ S, y.val ≠ [] → y.val.dropLast = x.val → y.val ∈ C) :
    ∑ x : S, ENNReal.ofReal (∑ᶠ y ∈ (↑S : Set {u : List ℕ // T.IsVertex u})ᶜ,
      (T.biasedNetwork lam).cond x y) ≤ ∑' x : C, (lam : ℝ≥0∞)⁻¹ ^ (x : List ℕ).length := by
  let G : List ℕ → ℝ≥0∞ := C.indicator fun u ↦ (lam : ℝ≥0∞)⁻¹ ^ u.length
  let H (x y : {u : List ℕ // T.IsVertex u}) : ℝ≥0∞ := if y.val.dropLast = x.val then G y.val else 0
  have hrow (x : S) : ENNReal.ofReal (∑ᶠ y ∈ (↑S : Set {u : List ℕ // T.IsVertex u})ᶜ,
      (T.biasedNetwork lam).cond x y) ≤ ∑' y, H x y := by
    have hfin : Function.HasFiniteSupport ((↑S : Set {u : List ℕ // T.IsVertex u})ᶜ.indicator
        ((T.biasedNetwork lam).cond x)) :=
      (ElectricalNetwork.isLocallyFiniteNetwork_def _ |>.1 (T.isLocallyFiniteNetwork_biasedNetwork lam) x).subset (by simp)
    rw [finsum_mem_def, ← tsum_eq_finsum (L := SummationFilter.unconditional _) hfin,
      ENNReal.ofReal_tsum_of_nonneg (fun y ↦ Set.indicator_nonneg
        (fun _ _ ↦ ElectricalNetwork.nonneg _ _ _) y) (summable_of_hasFiniteSupport hfin)]
    refine tsum_le_tsum fun y ↦ ?_
    by_cases hy : y ∈ S
    · simp [hy]
    rw [Set.indicator_of_mem (by simpa using hy), biasedNetwork_cond]
    split_ifs with h
    · obtain ⟨h0, h1⟩ | ⟨-, h1⟩ := h
      · have hl : max x.val.val.length y.val.length = y.val.length := by simp [← h1]
        simp only [H, h1, ↓reduceIte, G, Set.indicator_of_mem (hC x x.property y hy h0 h1), hl]
        rw [← NNReal.coe_pow, ← NNReal.coe_inv, ENNReal.ofReal_coe_nnreal,
          ENNReal.coe_inv (pow_ne_zero _ hlam.ne'), ENNReal.coe_pow, ENNReal.inv_pow]
      · exact absurd (hS x x.property y (h1 ▸ List.dropLast_prefix _)) hy
    · simp
  calc _ ≤ ∑ x : S, ∑' y, H x y := Finset.sum_le_sum fun x _ ↦ hrow x
    _ = ∑ x ∈ S, ∑' y, H x y := Finset.sum_coe_sort S fun x ↦ ∑' y, H x y
    _ ≤ ∑' x, ∑' y, H x y := sum_le_tsum S
    _ = ∑' y, ∑' x, H x y := tsum_comm
    _ = ∑' y : {u : List ℕ // T.IsVertex u}, G y.val := by
      refine tsum_congr fun y ↦ ?_
      rw [tsum_eq_single ⟨y.val.dropLast, y.property.of_prefix y.val.dropLast_prefix⟩]
      · simp [H]
      · exact fun x hx ↦ ite_eq_right fun h ↦ hx (Subtype.ext h.symm)
    _ ≤ ∑' u, G u := tsum_comp_le_tsum_of_injective Subtype.val_injective G
    _ = _ := (tsum_subtype _ _).symm

/-- **The cutset bound on a tree**: on an infinite locally finite tree, for every `λ` and every
cutset `C`, finite or not, the resistance of the `λ`-biased network from the root to infinity is at
least the reciprocal of the sum of `λ ^ (-|x|)` over `x ∈ C`. -/
theorem IsCutset.inv_tsum_le_resistanceToInfty {C : Set (List ℕ)} (hC : T.IsCutset C)
    (hT : ¬T.IsFinite) (lam : ℝ≥0) :
    (∑' x : C, (lam : ℝ≥0∞)⁻¹ ^ (x : List ℕ).length)⁻¹ ≤
      (T.biasedNetwork lam).resistanceToInfty ⟨[], isVertex_nil⟩ := by
  obtain rfl | hlam := eq_zero_or_pos lam
  · obtain ⟨r, hr⟩ := (exists_isRay_iff T).2 hT
    obtain ⟨n, hn⟩ := hC.exists_apply_mem hr
    rw [tsum_eq_top_of_eq_top ⟨⟨_, hn⟩, by simp [hC.ne_nil hn]⟩]
    simp
  let U : Set {u : List ℕ // T.IsVertex u} := {x | ∀ u ∈ C, ¬u <+: x.val}
  have hU : U.Finite := by
    obtain ⟨n, hn⟩ := hC.exists_level
    refine ((T.finite_setOf_isVertex_length_le n).preimage
      Subtype.val_injective.injOn).subset fun x hx ↦ ⟨x.property, ?_⟩
    by_contra! h
    obtain ⟨k, -, -, hk⟩ := hn (x.val.take n) (x.property.of_prefix (List.take_prefix _ _))
      (by simp [h.le])
    exact hx _ hk ((List.take_prefix _ _).trans (List.take_prefix _ _))
  have hS : ∀ x ∈ hU.toFinset, ∀ y : {u : List ℕ // T.IsVertex u}, y.val <+: x.val →
      y ∈ hU.toFinset := fun x hx y hyx ↦
    hU.mem_toFinset.2 fun u hu h ↦ hU.mem_toFinset.1 hx u hu (h.trans hyx)
  have h0 : (⟨[], isVertex_nil⟩ : {u : List ℕ // T.IsVertex u}) ∈ hU.toFinset :=
    hU.mem_toFinset.2 fun u hu h ↦ hC.ne_nil hu (List.prefix_nil.1 h)
  have hconn := preconnected_wired hT hlam hS
  -- Dirichlet's principle for the potential `1` on the vertices above `C` and `0` on the others.
  have hE := (((T.biasedNetwork lam).wired hU.toFinset).isLeast_dirichletEnergy hconn
    (Option.some_ne_none ⟨_, h0⟩)).2 ⟨fun o ↦ o.elim 0 fun _ ↦ 1, ⟨rfl, rfl⟩, rfl⟩
  have hR := ((T.biasedNetwork lam).wired hU.toFinset).effResistance_pos hconn
    (Option.some_ne_none ⟨_, h0⟩)
  rw [ENNReal.inv_le_iff_inv_le]
  refine (ENNReal.inv_le_inv.2 (ElectricalNetwork.ofReal_wiredResistance_le_resistanceToInfty _
    hU.toFinset _)).trans ?_
  rw [ElectricalNetwork.wiredResistance_of_mem _ h0, ← ENNReal.ofReal_inv_of_pos hR]
  refine (ENNReal.ofReal_le_ofReal hE).trans (le_trans (le_of_eq ?_)
    (sum_ofReal_finsum_cond_le hlam hS fun x hx y hy hy0 hyx ↦ ?_))
  · rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ finsum_nonneg fun y ↦ finsum_nonneg fun _ ↦
      ElectricalNetwork.nonneg _ _ _]
    simp [ElectricalNetwork.dirichletEnergy_def, Fintype.sum_option]
  · obtain ⟨u, hu, huy⟩ : ∃ u ∈ C, u <+: y.val := by simpa [U] using hy
    rw [← List.dropLast_append_getLast hy0, List.prefix_concat_iff,
      List.dropLast_append_getLast hy0, hyx] at huy
    exact huy.elim (· ▸ hu) fun h ↦ absurd h (hU.mem_toFinset.1 hx u hu)

/-- **Infinite resistance above the branching number** (Lyons 1990; Lyons–Peres, Theorem 3.5): on
an infinite locally finite tree, if `λ` is larger than the branching number, then the resistance of
the `λ`-biased network from the root to infinity is infinite. -/
theorem resistanceToInfty_biasedNetwork_eq_top (hT : ¬T.IsFinite)
    (hbr : T.branchingNumber < lam) :
    (T.biasedNetwork lam).resistanceToInfty ⟨[], isVertex_nil⟩ = ⊤ := by
  have h : ((T.biasedNetwork lam).resistanceToInfty ⟨[], isVertex_nil⟩)⁻¹ ≤
      ⨅ (C : Set (List ℕ)) (_ : T.IsCutset C),
        ∑' x : C, (lam : ℝ≥0∞)⁻¹ ^ (x : List ℕ).length :=
    le_iInf₂ fun C hC ↦ ENNReal.inv_le_iff_inv_le.1
      (IsCutset.inv_tsum_le_resistanceToInfty hC hT lam)
  rw [← ENNReal.inv_eq_zero]
  by_contra h0
  rw [branchingNumber_def] at hbr
  exact hbr.not_ge (le_sSup ((pos_iff_ne_zero.2 h0).trans_le h))

end TauCeti.LocallyFiniteTree
