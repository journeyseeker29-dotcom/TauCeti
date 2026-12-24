/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.Infinite.Current
public import TauCeti.Combinatorics.Tree.MaxFlowMinCut
import TauCeti.Algebra.BigOperators.Finprod

/-!
# Tree flows as unit flows to infinity

Let a network on the vertices of a locally finite plane tree `T` have conductance `c y` on the edge
from the parent of `y` to `y`. A flow on `T` of positive strength that vanishes where `c` does,
divided by its strength, is a unit flow from the root to infinity in the network. Its energy is the
tree energy `∑ θ(x)² / c(x)` divided by the square of the strength, so a bound on the tree energy
gives a unit flow to infinity of finite energy.

## Main results

* `TauCeti.LocallyFiniteTree.IsFlow.exists_isUnitFlowToInfty`: the unit flow to infinity of a tree
  flow, with its energy.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  Sections 2.5 and 3.2.
-/

public section

open scoped ENNReal NNReal

namespace TauCeti.LocallyFiniteTree

variable {T : LocallyFiniteTree}

open scoped Classical in
/-- The sum of `f` over the children of a vertex `x` has finitely many terms, and is the sum of
`f (x ++ [j])` over `1 ≤ j ≤ T.val x`. -/
private theorem finsum_child (f : List ℕ → ℝ) (x : {u // T.IsVertex u}) :
    (Function.HasFiniteSupport fun y : {u // T.IsVertex u} ↦
      if ∃ j, y.val = x.val ++ [j] then f y.val else 0) ∧
    ∑ᶠ y : {u // T.IsVertex u}, (if ∃ j, y.val = x.val ++ [j] then f y.val else 0) =
      ∑ j ∈ Finset.Icc 1 (T.val x.val), f (x.val ++ [j]) := by
  let g (j : Finset.Icc 1 (T.val x.val)) : {u // T.IsVertex u} :=
    ⟨x.val ++ [j.val], isVertex_append_singleton.2 ⟨x.property, Finset.mem_Icc.1 j.property⟩⟩
  have hg : Function.Injective g := fun i j h ↦ Subtype.ext (by simpa [g] using h)
  have hr (y) (hy : y ∉ Set.range g) : ¬∃ j, y.val = x.val ++ [j] := by
    rintro ⟨j, hj⟩
    have hv := y.property
    rw [hj, isVertex_append_singleton] at hv
    exact hy ⟨⟨j, Finset.mem_Icc.2 hv.2⟩, Subtype.ext hj.symm⟩
  refine ⟨(Set.finite_range g).subset fun y hy ↦ by_contra fun h ↦ hy (ite_eq_right (hr y h)), ?_⟩
  rw [← finsum_comp_eq_of_injective hg _ fun y hy ↦ ite_eq_right (hr y hy),
    finsum_eq_sum_of_fintype, ← Finset.sum_coe_sort (Finset.Icc 1 (T.val x.val))]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [g]

/-- A non-root vertex has exactly one parent. -/
private theorem exists_parent {y : {u // T.IsVertex u}} (hy : y.val ≠ []) :
    ∃ p : {u // T.IsVertex u}, ∀ x : {u // T.IsVertex u}, (∃ j, y.val = x.val ++ [j]) ↔ x = p := by
  obtain ⟨u, i, h⟩ := (List.eq_nil_or_concat y.val).resolve_left hy
  have hv := y.property
  rw [List.concat_eq_append] at h
  rw [h] at hv
  refine ⟨⟨u, hv.of_append⟩, fun x ↦ ?_⟩
  simp [h, Subtype.ext_iff, eq_comm]

open scoped Classical in
/-- Summing `k y` over the pairs of a vertex `x` and a child `y` of `x` is summing `k` over the
non-root vertices. -/
private theorem tsum_tsum_child (k : List ℕ → ℝ≥0∞) :
    ∑' (x : {u // T.IsVertex u}) (y : {u // T.IsVertex u}),
      (if ∃ j, y.val = x.val ++ [j] then k y.val else 0) =
      ∑' y : {u // T.IsVertex u ∧ u ≠ []}, k y.val := by
  let e (y : {u // T.IsVertex u ∧ u ≠ []}) : {u // T.IsVertex u} := ⟨y.val, y.property.1⟩
  have he : Function.Injective e := fun a b h ↦ Subtype.ext (by simpa [e] using h)
  rw [tsum_comm, ← he.tsum_eq]
  · refine tsum_congr fun y ↦ ?_
    obtain ⟨p, hp⟩ := exists_parent (y := e y) y.property.2
    simp [hp, e]
  · refine fun y hy ↦ ⟨⟨y.val, y.property, fun h ↦ hy ?_⟩, rfl⟩
    simp [h]

/-- **A tree flow is a unit flow to infinity.** Let `N` be a network on the vertices of `T` with
conductance `c y` between each non-root vertex `y` and its parent, and let `θ` be a flow on `T` of
positive strength that vanishes at the non-root vertices where `c` does. Then `N` has a unit flow
from the root to infinity whose energy is `∑ θ(x)² / c(x)` over the non-root vertices `x`, divided
by the square of the strength of `θ`. -/
theorem IsFlow.exists_isUnitFlowToInfty {θ c : List ℕ → ℝ≥0} (hθ : T.IsFlow θ)
    (hs : 0 < T.strength θ) {N : ElectricalNetwork {u // T.IsVertex u}}
    (hN : ∀ x j (h : T.IsVertex (x ++ [j])),
      N.cond ⟨x, h.of_append⟩ ⟨x ++ [j], h⟩ = c (x ++ [j]))
    (hc : ∀ x, T.IsVertex x → x ≠ [] → c x = 0 → θ x = 0) :
    ∃ Θ, N.IsUnitFlowToInfty ⟨[], isVertex_nil⟩ Θ ∧ N.flowEnergyToInfty Θ =
      (∑' x : {u // T.IsVertex u ∧ u ≠ []}, (θ x.val : ℝ≥0∞) ^ 2 / c x.val) /
        (T.strength θ : ℝ≥0∞) ^ 2 := by
  classical
  -- `a y x` is `θ y` if `y` is a child of `x`; the unit flow is `(a y x - a x y) / strength θ`
  let a (y x : {u // T.IsVertex u}) : ℝ := if ∃ j, y.val = x.val ++ [j] then (θ y.val : ℝ) else 0
  have hcond (x y : {u // T.IsVertex u}) (j) (h : y.val = x.val ++ [j]) :
      N.cond x y = c y.val := by
    obtain ⟨y, hy⟩ := y
    dsimp only at h
    subst h
    exact hN _ _ _
  have hsq (x y) : (N.cond x y = 0 → a y x = 0) ∧ ENNReal.ofReal (a y x ^ 2 / N.cond x y) =
      if ∃ j, y.val = x.val ++ [j] then (θ y.val : ℝ≥0∞) ^ 2 / c y.val else 0 := by
    by_cases h : ∃ j, y.val = x.val ++ [j]
    · obtain ⟨j, hj⟩ := id h
      have h0 := hc y.val y.property (by simp [hj])
      simp only [a, ite_eq_left h, hcond x y j hj, NNReal.coe_eq_zero]
      refine ⟨h0, ?_⟩
      obtain hcy | hcy := eq_zero_or_pos (c y.val)
      · simp [hcy, h0 hcy]
      · simp [ENNReal.ofReal_div_of_pos (NNReal.coe_pos.2 hcy), ENNReal.ofReal_pow]
    · simp [a, h]
  have hmul (x y) : a y x * a x y = 0 := by
    by_cases h : ∃ j, y.val = x.val ++ [j]
    · obtain ⟨j, hj⟩ := h
      have h' : ¬∃ i, x.val = y.val ++ [i] := fun ⟨i, hi⟩ ↦ by
        simpa [hi] using congrArg List.length hj
      simp [a, h']
    · simp [a, h]
  have hrow (x : {u // T.IsVertex u}) := finsum_child (fun u ↦ (θ u : ℝ)) x
  have hs' : (T.strength θ : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hs.ne'
  refine ⟨(T.strength θ : ℝ)⁻¹ • fun x y ↦ a y x - a x y, ⟨fun x y ↦ ?_, fun x y h ↦ ?_,
    fun x hx ↦ ?_, ?_⟩, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    ring
  · simp [(hsq x y).1 h, (hsq y x).1 (N.symm x y ▸ h)]
  · have hx0 : x.val ≠ [] := fun h ↦ hx (Subtype.ext h)
    obtain ⟨p, hp⟩ := exists_parent hx0
    simp only [Pi.smul_apply, ← smul_finsum]
    rw [finsum_sub_distrib (hrow x).1 ((Set.finite_singleton p).subset (by simp [a, hp])),
      (hrow x).2, finsum_eq_single _ p (by simp +contextual [a, hp]),
      ← NNReal.coe_sum, ← hθ.apply_eq_sum x.property hx0]
    simp [a, hp]
  · have h0 (y) : a ⟨[], isVertex_nil⟩ y = 0 := by simp [a]
    simp only [Pi.smul_apply, ← smul_finsum, h0, sub_zero]
    rw [(hrow _).2, ← NNReal.coe_sum, ← rootDegree_eq]
    simp [← strength_eq, hs']
  · have hE (x y) : ENNReal.ofReal ((a y x - a x y) ^ 2 / N.cond x y) =
        ENNReal.ofReal (a y x ^ 2 / N.cond x y) + ENNReal.ofReal (a x y ^ 2 / N.cond y x) := by
      rw [sub_sq, mul_assoc, hmul, mul_zero, sub_zero, N.symm y x, add_div, ENNReal.ofReal_add
        (div_nonneg (sq_nonneg _) (N.nonneg _ _)) (div_nonneg (sq_nonneg _) (N.nonneg _ _))]
    rw [ElectricalNetwork.flowEnergyToInfty_smul, ElectricalNetwork.flowEnergyToInfty_def]
    simp only [hE, (hsq _ _).2, tsum_add]
    rw [tsum_comm (f := fun x y : {u // T.IsVertex u} ↦ ite (∃ j, x.val = y.val ++ [j]) _ _),
      tsum_tsum_child fun u ↦ (θ u : ℝ≥0∞) ^ 2 / c u, ENNReal.add_div, ENNReal.add_halves,
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (NNReal.coe_pos.2 hs),
      ENNReal.ofReal_coe_nnreal, ENNReal.inv_pow, mul_comm, ← div_eq_mul_inv]

end TauCeti.LocallyFiniteTree
