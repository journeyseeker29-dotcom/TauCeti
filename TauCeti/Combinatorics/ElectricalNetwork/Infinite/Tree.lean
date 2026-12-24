/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.Infinite.Current
public import TauCeti.Combinatorics.Tree.BranchingNumber

/-!
# Biased networks on trees and flows of finite energy

The `λ`-biased network of a locally finite plane tree `T` puts conductance `λ ^ (-|x|)` on the edge
between a non-root vertex `x` and its parent. A flow on `T` of positive strength, divided by its
strength, is a unit flow from the root to infinity in this network. For `0 < λ < br T` this gives a
unit flow of finite energy, the flow in the transience half of Lyons's theorem.

## Main definitions

* `TauCeti.LocallyFiniteTree.biasedNetwork`: the `λ`-biased network of a locally finite tree.

## Main results

* `TauCeti.LocallyFiniteTree.IsFlow.exists_isUnitFlowToInfty`: the unit flow to infinity of a tree
  flow, with its energy.
* `TauCeti.LocallyFiniteTree.exists_flowEnergyToInfty_lt_top`: a unit flow to infinity of finite
  energy below the branching number.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  Theorem 3.5.
-/

public section

open scoped ENNReal NNReal

namespace TauCeti.LocallyFiniteTree

variable (T : LocallyFiniteTree)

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

variable {T} {lam : ℝ≥0} {θ : List ℕ → ℝ≥0}

/-- The sum of `f` over the children of a vertex `x` is the sum of `f (x ++ [j])` over
`1 ≤ j ≤ T.val x`. -/
private theorem finsum_child (f : List ℕ → ℝ) (x : {u : List ℕ // T.IsVertex u}) :
    ∑ᶠ y : {u : List ℕ // T.IsVertex u},
      (if y.val ≠ [] ∧ y.val.dropLast = x.val then f y.val else 0) =
      ∑ j ∈ Finset.Icc 1 (T.val x.val), f (x.val ++ [j]) := by
  let s : Set {u : List ℕ // T.IsVertex u} := {y | y.val ≠ [] ∧ y.val.dropLast = x.val}
  have key : ∀ y ∈ s, y.val = x.val ++ [y.val.getLastD 0] := by
    rintro ⟨y, _⟩ ⟨h0, h1⟩
    obtain ⟨l, b, rfl⟩ := (List.eq_nil_or_concat y).resolve_left h0
    simpa using h1
  rw [← finsum_mem_coe_finset]
  refine Eq.trans ?_ (finsum_mem_eq_of_bijOn (s := s) (f := fun y ↦ f y.val)
    (fun y ↦ y.val.getLastD 0) ⟨fun y hy ↦ ?_, fun y hy z hz h ↦ Subtype.ext ?_, fun j hj ↦ ?_⟩
    fun y hy ↦ congrArg f (key y hy))
  · rw [finsum_mem_def]
    exact finsum_congr fun y ↦ by simp [s, Set.indicator_apply]
  · have hv := y.property
    rw [key y hy] at hv
    simpa using (isVertex_append_singleton.1 hv).2
  · rw [key y hy, key z hz]
    exact congrArg (x.val ++ [·]) h
  · exact ⟨⟨x.val ++ [j], isVertex_append_singleton.2 ⟨x.property, by simpa using hj⟩⟩,
      by simp [s], by simp⟩

/-- Summing `k y` over the pairs of a vertex `x` and a child `y` of `x` is summing `k` over the
non-root vertices. -/
private theorem tsum_tsum_child (k : List ℕ → ℝ≥0∞) :
    ∑' (x : {u : List ℕ // T.IsVertex u}) (y : {u : List ℕ // T.IsVertex u}),
      (if y.val ≠ [] ∧ y.val.dropLast = x.val then k y.val else 0) =
      ∑' y : {u : List ℕ // T.IsVertex u ∧ u ≠ []}, k y.val := by
  let e (y : {u : List ℕ // T.IsVertex u ∧ u ≠ []}) : {u : List ℕ // T.IsVertex u} :=
    ⟨y.val, y.property.1⟩
  have he : Function.Injective e := fun a b h ↦ Subtype.ext (congrArg (·.val) h)
  have h (y : {u : List ℕ // T.IsVertex u}) : ∑' x : {u : List ℕ // T.IsVertex u},
      (if y.val ≠ [] ∧ y.val.dropLast = x.val then k y.val else 0) =
      if y.val ≠ [] then k y.val else 0 := by
    rw [tsum_eq_single ⟨y.val.dropLast, y.property.of_prefix y.val.dropLast_prefix⟩]
    · simp
    · exact fun x hx ↦ ite_eq_right fun h ↦ hx (Subtype.ext h.2.symm)
  rw [tsum_comm, tsum_congr h, ← he.tsum_eq]
  · exact tsum_congr fun y ↦ ite_eq_left y.property.2
  · exact fun y hy ↦ ⟨⟨y.val, y.property, fun h ↦ hy (by simp [h])⟩, rfl⟩

/-- **A tree flow is a unit flow to infinity**: if `λ > 0`, a flow `θ` on `T` of positive strength,
divided by its strength, defines a unit flow from the root to infinity in the `λ`-biased network.
Its energy is `∑ θ(x)² λ ^ |x|` over the non-root vertices `x`, divided by the square of the
strength. -/
theorem IsFlow.exists_isUnitFlowToInfty (hθ : T.IsFlow θ) (hs : 0 < T.strength θ)
    (hlam : 0 < lam) :
    ∃ Θ, (T.biasedNetwork lam).IsUnitFlowToInfty ⟨[], isVertex_nil⟩ Θ ∧
      (T.biasedNetwork lam).flowEnergyToInfty Θ =
        ENNReal.ofReal ((T.strength θ : ℝ)⁻¹ ^ 2) *
          ∑' x : {u : List ℕ // T.IsVertex u ∧ u ≠ []},
            (θ x.val : ℝ≥0∞) ^ 2 * (lam : ℝ≥0∞) ^ x.val.length := by
  -- `a y x` is `θ y` if `y` is a child of `x`
  let a (y x : {u : List ℕ // T.IsVertex u}) : ℝ :=
    if y.val ≠ [] ∧ y.val.dropLast = x.val then (θ y.val : ℝ) else 0
  have hzero (x y) (hc : (T.biasedNetwork lam).cond x y = 0) : a y x = 0 ∧ a x y = 0 := by
    rw [biasedNetwork_cond] at hc
    simpa [a, hlam.ne', not_or, -not_and] using hc
  have hsum (x) : ∑ᶠ y, (a y x - a x y) =
      ∑ j ∈ Finset.Icc 1 (T.val x.val), (θ (x.val ++ [j]) : ℝ) -
        if x.val ≠ [] then (θ x.val : ℝ) else 0 := by
    have hf := ElectricalNetwork.isLocallyFiniteNetwork_def _ |>.1
      (T.isLocallyFiniteNetwork_biasedNetwork lam) x
    rw [finsum_sub_distrib (hf.subset fun y hy hc ↦ hy (hzero x y hc).1)
      (hf.subset fun y hy hc ↦ hy (hzero x y hc).2), finsum_child (fun u ↦ (θ u : ℝ)),
      finsum_eq_single _ ⟨x.val.dropLast, x.property.of_prefix x.val.dropLast_prefix⟩]
    · simp [a]
    · exact fun y hy ↦ ite_eq_right fun h ↦ hy (Subtype.ext h.2.symm)
  refine ⟨(T.strength θ : ℝ)⁻¹ • fun x y ↦ a y x - a x y, ⟨fun x y ↦ ?_, fun x y hc ↦ ?_,
    fun x hx ↦ ?_, ?_⟩, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    ring
  · simp [hzero x y hc]
  · have hx0 : x.val ≠ [] := fun h ↦ hx (Subtype.ext h)
    simp only [Pi.smul_apply, ← smul_finsum, hsum, hx0, hθ.apply_eq_sum x.property hx0]
    simp
  · simp only [Pi.smul_apply, ← smul_finsum, hsum]
    have hs' : (T.strength θ : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
    simp [← rootDegree_eq, ← NNReal.coe_sum, ← strength_eq, hs']
  rw [ElectricalNetwork.flowEnergyToInfty_smul, ElectricalNetwork.flowEnergyToInfty_def]
  congr 1
  let k (u : List ℕ) : ℝ≥0∞ := (θ u : ℝ≥0∞) ^ 2 * (lam : ℝ≥0∞) ^ u.length
  let K (x y : {u : List ℕ // T.IsVertex u}) : ℝ≥0∞ :=
    if y.val ≠ [] ∧ y.val.dropLast = x.val then k y.val else 0
  have hchild (x y) (h : y.val ≠ [] ∧ y.val.dropLast = x.val) :
      a x y = 0 ∧ ENNReal.ofReal (a y x ^ 2 / (T.biasedNetwork lam).cond x y) = k y.val := by
    have hl := congrArg List.length h.2
    have h0 := List.length_pos_iff.2 h.1
    rw [List.length_dropLast] at hl
    refine ⟨ite_eq_right fun h' ↦ ?_, ?_⟩
    · have := congrArg List.length h'.2
      rw [List.length_dropLast] at this
      omega
    · rw [biasedNetwork_cond, ite_eq_left (Or.inl h), max_eq_right (by omega), div_inv_eq_mul,
        ENNReal.ofReal_mul (by positivity)]
      simp [a, k, h, ENNReal.ofReal_pow]
  have hterm (x y) : ENNReal.ofReal ((a y x - a x y) ^ 2 / (T.biasedNetwork lam).cond x y) =
      K x y + K y x := by
    by_cases h1 : y.val ≠ [] ∧ y.val.dropLast = x.val
    · sorry
    · sorry
  simp only [hterm, tsum_add]
  rw [tsum_comm (f := fun x y ↦ K y x), tsum_tsum_child k, ENNReal.add_div, ENNReal.add_halves]

/-- **Finite energy below the branching number** (Lyons–Peres, proof of Theorem 3.5): for
`0 < λ < br T` the `λ`-biased network of `T` has a unit flow of finite energy from the root to
infinity. -/
theorem exists_flowEnergyToInfty_lt_top (hlam : 0 < lam) (hbr : lam < T.branchingNumber) :
    ∃ Θ, (T.biasedNetwork lam).IsUnitFlowToInfty ⟨[], isVertex_nil⟩ Θ ∧
      (T.biasedNetwork lam).flowEnergyToInfty Θ < ⊤ := by
  obtain ⟨t, hlt, ht⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hbr
  rw [ENNReal.coe_lt_coe] at hlt
  obtain ⟨θ, hθ, hs, hle⟩ := exists_isFlow_of_lt_branchingNumber (hlam.trans hlt) ht
  obtain ⟨Θ, hΘ, hE⟩ := hθ.exists_isUnitFlowToInfty hs hlam
  refine ⟨Θ, hΘ, hE ▸ ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_⟩
  have hw := hθ.tsum_sq_div_le_tsum_mul_strength (w := fun n ↦ (lam / t) ^ n)
    (c := fun x ↦ (lam ^ x.length)⁻¹) fun x hx hx0 ↦ (hle x hx hx0).trans_eq (by
      have := hlam.ne'
      rw [div_pow]
      field_simp)
  have hg : (∑' n, (((lam / t) ^ n : ℝ≥0) : ℝ≥0∞)) ≠ ⊤ := ENNReal.tsum_coe_ne_top_iff_summable.2
    (NNReal.summable_geometric ((div_lt_one (hlam.trans hlt)).2 hlt))
  refine lt_of_eq_of_lt (tsum_congr fun x ↦ ?_)
    (hw.trans_lt (ENNReal.mul_lt_top hg.lt_top ENNReal.coe_lt_top))
  rw [ENNReal.coe_inv (pow_ne_zero _ hlam.ne'), div_eq_mul_inv, inv_inv, ENNReal.coe_pow]

end TauCeti.LocallyFiniteTree
