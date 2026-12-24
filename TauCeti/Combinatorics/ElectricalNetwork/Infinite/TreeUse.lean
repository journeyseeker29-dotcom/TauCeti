/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.Infinite.Tree
public import TauCeti.Combinatorics.Tree.BranchingNumber

/-! Throwaway use test. -/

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

variable {T} {lam : ℝ≥0}

/-- Next step of the roadmap: finite energy below the branching number. -/
theorem exists_flowEnergyToInfty_lt_top (hlam : 0 < lam) (hbr : lam < T.branchingNumber) :
    ∃ Θ, (T.biasedNetwork lam).IsUnitFlowToInfty ⟨[], isVertex_nil⟩ Θ ∧
      (T.biasedNetwork lam).flowEnergyToInfty Θ < ⊤ := by
  obtain ⟨t, hlt, ht⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hbr
  rw [ENNReal.coe_lt_coe] at hlt
  obtain ⟨θ, hθ, hs, hle⟩ := exists_isFlow_of_lt_branchingNumber (hlam.trans hlt) ht
  obtain ⟨Θ, hΘ, hE⟩ := hθ.exists_isUnitFlowToInfty (c := fun x ↦ (lam ^ x.length)⁻¹) hs
    (N := T.biasedNetwork lam) (fun x y j h ↦ by simp [biasedNetwork_cond, h])
    (fun x _ _ h ↦ by simp [hlam.ne'] at h)
  refine ⟨Θ, hΘ, hE ▸ ENNReal.div_lt_top (ne_of_lt ?_) (by simp [hs.ne'])⟩
  have hw := hθ.tsum_sq_div_le_tsum_mul_strength (w := fun n ↦ (lam / t) ^ n)
    (c := fun x ↦ (lam ^ x.length)⁻¹) fun x hx hx0 ↦ (hle x hx hx0).trans_eq (by
      have := hlam.ne'
      rw [div_pow]
      field_simp)
  have hg : (∑' n, (((lam / t) ^ n : ℝ≥0) : ℝ≥0∞)) ≠ ⊤ := ENNReal.tsum_coe_ne_top_iff_summable.2
    (NNReal.summable_geometric ((div_lt_one (hlam.trans hlt)).2 hlt))
  exact hw.trans_lt (ENNReal.mul_lt_top hg.lt_top ENNReal.coe_lt_top)

/-- Unit conductances: the energy of the unit flow is the sum of squares of the tree flow. -/
example {θ : List ℕ → ℝ≥0} (hθ : T.IsFlow θ) (hs : T.strength θ = 1)
    {N : ElectricalNetwork {u // T.IsVertex u}}
    (hN : ∀ (x y : {u // T.IsVertex u}) (j : ℕ), y.val = x.val ++ [j] → N.cond x y = 1) :
    ∃ Θ, N.IsUnitFlowToInfty ⟨[], isVertex_nil⟩ Θ ∧ N.flowEnergyToInfty Θ =
      ∑' x : {u // T.IsVertex u ∧ u ≠ []}, (θ x.val : ℝ≥0∞) ^ 2 := by
  simpa [hs] using hθ.exists_isUnitFlowToInfty (c := 1) (by simp [hs]) (by simpa using hN) (by simp)

/-- Slice (b) of the roadmap: finite resistance below the branching number. -/
theorem resistanceToInfty_biasedNetwork_lt_top (hlam : 0 < lam) (hbr : lam < T.branchingNumber) :
    (T.biasedNetwork lam).resistanceToInfty ⟨[], isVertex_nil⟩ < ⊤ :=
  let ⟨_, hΘ, hE⟩ := exists_flowEnergyToInfty_lt_top hlam hbr
  ((ElectricalNetwork.resistanceToInfty_le_flowEnergyToInfty
    (T.isLocallyFiniteNetwork_biasedNetwork lam) hΘ).trans_lt hE)

/-- `λ < 1` on every infinite tree, for example on the ray. -/
example (hT : ¬T.IsFinite) (hlam : 0 < lam) (h1 : lam < 1) :
    (T.biasedNetwork lam).resistanceToInfty ⟨[], isVertex_nil⟩ < ⊤ :=
  resistanceToInfty_biasedNetwork_lt_top hlam
    ((ENNReal.coe_lt_one_iff.2 h1).trans_le (one_le_branchingNumber hT))

end TauCeti.LocallyFiniteTree

namespace TauCeti.ElectricalNetwork

/-- The half-line with conductance `2 ^ k` on the edge `{k, k + 1}`. -/
noncomputable def halfLine : ElectricalNetwork ℕ where
  cond x y := if y = x + 1 then 2 ^ x else if x = y + 1 then 2 ^ y else 0
  symm x y := by split_ifs <;> first | rfl | omega
  nonneg x y := by split_ifs <;> positivity

theorem halfLine_cond (x y : ℕ) :
    halfLine.cond x y = if y = x + 1 then 2 ^ x else if x = y + 1 then 2 ^ y else 0 := (rfl)

/-- The resistance from `0` to infinity of the half-line is at most `2`. -/
theorem resistanceToInfty_halfLine_le : halfLine.resistanceToInfty 0 ≤ 2 := by
  have hlf : halfLine.IsLocallyFiniteNetwork := by
    refine (isLocallyFiniteNetwork_def _).2 fun x => (Set.finite_Iic (x + 1)).subset fun y hy => ?_
    by_contra h
    rw [Set.mem_Iic, not_le] at h
    exact hy (by rw [halfLine_cond, ite_eq_right (by omega), ite_eq_right (by omega)])
  let θ (x y : ℕ) : ℝ := if y = x + 1 then 1 else if x = y + 1 then -1 else 0
  have hθ : halfLine.IsUnitFlowToInfty 0 θ := by
    refine ⟨fun x y => ?_, fun x y h => ?_, fun x hx => ?_, ?_⟩
    · simp only [θ]
      split_ifs <;> first | omega | simp
    · rw [halfLine_cond] at h
      simp only [θ]
      split_ifs at h ⊢ <;> simp_all
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx
      rw [finsum_eq_sum_of_support_subset (s := {k, k + 2})]
      · rw [Finset.sum_pair (by omega)]
        simp [θ, show ¬k = k + 1 + 1 by omega]
      · intro y hy
        by_contra h
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff, not_or] at h
        exact hy (by simp only [θ]; rw [ite_eq_right (by omega), ite_eq_right (by omega)])
    · rw [finsum_eq_single _ 1 fun y hy => by simp [θ, hy]]
      simp [θ]
  refine (resistanceToInfty_le_flowEnergyToInfty hlf hθ).trans_eq ?_
  let e (x y : ℕ) : ℝ≥0∞ := if y = x + 1 then 2⁻¹ ^ x else 0
  have hterm (x y : ℕ) : ENNReal.ofReal (θ x y ^ 2 / halfLine.cond x y) = e x y + e y x := by
    have h2 (n : ℕ) : ENNReal.ofReal ((2 : ℝ) ^ n)⁻¹ = 2⁻¹ ^ n := by
      rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two,
        ENNReal.ofReal_ofNat, ENNReal.inv_pow]
    rw [halfLine_cond]
    simp only [θ, e]
    split_ifs <;> first | omega | simp [h2]
  have hs : ∑' x, ∑' y, e x y = 2 := by simp [e, ENNReal.tsum_geometric]
  rw [flowEnergyToInfty_def]
  simp only [hterm, tsum_add]
  rw [tsum_comm (f := fun x y => e y x), hs, ENNReal.add_div, ENNReal.add_halves]

end TauCeti.ElectricalNetwork
