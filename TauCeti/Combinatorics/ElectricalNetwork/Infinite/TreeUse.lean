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

#check @IsFlow.exists_isUnitFlowToInfty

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

end TauCeti.LocallyFiniteTree
