/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.Infinite.Tree.Biased

/-! Throwaway use test. -/

public section

open scoped ENNReal NNReal

namespace TauCeti.LocallyFiniteTree

/-- The ray is infinite. -/
theorem not_isFinite_ray : ¬(prune fun _ ↦ 1).IsFinite := by
  have h (n : ℕ) : (prune fun _ ↦ 1).IsVertex (List.replicate n 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.replicate_succ', isVertex_append_singleton]
      refine ⟨ih, le_rfl, ?_⟩
      rw [val_prune_apply, ite_eq_left (by simpa [isVertex_iff] using ih)]
  rw [isFinite_iff]
  exact Set.infinite_of_injective_forall_mem
    (fun m n hmn ↦ by simpa using congrArg List.length hmn) h

/-- The ray with `λ = 1 / 2`: the check of the roadmap, where the resistance is `1`. -/
example : ((prune fun _ ↦ 1).biasedNetwork (1 / 2)).resistanceToInfty ⟨[], isVertex_nil⟩ < ⊤ :=
  resistanceToInfty_biasedNetwork_lt_top (by norm_num)
    (lt_of_lt_of_le (by rw [ENNReal.coe_lt_one_iff]; exact NNReal.half_lt_self one_ne_zero)
      (one_le_branchingNumber not_isFinite_ray))

/-- Infinite branching number: finite resistance for every `λ > 0`. -/
example {T : LocallyFiniteTree} (hT : T.branchingNumber = ⊤) {lam : ℝ≥0} (hlam : 0 < lam) :
    (T.biasedNetwork lam).resistanceToInfty ⟨[], isVertex_nil⟩ < ⊤ :=
  resistanceToInfty_biasedNetwork_lt_top hlam (hT ▸ ENNReal.coe_lt_top)

/-- A conductance: the edge from the root to `[1]`. -/
example {T : LocallyFiniteTree} (h : T.IsVertex [1]) (lam : ℝ≥0) :
    (T.biasedNetwork lam).cond ⟨[], isVertex_nil⟩ ⟨[1], h⟩ = (lam : ℝ)⁻¹ := by
  simp [biasedNetwork_cond]

end TauCeti.LocallyFiniteTree
