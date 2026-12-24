import TauCeti.Combinatorics.BooleanFunction.Degree
import TauCeti.Algebra.MvPolynomial.BooleanCube
import TauCeti.Combinatorics.DecisionTree.Sensitivity
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

open Finset MvPolynomial
namespace TauCeti

-- H1
example {ι : Type*} {m : ℕ} (e : Fin m ↪ ι) (z : Fin m → Bool) :
    Set.indicator (({i | z i = true} : Finset _).map e : Set ι) (1 : ι → ℝ) =
        bit (Function.extend e z fun _ ↦ false) := by
  ext j; by_cases hj : ∃ i, e i = j <;> grind [Set.indicator, bit_def, e.injective.extend_apply]
-- H2
example {ι : Type*} {m : ℕ} (e : Fin m ↪ ι) (z : Fin m → Bool) :
    Set.indicator (({i | z i = true} : Finset _).map e : Set ι) (1 : ι → ℝ) =
        bit (Function.extend e z fun _ ↦ false) := by
  ext j
  rcases em (∃ i, e i = j) with ⟨i, rfl⟩ | hj
  · simp [Set.indicator, bit_def, e.injective.extend_apply]
  · simp [Set.indicator, not_exists.1 hj]
-- H3
example {ι : Type*} {m : ℕ} (e : Fin m ↪ ι) (z : Fin m → Bool) :
    Set.indicator (({i | z i = true} : Finset _).map e : Set ι) (1 : ι → ℝ) =
        bit (Function.extend e z fun _ ↦ false) := by
  ext j; rcases em (∃ i, e i = j) with ⟨i, rfl⟩ | hj <;>
    simp_all [Set.indicator, bit_def, e.injective.extend_apply]
-- S1
example {m : ℕ} (z : Fin m → Bool) :
    (-1 : ℝ) ^ (m - #{i | z i = true}) = (-1) ^ m * ∏ i, spin z i := by
  simp_rw [spin_eq_boolSign]
  rw [prod_boolSign, pow_sub₀ _ (by norm_num) (card_finset_fin_le _), ← inv_pow, inv_neg_one]
-- S2
example {m : ℕ} (z : Fin m → Bool) :
    (-1 : ℝ) ^ (m - #{i | z i = true}) = (-1) ^ m * ∏ i, spin z i := by
  simp [spin_eq_boolSign, prod_boolSign, pow_sub₀ (-1 : ℝ) (by simp) (card_finset_fin_le _), ← inv_pow]
-- P1
example {m : ℕ} (h0 : m ≠ 0) : ∑ z : Fin m → Bool, ∏ i, spin z i = 0 := by
  simp_rw [spin_eq_boolSign, ← Fintype.prod_sum fun _ ↦ boolSign]
  simp [h0]
-- E1
example {n : ℕ} (m : Fin n →₀ ℕ) (hm1 : ∀ i ∈ m.support, m i = 1) :
    Finsupp.indicator (univ.map (m.support.orderEmbOfFin rfl).toEmbedding) (fun _ _ ↦ 1) = m := by
  rw [map_orderEmbOfFin_univ]
  ext i
  grind [Finsupp.indicator_apply]
-- D1
example {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (m : Fin n →₀ ℕ) (hm1 : ∀ i, m i ≤ 1)
    (hmd : p.support.sup (fun s ↦ s.sum fun _ k ↦ k) = m.sum fun _ k ↦ k) :
    p.totalDegree = #m.support := by
  rw [totalDegree, hmd, Finsupp.sum, card_eq_sum_ones, sum_congr rfl fun i hi ↦ by grind]
end TauCeti
#print axioms TauCeti.sensitivity_extend_le
