/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.BooleanFunction.Degree
public import TauCeti.Combinatorics.DecisionTree.Sensitivity
import Mathlib.Data.Finset.Sort
import TauCeti.Combinatorics.DecisionTree.Huang

/-!
# The sensitivity theorem

This file proves Huang's sensitivity theorem `TauCeti.exactDegree_le_sensitivity_sq`: the degree of
a Boolean function is at most the square of its sensitivity, `deg(f) ≤ s(f)²`.

Let `S` be the set of variables of a monomial of largest degree in the multilinear polynomial that
represents `f`, and let `g` be `f` with the variables outside `S` set to `false`. The coefficient
of the monomial is an alternating sum of the values of `g`. Since it is not `0`, one of the two
sets where `g` agrees and disagrees with the parity function has more than half of the inputs.
Huang's theorem on induced subgraphs of the cube gives an input in this set with at least `√#S`
neighbours in it, and the value of `g` changes at each of them.

## References

* Hao Huang, *Induced subgraphs of hypercubes and a proof of the Sensitivity Conjecture*,
  Annals of Mathematics 190 (2019), 949–955; arXiv:1907.00847, Theorem 1.4.
* Harry Buhrman and Ronald de Wolf, *Complexity measures and decision tree complexity: a
  survey*, Theoretical Computer Science 288 (2002), 21–43, Lemma 4.
-/

public section

open Finset MvPolynomial

namespace TauCeti

/-- Flipping a variable changes the parity of the number of `true` variables. -/
private theorem decide_odd_bitFlip {m : ℕ} (i : Fin m) (z : Fin m → Bool) :
    decide (Odd #{j | bitFlip i z j = true}) = !decide (Odd #{j | z j = true}) :=
  boolSign_injective <| by
    rw [boolSign_not, boolSign_decide_odd, boolSign_decide_odd, ← prod_boolSign, ← prod_boolSign]
    simpa [spin_eq_boolSign] using prod_spin_bitFlip univ i z

/-- If a Boolean function `g` on `m` variables does not agree with the parity function on exactly
half of the inputs, then `m ≤ s(g)²`. -/
private theorem le_sensitivity_sq_of_sum_ne_zero {m : ℕ} {g : (Fin m → Bool) → Bool}
    (h : ∑ z, boolSign (xor (decide (Odd #{i | z i = true})) (g z)) ≠ 0) :
    m ≤ sensitivity g ^ 2 := by
  let σ (z : Fin m → Bool) : Bool := xor (decide (Odd #{i | z i = true})) (g z)
  obtain ⟨b, hb⟩ : ∃ b, 2 ^ m < 2 * #{z | σ z = b} := by
    by_contra! hle
    have hcard := card_filter_add_card_filter_not (s := (univ : Finset (Fin m → Bool))) (σ · = true)
    simp only [Bool.not_eq_true, card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin] at hcard
    have heq : #{z | σ z = false} = #{z | σ z = true} := by grind
    change ∑ z, boolSign (σ z) ≠ 0 at h
    simp [boolSign_def, sum_ite, heq, -Bool.bne_eq_xor] at h
  obtain ⟨z, hz, hle⟩ := exists_sqrt_le_card_flipBlock_mem _ hb
  rw [← Nat.cast_le (α := ℝ), Nat.cast_pow, ← Real.sqrt_le_left (Nat.cast_nonneg _)]
  refine hle.trans (Nat.cast_le.2 (le_trans ?_ (sensitivityAt_le_sensitivity g z)))
  rw [sensitivityAt_eq_card]
  refine card_le_card fun i hi ↦ ?_
  simp only [mem_filter, mem_univ, true_and, flipBlock_singleton, σ, decide_odd_bitFlip] at hi hz ⊢
  grind

/-- **The sensitivity theorem.** The degree of a Boolean function is at most the square of its
sensitivity. -/
theorem exactDegree_le_sensitivity_sq {n : ℕ} (f : (Fin n → Bool) → Bool) :
    exactDegree f ≤ sensitivity f ^ 2 := by
  rcases eq_or_ne (exactDegree f) 0 with h0 | h0
  · simp [h0]
  obtain ⟨p, hp, hd, hpf⟩ := exists_mem_restrictDegree_totalDegree_eq_exactDegree f
  obtain ⟨m, hm, hmd⟩ := exists_mem_eq_sup p.support
    (support_nonempty.2 fun h ↦ h0 (by rw [← hd, h, totalDegree_zero])) fun s ↦ s.sum fun _ k ↦ k
  have hm1 (i) (hi : i ∈ m.support) : m i = 1 :=
    ((mem_restrictDegree _ _ _).1 hp m hm i).antisymm
      (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi))
  have hS : m = Finsupp.indicator m.support fun _ _ ↦ 1 := by
    ext i
    grind [Finsupp.indicator_apply]
  have hcard : exactDegree f = #m.support := by
    rw [← hd, totalDegree, hmd, Finsupp.sum, sum_congr rfl hm1, card_eq_sum_ones]
  rw [hcard] at h0 ⊢
  obtain ⟨e, he⟩ : ∃ e : Fin #m.support ↪ Fin n, univ.map e = m.support :=
    ⟨_, map_orderEmbOfFin_univ _ rfl⟩
  refine (le_sensitivity_sq_of_sum_ne_zero fun h ↦ mem_support_iff.1 hm ?_).trans
    (Nat.pow_le_pow_left (sensitivity_le_iff.2 fun z ↦ (sensitivityAt_extend_le (e := e)
      (a := fun _ ↦ false)).trans (sensitivityAt_le_sensitivity f _)) 2)
  have hodd : ∑ z : Fin #m.support → Bool, boolSign (decide (Odd #{i | z i = true})) = 0 := by
    have := Equiv.sum_comp (bitFlip (⟨0, Nat.pos_of_ne_zero h0⟩ : Fin #m.support))
      fun z ↦ boolSign (decide (Odd #{i | z i = true}))
    simp only [decide_odd_bitFlip, boolSign_not, sum_neg_distrib] at this
    linarith
  have key : p.coeff m = ∑ z : Fin #m.support → Bool, (-1) ^ #m.support *
      ((1 / 2) * (boolSign (decide (Odd #{i | z i = true})) -
      boolSign (xor (decide (Odd #{i | z i = true})) (f (Function.extend e z fun _ ↦ false))))) := by
    conv_lhs => rw [hS, coeff_indicator_eq_sum_powerset_eval hp]
    refine (sum_nbij (fun z ↦ ({i | z i = true} : Finset _).map e) (fun z _ ↦ mem_powerset.2
      ((map_subset_map.2 (subset_univ _)).trans he.subset)) (fun z _ w _ h ↦ ?_) (fun T hT ↦ ?_)
      fun z _ ↦ ?_).symm
    · ext i
      simpa using Finset.ext_iff.1 (map_injective e h) i
    · obtain ⟨U, -, rfl⟩ := subset_map_iff.1 ((mem_powerset.1 hT).trans he.ge)
      exact ⟨fun i ↦ decide (i ∈ U), by simp, by simp⟩
    · have hz : Set.indicator (({i | z i = true} : Finset _).map e : Set (Fin n)) (1 : Fin n → ℝ) =
          bit (Function.extend e z fun _ ↦ false) := by
        ext j
        by_cases hj : ∃ i, e i = j
        · obtain ⟨i, rfl⟩ := hj
          simp [e.injective.extend_apply, Set.indicator_apply, bit_def]
        · rw [bit_of_false (by simp [Function.extend_apply' _ _ _ hj])]
          exact Set.indicator_of_notMem (by simpa using fun i _ hi ↦ hj ⟨i, hi⟩) _
      rw [hz, hpf.eval_bit, card_map, pow_sub₀ _ (by norm_num) (card_finset_fin_le _),
        ← inv_pow, inv_neg_one, mul_assoc, boolSign_xor, boolSign_decide_odd]
      cases f (Function.extend e z fun _ ↦ false) <;> norm_num
  rw [key, ← mul_sum, ← mul_sum, sum_sub_distrib, hodd, h, sub_zero, mul_zero, mul_zero]

/-- alternative for `hz`, `hodd` -/
private theorem test1 {m n : ℕ} (e : Fin m ↪ Fin n) (z : Fin m → Bool) :
    Set.indicator (({i | z i = true} : Finset _).map e : Set (Fin n)) (1 : Fin n → ℝ) =
          bit (Function.extend e z fun _ ↦ false) := by
  ext j
  simp only [bit_def, Set.indicator_apply, Function.extend_def]
  grind

private theorem test2 {m n : ℕ} (e : Fin m ↪ Fin n) (z : Fin m → Bool) :
    Set.indicator (({i | z i = true} : Finset _).map e : Set (Fin n)) (1 : Fin n → ℝ) =
          bit (Function.extend e z fun _ ↦ false) := by
  ext j
  by_cases hj : ∃ i, e i = j
  · obtain ⟨i, rfl⟩ := hj
    simp [e.injective.extend_apply, Set.indicator_apply, bit_def]
  · simp_all [Set.indicator_apply, bit_def]

private theorem test3 {m : ℕ} (hm : m ≠ 0) :
    ∑ z : Fin m → Bool, ∏ i, boolSign (z i) = 0 := by
  rw [← Fintype.piFinset_univ, ← prod_univ_sum]
  simp [hm]

private theorem test4 {m : ℕ} (U : Finset (Fin m)) : (-1 : ℝ) ^ (m - #U) = (-1) ^ m * (-1) ^ #U := by
  rw [pow_sub₀ _ (by norm_num) (card_finset_fin_le _)]
  simp

private theorem test5 {R : Type*} [Ring R] {n : ℕ} (S : Finset (Fin n)) (hS : S ≠ ∅) :
    ∑ T ∈ S.powerset, (-1 : R) ^ (#S - #T) = 0 := by
  simpa [hS.symm, ← Iic_eq_powerset] using sum_Icc_neg_one_pow_card_sub_card_right (R := R) ∅ S

end TauCeti
