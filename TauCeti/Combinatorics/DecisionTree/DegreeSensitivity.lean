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
a Boolean function `f` is at most the square of its sensitivity, `deg(f) ≤ s(f)²`.

For `f` not constant, take a monomial of largest degree in the multilinear polynomial that
represents `f` and set the other variables to `false`. The resulting function does not agree with
the parity function on exactly half of the inputs, and Huang's theorem on subsets of the cube
applies to the larger of the two classes of inputs.

## References

* Hao Huang, *Induced subgraphs of hypercubes and a proof of the Sensitivity Conjecture*,
  Annals of Mathematics 190 (2019), 949–955; arXiv:1907.00847, Theorem 1.4.
* Harry Buhrman and Ronald de Wolf, *Complexity measures and decision tree complexity: a
  survey*, Theoretical Computer Science 288 (2002), 21–43, Lemma 4.
-/

public section

open Finset MvPolynomial

namespace TauCeti

/-- If the sum of `(-1)^|z| (-1)^(g z)` over the inputs `z` of a Boolean function `g` on `m`
variables is not `0`, then `m ≤ s(g)²`. -/
private theorem le_sensitivity_sq_of_sum_ne_zero {m : ℕ} {g : (Fin m → Bool) → Bool}
    (h : ∑ z, (∏ i, spin z i) * boolSign (g z) ≠ 0) : m ≤ sensitivity g ^ 2 := by
  -- The summands are the signs of bits `σ z`; one bit `b` occurs at more than half of the inputs.
  choose σ hσ using show ∀ z, ∃ b, (∏ i, spin z i) * boolSign (g z) = boolSign b from fun z ↦
    ⟨xor (decide (Odd #{i | z i = true})) (g z), by simp [spin_eq_boolSign, prod_boolSign]⟩
  obtain ⟨b, hb⟩ : ∃ b, 2 ^ m < 2 * #{z | σ z = b} := by
    by_contra! hle
    have hcard : #{z | σ z = true} + #{z | σ z = false} = 2 ^ m := by
      simpa using card_filter_add_card_filter_not (s := univ) (σ · = true)
    have heq : #{z | σ z = false} = #{z | σ z = true} := by linarith [hle true, hle false]
    simp_rw [hσ] at h
    simp [boolSign_def, sum_ite, heq] at h
  obtain ⟨z, hz, hle⟩ := exists_sqrt_le_card_flipBlock_mem _ hb
  rw [← Nat.cast_le (α := ℝ), Nat.cast_pow, ← Real.sqrt_le_left (Nat.cast_nonneg _)]
  refine hle.trans (Nat.cast_le.2 ((card_le_card fun i hi ↦ ?_).trans
    (sensitivityAt_eq_card.ge.trans (sensitivityAt_le_sensitivity g z))))
  simp only [mem_filter, mem_univ, true_and, flipBlock_singleton] at hi hz ⊢
  intro hg
  have hflip := hσ (bitFlip i z)
  cases b <;> norm_num [prod_spin_bitFlip, hg, hi, hσ z, hz] at hflip

/-- **The sensitivity theorem.** The degree of a Boolean function is at most the square of its
sensitivity. -/
theorem exactDegree_le_sensitivity_sq {n : ℕ} (f : (Fin n → Bool) → Bool) :
    exactDegree f ≤ sensitivity f ^ 2 := by
  rcases eq_or_ne (exactDegree f) 0 with h0 | h0
  · simp [h0]
  obtain ⟨p, hp, hd, hpf⟩ := exists_mem_restrictDegree_totalDegree_eq_exactDegree f
  obtain ⟨m, hm, hmd⟩ := exists_mem_eq_sup p.support
    (support_nonempty.2 fun h ↦ h0 (by rw [← hd, h, totalDegree_zero])) fun s ↦ s.sum fun _ k ↦ k
  have hm1 : ∀ i ∈ m.support, m i = 1 := fun i hi ↦ by
    grind [(mem_restrictDegree _ _ _).1 hp m hm i]
  have hS : m = Finsupp.indicator m.support fun _ _ ↦ 1 :=
    Finsupp.ext fun i ↦ by grind [Finsupp.indicator_apply]
  have hcard : exactDegree f = #m.support := by
    rw [← hd, totalDegree, hmd, Finsupp.sum, sum_congr rfl hm1, card_eq_sum_ones]
  rw [hcard] at h0 ⊢
  obtain ⟨e, he⟩ : ∃ e : Fin #m.support ↪ Fin n, univ.map e = m.support :=
    ⟨_, map_orderEmbOfFin_univ _ rfl⟩
  refine (le_sensitivity_sq_of_sum_ne_zero fun h ↦ mem_support_iff.1 hm ?_).trans
    (Nat.pow_le_pow_left (sensitivity_le_iff.2 fun z ↦ (sensitivityAt_extend_le (e := e)
      (a := fun _ ↦ false)).trans (sensitivityAt_le_sensitivity f _)) 2)
  have hsum : ∑ z : Fin #m.support → Bool, ∏ i, spin z i = 0 := by
    simp_rw [spin_eq_boolSign]
    rw [← Fintype.piFinset_univ, ← prod_univ_sum]
    simp [h0]
  have key : p.coeff m = ∑ z : Fin #m.support → Bool, (-1) ^ #m.support * (1 / 2) *
      (∏ i, spin z i - (∏ i, spin z i) * boolSign (f (Function.extend e z fun _ ↦ false))) := by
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
        rcases em (∃ i, e i = j) with ⟨i, rfl⟩ | hj
        · simp [Set.indicator, bit_def, e.injective.extend_apply]
        · simpa [Set.indicator, bit_def, Function.extend_apply' _ _ _ hj] using
            fun i _ hi ↦ hj ⟨i, hi⟩
      rw [hz, hpf.eval_bit, card_map, pow_sub₀ _ (by norm_num) (card_finset_fin_le _), ← inv_pow,
        inv_neg_one, prod_congr rfl fun i _ ↦ spin_eq_boolSign z i, prod_boolSign]
      cases f (Function.extend e z fun _ ↦ false) <;> simp <;> ring
  rw [key, ← mul_sum, sum_sub_distrib, hsum, h, sub_zero, mul_zero]

end TauCeti
