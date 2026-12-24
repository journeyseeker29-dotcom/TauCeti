/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.BooleanFunction.Degree
public import TauCeti.Combinatorics.DecisionTree.Sensitivity
import Mathlib.Data.Finset.Sort
import TauCeti.Algebra.MvPolynomial.BooleanCube
import TauCeti.Combinatorics.DecisionTree.Huang

/-!
# The sensitivity theorem

This file proves Huang's sensitivity theorem `TauCeti.exactDegree_le_sensitivity_sq`: the degree of
a Boolean function `f` is at most the square of its sensitivity, `deg(f) ≤ s(f)²`.

For `f` not constant, take a monomial of largest degree in the multilinear polynomial that
represents `f` and set the other variables to `false`. The number of inputs on which the result
agrees with the parity function is not half of all inputs, so Huang's theorem on subsets of the
cube applies to the larger of the two classes.

## References

* Hao Huang, *Induced subgraphs of hypercubes and a proof of the Sensitivity Conjecture*,
  Annals of Mathematics 190 (2019), 949–955; arXiv:1907.00847, Theorem 1.4.
* Harry Buhrman and Ronald de Wolf, *Complexity measures and decision tree complexity: a
  survey*, Theoretical Computer Science 288 (2002), 21–43, Lemma 4.
-/

public section

open Finset MvPolynomial

namespace TauCeti

/-- If `∑ z, (-1)^(|z| + g z)` is not `0` for a Boolean function `g` on `m` variables, where `|z|`
is the number of variables that are `true` in the input `z`, then `m ≤ s(g)²`. -/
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
    exact h (by simp_rw [hσ, boolSign_def, sum_ite]; simp [heq])
  obtain ⟨z, hz, hle⟩ := exists_sqrt_le_card_flipBlock_mem _ hb
  rw [← Nat.cast_le (α := ℝ), Nat.cast_pow, ← Real.sqrt_le_left (Nat.cast_nonneg _)]
  refine hle.trans (Nat.cast_le.2 ((card_le_card fun i hi ↦ ?_).trans
    (sensitivityAt_eq_card.ge.trans (sensitivityAt_le_sensitivity g z))))
  simp only [mem_filter, mem_univ, true_and, flipBlock_singleton] at hi hz ⊢
  intro hg
  have hflip := hσ (bitFlip i z)
  cases b <;> norm_num [prod_spin_bitFlip, hg, hi, hσ z, hz] at hflip

/-- If `p` has degree at most `1` in each variable and represents `f`, then the coefficient of
`∏ i, X (e i)` in `p` is `(-1)^m / 2 * ∑ z, (-1)^|z| * (1 - (-1)^(f z'))`, where `|z|` is the number
of variables that are `true` in `z`, and `z'` is `z` extended by `false` off the image of `e`. -/
private theorem coeff_indicator_map_eq_sum_spin {ι : Type*} {m : ℕ} {f : (ι → Bool) → Bool}
    {p : MvPolynomial ι ℝ} (hp : p ∈ restrictDegree ι ℝ 1) (hpf : ExactlyRepresents p f)
    (e : Fin m ↪ ι) : p.coeff (Finsupp.indicator (univ.map e) fun _ _ ↦ 1) = (-1) ^ m / 2 *
      ∑ z, (∏ i, spin z i) * (1 - boolSign (f (Function.extend e z fun _ ↦ false))) := by
  classical
  rw [coeff_indicator_eq_sum_powerset_eval hp, mul_sum]
  -- The input `z` corresponds to the set of the variables `e i` with `z i = true`.
  refine (sum_nbij' (fun z ↦ ({i | z i = true} : Finset _).map e) (fun T i ↦ decide (e i ∈ T))
    (fun z _ ↦ mem_powerset.2 (map_subset_map.2 (subset_univ _))) (fun _ _ ↦ mem_univ _)
    (fun z _ ↦ by simp) (fun T hT ↦ ?_) fun z _ ↦ ?_).symm
  · obtain ⟨U, -, rfl⟩ := subset_map_iff.1 (mem_powerset.1 hT)
    simp
  · have hz : Set.indicator (({i | z i = true} : Finset _).map e : Set ι) (1 : ι → ℝ) =
        bit (Function.extend e z fun _ ↦ false) := funext fun j ↦ by
      rcases em (∃ i, e i = j) with ⟨i, rfl⟩ | hj
      · simp [Set.indicator, bit_def, e.injective.extend_apply]
      · simp [Set.indicator, not_exists.1 hj]
    have hsign : (-1 : ℝ) ^ (m - #{i | z i = true}) = (-1) ^ m * ∏ i, spin z i := by
      simp [spin_eq_boolSign, prod_boolSign, pow_sub₀, card_finset_fin_le, ← inv_pow]
    rw [card_map, card_map, card_fin, hsign]
    rw [hz, hpf.eval_bit, ← bit_def f, bit_eq_one_sub_spin_div_two, spin_eq_boolSign f]
    ring

/-- **The sensitivity theorem**: a Boolean function `f` has degree at most `sensitivity f ^ 2`. -/
theorem exactDegree_le_sensitivity_sq {n : ℕ} (f : (Fin n → Bool) → Bool) :
    exactDegree f ≤ sensitivity f ^ 2 := by
  rcases eq_or_ne (exactDegree f) 0 with h0 | h0
  · simp [h0]
  obtain ⟨p, hp, hd, hpf⟩ := exists_mem_restrictDegree_totalDegree_eq_exactDegree f
  obtain ⟨m, hm, hmd⟩ := exists_mem_eq_sup p.support
    (support_nonempty.2 fun h ↦ h0 (by rw [← hd, h, totalDegree_zero])) fun s ↦ s.sum fun _ k ↦ k
  have hm1 : ∀ i ∈ m.support, m i = 1 := fun i hi ↦ by
    grind [(mem_restrictDegree _ _ _).1 hp m hm i]
  have hcard : exactDegree f = #m.support := by
    rw [← hd, totalDegree, hmd, Finsupp.sum, sum_congr rfl hm1, card_eq_sum_ones]
  rw [hcard] at h0 ⊢
  obtain ⟨e, he⟩ : ∃ e : Fin #m.support ↪ Fin n, Finsupp.indicator (univ.map e) (fun _ _ ↦ 1) = m :=
    ⟨(m.support.orderEmbOfFin rfl).toEmbedding, Finsupp.ext fun i ↦ by
      grind [Finsupp.indicator_apply, map_orderEmbOfFin_univ]⟩
  refine (le_sensitivity_sq_of_sum_ne_zero fun h ↦ mem_support_iff.1 hm ?_).trans
    (Nat.pow_le_pow_left (sensitivity_extend_le (e := e) (a := fun _ ↦ false)) 2)
  have hsum : ∑ z : Fin #m.support → Bool, ∏ i, spin z i = 0 := by
    simp [spin_eq_boolSign, ← Fintype.prod_sum fun _ ↦ boolSign, h0]
  rw [← he, coeff_indicator_map_eq_sum_spin hp hpf]
  simp_rw [mul_sub, mul_one, sum_sub_distrib, hsum, h, sub_zero, mul_zero]

end TauCeti
