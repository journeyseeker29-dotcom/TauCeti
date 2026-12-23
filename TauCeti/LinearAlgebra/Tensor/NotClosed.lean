/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Tensor.RankLE
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.LinearAlgebra.Matrix.SemiringInverse
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.Ring

/-!
# Tensors of rank at most `r ≥ 2` are not closed

For at least three parties and `2 ≤ r ≤ n p`, the tensors of rank at most `r` do not form a closed
set, over any field with a topology in which `0` is not isolated.

On three parties the limit is the direct sum of the tensor
`e₀ ⊗ e₀ ⊗ e₀ + e₀ ⊗ e₁ ⊗ e₁ + e₁ ⊗ e₀ ⊗ e₁` of multiplication in the dual numbers and the
diagonal tensors `eᵢ ⊗ eᵢ ⊗ eᵢ` for `2 ≤ i < r`; every further party carries the factor `e₀`.
Adding `t e₁ ⊗ e₁ ⊗ e₁` with `t ≠ 0` gives a tensor of rank at most `r`, because
`t⁻¹ (e₀ + t e₁) ⊗ (e₀ + t e₁) ⊗ e₁ + e₀ ⊗ e₀ ⊗ (e₀ - t⁻¹ e₁)` is the perturbed first summand.
The limit itself is not a sum of `r` products. The case `r = 2` in the format `(2, 2, 2)` is
`TauCeti.CoordTensor.tensorRank_wTensor`.

## Main results

* `TauCeti.not_isClosed_setOf_isRankLE_of_ne`: the tensors of rank at most `r ≥ 2` are not closed
  if three distinct parties have dimension at least `r` and no party has dimension `0`.
* `TauCeti.not_isClosed_setOf_isRankLE`: the same with at least three parties, all of dimension at
  least `r`.

## References

* W. Hackbusch, *Tensor Spaces and Numerical Tensor Calculus*, Springer Series in Computational
  Mathematics 42, Springer, 2012: Lemma 9.11, p. 255, for `r = 2`.
* V. de Silva and L.-H. Lim, *Tensor rank and the ill-posedness of the best low-rank approximation
  problem*, SIAM J. Matrix Anal. Appl. 30 (2008), 1084–1127, for general `r`.
-/

public section

open Filter Finset Matrix
open scoped Topology

namespace TauCeti

/-- The entry at `(a, b, c)` of the limit tensor plus `t e₁ ⊗ e₁ ⊗ e₁`; the limit is `t = 0`. -/
private def limitCoeff {F : Type*} [Zero F] [One F] (t : F) (r a b c : ℕ) : F :=
  if a = 1 ∧ b = 1 ∧ c = 1 then t
  else if (c < 2 ∧ a + b = c) ∨ (2 ≤ c ∧ c < r ∧ a = c ∧ b = c) then 1 else 0

/-- For `t ≠ 0` and `r ≥ 2` the array `limitCoeff t r` is a sum of `r` products. -/
private theorem exists_sum_range_eq_limitCoeff {F : Type*} [Field F] {t : F} (ht : t ≠ 0) {r : ℕ}
    (hr : 2 ≤ r) : ∃ u v : ℕ → ℕ → F, ∀ a b c,
      ∑ i ∈ range r, u a i * u b i * v c i = limitCoeff t r a b c := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hr
  let u : ℕ → ℕ → F := fun a i ↦ match i with
    | 0 => if a = 0 then 1 else if a = 1 then t else 0
    | 1 => if a = 0 then 1 else 0
    | i + 2 => if a = i + 2 then 1 else 0
  let v : ℕ → ℕ → F := fun c i ↦ match i with
    | 0 => if c = 1 then t⁻¹ else 0
    | 1 => if c = 0 then 1 else if c = 1 then -t⁻¹ else 0
    | i + 2 => if c = i + 2 then 1 else 0
  refine ⟨u, v, fun a b c ↦ ?_⟩
  rw [sum_range_succ', sum_range_succ']
  rcases a with _ | _ | a <;> rcases b with _ | _ | b <;> rcases c with _ | _ | c <;>
    simp [u, v, limitCoeff, ht]

/-- Over a nontrivial commutative semiring and for `r ≥ 2`, the `r × r × r` array
`limitCoeff 0 r` is not a sum of `r` products. -/
private theorem not_forall_sum_eq_limitCoeff {F : Type*} [CommSemiring F] [Nontrivial F] {r : ℕ}
    (hr : 2 ≤ r) (A B C : Matrix (Fin r) (Fin r) F) :
    ¬ ∀ a b c : Fin r, ∑ i, A a i * B b i * C c i = limitCoeff 0 r a b c := by
  intro h
  let z : Fin r := ⟨0, by omega⟩
  let o : Fin r := ⟨1, by omega⟩
  have hmul (a b : Fin r) :
      C *ᵥ (fun i ↦ A a i * B b i) = fun c : Fin r ↦ limitCoeff 0 r a b c := funext fun c ↦ by
    rw [← h a b c]
    exact sum_congr rfl fun i _ ↦ mul_comm _ _
  -- The unit vectors are among these images of `C`, so `C` has a right inverse `D`.
  let D : Matrix (Fin r) (Fin r) F := .of fun i k ↦ A (if (k : ℕ) = 1 then z else k) i * B k i
  have hCD : C * D = 1 := by
    ext c k
    rw [mul_apply, one_apply]
    simp only [D, of_apply, mul_comm (C c _), h, limitCoeff, Fin.ext_iff]
    split_ifs <;> simp_all [z] <;> omega
  have hinj {x y : Fin r → F} (hxy : C *ᵥ x = C *ᵥ y) : x = y := by
    simpa [mulVec_mulVec, mul_eq_one_comm.1 hCD] using congrArg (D *ᵥ ·) hxy
  have h₁₁ : (fun i ↦ A o i * B o i) = 0 := hinj <| by
    rw [hmul, mulVec_zero]
    exact funext fun c ↦ by simp [limitCoeff, o]; omega
  have h₁₀ : (fun i ↦ A o i * B z i) = fun i ↦ A z i * B o i := hinj <| by
    simp [hmul, limitCoeff, o, z]
  -- Hence `1` is a sum of nilpotents.
  have h1 : (1 : F) = ∑ i, A z i * B o i * C o i := by simp [h, limitCoeff, o, z]
  refine not_isNilpotent_one (R := F) ?_
  rw [h1]
  refine isNilpotent_sum fun i _ ↦ (Commute.all _ _).isNilpotent_mul_right ⟨2, ?_⟩
  calc (A z i * B o i) ^ 2 = A o i * B z i * (A z i * B o i) := by
        rw [congrFun h₁₀ i, sq]
    _ = A z i * B z i * (A o i * B o i) := by ring
    _ = 0 := by rw [congrFun h₁₁ i, Pi.zero_apply, mul_zero]

variable {ι : Type*} [Fintype ι] {n : ι → ℕ} {F : Type*} [Field F] [TopologicalSpace F]
  [(𝓝[≠] (0 : F)).NeBot]

/-- **Rank `r ≥ 2` is not closed**: over a field with a topology in which `0` is not isolated, if
no party has dimension `0` and three distinct parties have dimension at least `r ≥ 2`, then the
tensors of rank at most `r` do not form a closed set. -/
theorem not_isClosed_setOf_isRankLE_of_ne [∀ p, NeZero (n p)] {p₀ p₁ p₂ : ι} (h₀₁ : p₀ ≠ p₁)
    (h₀₂ : p₀ ≠ p₂) (h₁₂ : p₁ ≠ p₂) {r : ℕ} (hr : 2 ≤ r) (h₀ : r ≤ n p₀) (h₁ : r ≤ n p₁)
    (h₂ : r ≤ n p₂) : ¬ IsClosed {T : (∀ p, Fin (n p)) → F | IsRankLE r T} := by
  classical
  intro hcl
  let O : Finset ι := univ \ {p₀, p₁, p₂}
  have hprod (f : ι → F) : ∏ p, f p = f p₀ * f p₁ * f p₂ * ∏ p ∈ O, f p := by
    rw [← prod_sdiff (subset_univ {p₀, p₁, p₂}), mul_comm, prod_insert (by simp [h₀₁, h₀₂]),
      prod_pair h₁₂, ← mul_assoc]
  let S (t : F) (x : ∀ p, Fin (n p)) : F :=
    if ∀ p ∈ O, (x p : ℕ) = 0 then limitCoeff t r (x p₀) (x p₁) (x p₂) else 0
  have hS (t : F) (ht : t ≠ 0) : IsRankLE r (S t) := by
    obtain ⟨u, v, huv⟩ := exists_sum_range_eq_limitCoeff ht hr
    refine isRankLE_iff.2 ⟨fun p y i ↦ if p ∈ O then if (y : ℕ) = 0 then 1 else 0
      else if p = p₂ then v y i else u y i, funext fun x ↦ ?_⟩
    simp only [hprod, prod_ite_mem, inter_self, prod_boole, ← sum_mul]
    simp [S, O, h₀₂, h₁₂, ← huv, Fin.sum_univ_eq_sum_range fun i ↦
      u (x p₀) i * u (x p₁) i * v (x p₂) i]
  have hlim : Tendsto S (𝓝[≠] 0) (𝓝 (S 0)) := tendsto_pi_nhds.2 fun x ↦ by
    dsimp only [S, limitCoeff]
    split_ifs
    exacts [tendsto_nhdsWithin_of_tendsto_nhds tendsto_id, tendsto_const_nhds, tendsto_const_nhds,
      tendsto_const_nhds]
  obtain ⟨A, hA⟩ := isRankLE_iff.1 (hcl.mem_of_tendsto hlim (eventually_mem_nhdsWithin.mono hS))
  -- Fix the coordinate `0` at the other parties and absorb their factors into that of `p₀`.
  refine not_forall_sum_eq_limitCoeff hr
    (fun a i ↦ A p₀ (a.castLE h₀) i * ∏ p ∈ O, A p 0 i) (fun b i ↦ A p₁ (b.castLE h₁) i)
    (fun c i ↦ A p₂ (c.castLE h₂) i) fun a b c ↦ ?_
  let x (p : ι) : Fin (n p) := Fin.ofNat (n p)
    (if p = p₀ then a else if p = p₁ then b else if p = p₂ then c else 0)
  have hx₀ : x p₀ = a.castLE h₀ := Fin.ext (by simp [x, Nat.mod_eq_of_lt (a.2.trans_le h₀)])
  have hx₁ : x p₁ = b.castLE h₁ :=
    Fin.ext (by simp [x, h₀₁.symm, Nat.mod_eq_of_lt (b.2.trans_le h₁)])
  have hx₂ : x p₂ = c.castLE h₂ :=
    Fin.ext (by simp [x, h₀₂.symm, h₁₂.symm, Nat.mod_eq_of_lt (c.2.trans_le h₂)])
  have hxO : ∀ p ∈ O, x p = 0 := fun p hp ↦ by
    simp only [O, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or] at hp
    simp [x, hp]
  have hAx := congrFun hA x
  simp only [hprod, S, hx₀, hx₁, hx₂] at hAx
  rw [ite_eq_left fun p hp ↦ by simp [hxO p hp]] at hAx
  refine .trans (sum_congr rfl fun i _ ↦ ?_) hAx.symm
  rw [prod_congr rfl fun p hp ↦ by rw [hxO p hp]]
  ring

/-- **Rank `r ≥ 2` is not closed**: over a field with a topology in which `0` is not isolated, with
at least three parties, all of dimension at least `r ≥ 2`, the tensors of rank at most `r` do not
form a closed set. -/
theorem not_isClosed_setOf_isRankLE (hι : 3 ≤ Fintype.card ι) {r : ℕ} (hr : 2 ≤ r)
    (hn : ∀ p, r ≤ n p) : ¬ IsClosed {T : (∀ p, Fin (n p)) → F | IsRankLE r T} := by
  obtain ⟨p₀, p₁, p₂, h₀₁, h₀₂, h₁₂⟩ := Fintype.two_lt_card_iff.1 hι
  have (p : ι) : NeZero (n p) := ⟨by have := hn p; omega⟩
  exact not_isClosed_setOf_isRankLE_of_ne h₀₁ h₀₂ h₁₂ hr (hn _) (hn _) (hn _)

end TauCeti
