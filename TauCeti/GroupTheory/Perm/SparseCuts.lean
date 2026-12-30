/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.Push

/-!
# Cuts on a sparse permutation orbit

Let `σ` be a permutation, `T` a marked set and `J` a natural number. A cut is a point whose
next `J` iterates avoid `T`. If no three marks occur with both positive gaps at most `J`,
every point has a cut from one to `2 * J + 1` steps back. After a cut, up to and including a
given endpoint with no intervening cut, a mark occurs only at offset `J + 1` or at the endpoint.

## Main definitions

* `Equiv.Perm.IsOrbitCut`: the next `J` iterates of the point avoid the marked set.

## Main results

* `Equiv.Perm.isOrbitCut_zpow_iff`: a cut at offset `a` excludes marks in `(a, a + J]`.
* `Equiv.Perm.exists_isOrbitCut_zpow_neg`: with no three marks separated by two positive gaps
  at most `J`, there is a cut between one and `2 * J + 1` steps back from every point.
* `Equiv.Perm.eq_add_one_or_eq_of_mem_of_isOrbitCut`: under the same sparsity condition, after a
  cut and through an endpoint with no intervening cuts, marks occur only at offset `J + 1` or
  at the endpoint.

## References

* ShortGRH roadmap `SelmerBoundsForAnticyclotomicTwists`, §3.3, the cut selection for sparse
  b-letters in the proof of the bound on cup products.
-/

public section

namespace Equiv.Perm

variable {α : Type*} {σ : Perm α} {T : Set α} {J : ℕ} {x : α}

/-- A point is a cut if each of its next `J` iterates lies outside the marked set `T`. -/
def IsOrbitCut (σ : Perm α) (T : Set α) (J : ℕ) (x : α) : Prop :=
  ∀ i ∈ Set.Ioc (0 : ℤ) (J : ℤ), (σ ^ i) x ∉ T

/-- At offset `a`, being a cut means there are no marks at offsets in `(a, a + J]`. -/
theorem isOrbitCut_zpow_iff (a : ℤ) :
    σ.IsOrbitCut T J ((σ ^ a) x) ↔ ∀ b ∈ Set.Ioc a (a + J), (σ ^ b) x ∉ T := by
  rw [IsOrbitCut]
  constructor
  · intro h b hb
    obtain ⟨hba, hbJ⟩ := hb
    have hh := h (b - a) ⟨by omega, by omega⟩
    rwa [← mul_apply, ← zpow_add, Int.sub_add_cancel] at hh
  · rintro h i ⟨hi0, hiJ⟩
    rw [← mul_apply, ← zpow_add]
    exact h (i + a) ⟨by omega, by omega⟩

/-- If three marks cannot occur with both positive gaps at most `J`, a cut lies between
one and `2 * J + 1` steps back from any point. -/
theorem exists_isOrbitCut_zpow_neg (σ : Perm α) (T : Set α) (J : ℕ)
    (h_sparse : ∀ y ∈ T, ∀ {i j : ℤ},
      i ∈ Set.Ioc (0 : ℤ) J → j ∈ Set.Ioc (0 : ℤ) J →
      (σ ^ i) y ∈ T → (σ ^ j) ((σ ^ i) y) ∉ T) (x : α) :
    ∃ k ∈ Set.Icc (1 : ℤ) (2 * J + 1), σ.IsOrbitCut T J ((σ ^ (-k)) x) := by
  by_contra h
  push Not at h
  have hmark (a : ℤ) (ha : -(2 * (J : ℤ) + 1) ≤ a) (ha' : a < 0) :
      ∃ b ∈ Set.Ioc a (a + J), (σ ^ b) x ∈ T := by
    have hn := h (-a) ⟨by omega, by omega⟩
    rw [Int.neg_neg, isOrbitCut_zpow_iff] at hn
    push Not at hn
    exact hn
  -- A failed cut locates a mark. Testing J+1 steps before it locates an earlier mark.
  obtain ⟨a, ⟨ha0, haJ⟩, haT⟩ := hmark (-1) (by omega) (by omega)
  obtain ⟨b, ⟨hb0, hbJ⟩, hbT⟩ := hmark (a - J - 1) (by omega) (by omega)
  obtain ⟨c, ⟨hc0, hcJ⟩, hcT⟩ := hmark (b - J - 1) (by omega) (by omega)
  apply h_sparse _ hcT (i := b - c) (j := a - b) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  · simpa only [← mul_apply, ← zpow_add, Int.sub_add_cancel] using hbT
  · simpa only [← mul_apply, ← zpow_add, Int.sub_add_cancel] using haT

/-- Suppose three marks cannot occur with both positive gaps at most `J`. After a cut at `x`,
if no offset strictly between zero and `n` is a cut, any mark at offset `0 < i ≤ n` has
`i = J + 1` or `i = n`. -/
theorem eq_add_one_or_eq_of_mem_of_isOrbitCut
    (h_sparse : ∀ y ∈ T, ∀ {i j : ℤ},
      i ∈ Set.Ioc (0 : ℤ) J → j ∈ Set.Ioc (0 : ℤ) J →
      (σ ^ i) y ∈ T → (σ ^ j) ((σ ^ i) y) ∉ T)
    (hx : σ.IsOrbitCut T J x) {n i : ℤ}
    (hn : ∀ a ∈ Set.Ioo (0 : ℤ) n, ¬ σ.IsOrbitCut T J ((σ ^ a) x))
    (hi : i ∈ Set.Ioc (0 : ℤ) n) (hTi : (σ ^ i) x ∈ T) : i = J + 1 ∨ i = n := by
  rcases hi.2.eq_or_lt with heq | hlt
  · exact Or.inr heq
  left
  by_contra hne
  have hJ : (J : ℤ) + 1 < i := by
    rw [IsOrbitCut] at hx
    have hiJ : ¬ i ≤ (J : ℤ) := fun hle ↦ hx i ⟨hi.1, hle⟩ hTi
    omega
  have hmark (a : ℤ) (ha : a ∈ Set.Ioo 0 n) :
      ∃ b ∈ Set.Ioc a (a + J), (σ ^ b) x ∈ T := by
    have h := hn a ha
    rw [isOrbitCut_zpow_iff] at h
    push Not at h
    exact h
  -- The two failed cuts show that this interior mark has a nearby mark on both sides.
  obtain ⟨b, ⟨hb0, hbJ⟩, hbT⟩ := hmark (i - J - 1) ⟨by omega, by omega⟩
  obtain ⟨c, ⟨hc0, hcJ⟩, hcT⟩ := hmark i ⟨hi.1, hlt⟩
  apply h_sparse _ hbT (i := i - b) (j := c - i) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  · simpa only [← mul_apply, ← zpow_add, Int.sub_add_cancel] using hTi
  · simpa only [← mul_apply, ← zpow_add, Int.sub_add_cancel] using hcT

end Equiv.Perm
