/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.IsPrimePow
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.Radical.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import TauCeti.RingTheory.UniqueFactorizationDomain.SubsetProduct

/-!
# Complements on normalized factors

In a unique factorization monoid with a normalization, an element is irreducible exactly when its
normalized factors, counted with multiplicity, consist of a single element. This complements
Mathlib's `UniqueFactorizationMonoid.normalizedFactors_irreducible`, which computes the normalized
factors of an irreducible element.

A multiplicative equivalence that commutes with the normalizations maps the normalized factors of
an element, with their multiplicities, to those of its image. Mathlib's
`UniqueFactorizationMonoid.normalizedFactorsEquiv` is the underlying bijection of sets of factors.

A nonzero element is associated to the product of the powers `p ^ e`, where `p` runs over its
distinct prime factors and `e` is the multiplicity of `p`. In a principal ideal domain these powers
are pairwise coprime, so the Chinese remainder theorem applies to them.

## Main results

* `UniqueFactorizationMonoid.card_normalizedFactors_eq_one_iff`: `a` has exactly one normalized
  factor, counted with multiplicity, if and only if `a` is irreducible.
* `UniqueFactorizationMonoid.isPrimePow_iff_card_primeFactors_eq_one`: a normalized
  element is a prime power if and only if it has exactly one distinct normalized factor.
* `UniqueFactorizationMonoid.normalizedFactors_map_of_forall_mem`: a monoid homomorphism
  preserves the factor multiset of a nonzero element if each factor maps to a normalized
  irreducible.
* `UniqueFactorizationMonoid.normalizedFactors_map_mulEquiv`: normalized factors are compatible
  with multiplicative equivalences that commute with the normalizations.
* `UniqueFactorizationMonoid.associated_prod_pow_count_primeFactors`: a nonzero element is
  associated to the product of the prime powers exactly dividing it.
* `UniqueFactorizationMonoid.pairwise_isCoprime_pow_count_primeFactors`: in a principal ideal
  domain, these prime powers are pairwise coprime.
-/

public section

namespace UniqueFactorizationMonoid

variable {α : Type*} [CommMonoidWithZero α] [NormalizationMonoid α] [UniqueFactorizationMonoid α]

/-- An element of a unique factorization monoid has exactly one normalized factor, counted with
multiplicity, if and only if it is irreducible. -/
theorem card_normalizedFactors_eq_one_iff {a : α} :
    (normalizedFactors a).card = 1 ↔ Irreducible a := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [normalizedFactors_irreducible h, Multiset.card_singleton]⟩
  obtain ⟨q, hq⟩ := Multiset.card_eq_one.mp h
  have ha : a ≠ 0 := by rintro rfl; simp at h
  -- `a` is associated to the product of its normalized factors, which is the irreducible `q`.
  have hprod := prod_normalizedFactors ha
  rw [hq, Multiset.prod_singleton] at hprod
  exact hprod.irreducible
    (irreducible_of_normalized_factor q (hq ▸ Multiset.mem_singleton_self q))

/-- A normalized element is a positive power of a prime exactly when it has one distinct
normalized factor. Normalization rules out an extra unit multiplying the power. -/
theorem isPrimePow_iff_card_primeFactors_eq_one {α : Type*}
    [CommMonoidWithZero α] [StrongNormalizationMonoid α] [UniqueFactorizationMonoid α]
    {a : α} (ha : normalize a = a) :
    IsPrimePow a ↔ (primeFactors a).card = 1 := by
  classical
  constructor
  · rintro ⟨p, n, hp, hn, rfl⟩
    rw [primeFactors_pow _ hn.ne', ← toFinset_normalizedFactors,
      normalizedFactors_irreducible hp.irreducible, Multiset.toFinset_singleton,
      Finset.card_singleton]
  · intro h
    rw [← toFinset_normalizedFactors] at h
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h
    have hm : p ∈ normalizedFactors a := Multiset.mem_toFinset.mp (by simp [hp])
    have ha₀ : a ≠ 0 := by rintro rfl; simp at hm
    refine ⟨p, _, prime_of_normalized_factor _ hm, Multiset.count_pos.mpr hm, ?_⟩
    simpa only [Finset.prod_singleton] using
      TauCeti.finset_prod_pow_count_normalizedFactors ha₀ ha hp.subset

/- Adapted from the proof of `UniqueFactorizationMonoid.normalizedFactors_map_mulEquiv`
in this module at commit `ace39dcd22ec4338d336f87187ccb7ba22c67cd4`. -/
/-- A monoid homomorphism maps the normalized factors of a nonzero element to those of its
image, with multiplicities, if it sends each such factor to a normalized irreducible. -/
theorem normalizedFactors_map_of_forall_mem {β F : Type*} [CommMonoidWithZero β]
    [NormalizationMonoid β] [UniqueFactorizationMonoid β] [FunLike F α β] [MonoidHomClass F α β]
    (f : F) {a : α} (ha : a ≠ 0)
    (hf : ∀ x ∈ normalizedFactors a, Irreducible (f x) ∧ normalize (f x) = f x) :
    normalizedFactors (f a) = (normalizedFactors a).map f := by
  rw [← ((prod_normalizedFactors ha).map f).normalizedFactors_eq, map_multiset_prod,
    normalizedFactors_prod_eq _ (Multiset.forall_mem_map_iff.mpr fun x hx ↦ (hf x hx).1),
    Multiset.map_map]
  exact Multiset.map_congr rfl fun x hx ↦ (hf x hx).2

/-- A multiplicative equivalence `f` that commutes with `normalize` maps the multiset of
normalized factors of `a` to that of `f a`. -/
theorem normalizedFactors_map_mulEquiv {β F : Type*} [CommMonoidWithZero β]
    [NormalizationMonoid β] [UniqueFactorizationMonoid β] [EquivLike F α β] [MulEquivClass F α β]
    {f : F} (hf : ∀ x, normalize (f x) = f (normalize x)) (a : α) :
    normalizedFactors (f a) = (normalizedFactors a).map f := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  refine normalizedFactors_map_of_forall_mem f ha fun x hx ↦
    ⟨(MulEquiv.irreducible_iff f).mpr (irreducible_of_normalized_factor x hx), ?_⟩
  rw [hf, normalize_normalized_factor x hx]

/-- A nonzero `a` is associated to the product of the powers `p ^ e`, where `p` runs over the
distinct prime factors of `a` and `e` is the multiplicity of `p` in `a`. -/
theorem associated_prod_pow_count_primeFactors [DecidableEq α] {a : α} (ha : a ≠ 0) :
    Associated a (∏ p : primeFactors a, (p : α) ^ (normalizedFactors a).count (p : α)) := by
  rw [Finset.prod_coe_sort (primeFactors a) fun p ↦ p ^ (normalizedFactors a).count p,
    ← toFinset_normalizedFactors, ← Finset.prod_multiset_count]
  exact (prod_normalizedFactors ha).symm

open scoped Function in
/-- In a principal ideal domain, the powers `p ^ e` of the distinct prime factors `p` of `a`, with
`e` the multiplicity of `p` in `a`, are pairwise coprime. -/
theorem pairwise_isCoprime_pow_count_primeFactors {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [NormalizationMonoid R] [DecidableEq R] (a : R) :
    Pairwise (IsCoprime on fun p : primeFactors a ↦
      (p : R) ^ (normalizedFactors a).count (p : R)) := fun p p' hne ↦
  (pairwise_primeFactors_isRelPrime p.property p'.property
    (Subtype.coe_injective.ne hne)).isCoprime.pow

end UniqueFactorizationMonoid
