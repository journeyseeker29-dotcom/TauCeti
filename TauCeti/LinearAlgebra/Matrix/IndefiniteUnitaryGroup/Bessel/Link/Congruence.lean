/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Link.Basic
import Mathlib.RingTheory.Ideal.BigOperators
import TauCeti.Algebra.Star.Pi
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation
import TauCeti.LinearAlgebra.Matrix.SesquilinearForm

/-!
# Congruence of pairings between split links

The link of an invertible matrix for a split form records the middle parts of a vector and its
inverse image, both orthogonal to the standard isotropic frame. Suppose two such matrices agree
modulo an ideal and the first preserves the form modulo that ideal. The first-part pairing
minus the second-part pairing belongs to the ideal. For a principal
ideal this gives the divisibility needed to scale the difference of the two forms on link
vectors with integral lifts.

This is the congruence underlying `New.Filling.HasIntegralLifts.isIntMatrix_linkForm` in
`src/New/Spanning/RemainingTerms/Cut.lean` of
[riemann-hypothesis][source] (revision `bc0e48a9c6`).

[source]: https://github.com/leanprover-community/riemann-hypothesis
-/

public section

open Matrix

namespace TauCeti

variable {R : Type*} [CommRing R] [StarRing R] {r : ℕ} {μ : Type*} [Fintype μ] [DecidableEq μ]

local notation "ι" => SplitIndex r μ
local notation "Mat" => Matrix ι ι R

/-- For invertible matrices `g` and `g'` congruent modulo `I`, if `g` preserves the split form
modulo `I`, then `diag(T, -T)` pairs vectors of their links into `I`. Here `T` is the middle Gram
matrix of the split form. -/
theorem splitLink_form_sub_mem_ideal_of_congr {T : Matrix μ μ R} {g g' : GL ι R} {I : Ideal R}
    (hg : ∀ a b : ι → R, star ((g : Mat) *ᵥ a) ⬝ᵥ splitGram r T *ᵥ ((g : Mat) *ᵥ b) -
      star a ⬝ᵥ splitGram r T *ᵥ b ∈ I)
    (hI : ∀ i j, ((g' : Mat) - (g : Mat)) i j ∈ I)
    {p q : μ ⊕ μ → R} (hp : p ∈ splitLink T g) (hq : q ∈ splitLink T g') :
    toLinearMapₛₗ₂' R (starRingEnd R) (RingHom.id R) T (p ∘ Sum.inl) (q ∘ Sum.inl) -
      toLinearMapₛₗ₂' R (starRingEnd R) (RingHom.id R) T (p ∘ Sum.inr) (q ∘ Sum.inr) ∈ I := by
  rw [mem_splitLink_iff_mem_isometryLink, LinearMap.mem_isometryLink_iff] at hp hq
  obtain ⟨x, y, hxy, hp⟩ := hp
  obtain ⟨x', y', hxy', hq⟩ := hq
  simp only [Prod.mk.injEq] at hp hq
  rw [← hp.1, ← hq.1, ← hp.2, ← hq.2,
    ← toLinearMapₛₗ₂'_splitGram_eq_splitClass T x x',
    ← toLinearMapₛₗ₂'_splitGram_eq_splitClass T y y']
  simp only [toLinearMapₛₗ₂'_apply', starRingEnd_comp_eq_star]
  have forward (A : GL ι R) {v w : ι → R} (h : matrixLinearEquiv A⁻¹ v = w) :
      (A : Mat) *ᵥ w = v := by
    have hinv : (↑A⁻¹ : Mat) *ᵥ v = w :=
      (matrixGeneralLinearEquiv_apply A⁻¹ v).symm.trans h
    rw [← hinv, GeneralLinearGroup.mulVec_inv_mulVec]
  rw [← forward g hxy, ← forward g' hxy']
  have hchange :
      star ((g : Mat) *ᵥ y) ⬝ᵥ splitGram r T *ᵥ ((g' : Mat) *ᵥ y') -
        star ((g : Mat) *ᵥ y) ⬝ᵥ splitGram r T *ᵥ ((g : Mat) *ᵥ y') ∈ I := by
    rw [← dotProduct_sub, ← mulVec_sub, ← sub_mulVec]
    simp only [dotProduct, mulVec]
    exact I.sum_mem fun i _ ↦ I.mul_mem_left _ <|
      I.sum_mem fun j _ ↦ I.mul_mem_left _ <|
        I.sum_mem fun k _ ↦ I.mul_mem_right _ (hI j k)
  simpa only [sub_add_sub_cancel] using I.add_mem hchange (hg y y')

/-- The signed pairing between links of congruent matrices belongs to the congruence ideal when
one matrix is an isometry of the split form. -/
theorem splitLink_form_sub_mem_ideal_of_isometry {T : Matrix μ μ R} {g g' : GL ι R}
    (hg : g ∈ unitaryGroupOf (splitGram r T)) {I : Ideal R}
    (hI : ∀ i j, ((g' : Mat) - (g : Mat)) i j ∈ I)
    {p q : μ ⊕ μ → R} (hp : p ∈ splitLink T g) (hq : q ∈ splitLink T g') :
    toLinearMapₛₗ₂' R (starRingEnd R) (RingHom.id R) T (p ∘ Sum.inl) (q ∘ Sum.inl) -
      toLinearMapₛₗ₂' R (starRingEnd R) (RingHom.id R) T (p ∘ Sum.inr) (q ∘ Sum.inr) ∈ I := by
  refine splitLink_form_sub_mem_ideal_of_congr (fun a b ↦ ?_) hI hp hq
  rw [(mem_unitaryGroupOf_iff_forall_dotProduct.1 hg) a b, sub_self]
  exact I.zero_mem

end TauCeti
