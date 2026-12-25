/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Triangular
import TauCeti.Algebra.MvPolynomial.Units
import TauCeti.Algebra.MvPolynomial.Variables
import TauCeti.RingTheory.MvPolynomial.Automorphism.Basic

/-!
# The triangular subgroup of the automorphism group of a polynomial ring

Let the variables `σ` carry a well-founded order. An automorphism `α` of `R[X_σ]` is *triangular*
when each `α (X i)` is `u X i + g` with `u` a unit of `R` and `g` a polynomial in the variables
`X j`, `j < i`, that is, when the family `(α (X i))ᵢ` is triangular for `<` in the sense of
`MvPolynomial.IsTriangular`. The triangular automorphisms form a subgroup
`MvPolynomial.triangularSubgroup σ R`, also called the de Jonquières group: a triangular
automorphism maps each subring `R[X j : j < i]` into itself, and back-substitution shows by
induction on `i` that so does its inverse.

For the plane `R[x, y]`, see `TauCeti.RingTheory.MvPolynomial.Automorphism.Plane`.

## Main definitions

* `MvPolynomial.triangularSubgroup`: the group of triangular automorphisms.

## References

* A. van den Essen, *Polynomial Automorphisms and the Jacobian Conjecture*, Progress in
  Mathematics 190, Birkhäuser, 2000, Chapter 5.
-/

public section

namespace MvPolynomial

variable {σ R : Type*} [CommRing R] [Preorder σ]

/-- An endomorphism maps `R[X j : j < i]` into itself if its values on the variables `X j`,
`j < i`, are of triangular form. -/
private theorem apply_mem_supported_Iio {φ : MvPolynomial σ R →ₐ[R] MvPolynomial σ R} {i : σ}
    (hφ : ∀ j < i, ∃ (u : Rˣ) (g : MvPolynomial σ R),
      g ∈ supported R (Set.Iio j) ∧ φ (X j) = C (u : R) * X j + g)
    {p : MvPolynomial σ R} (hp : p ∈ supported R (Set.Iio i)) : φ p ∈ supported R (Set.Iio i) := by
  refine algHom_apply_mem_of_mem_supported (fun j hj ↦ ?_) hp
  obtain ⟨u, g, hg, h⟩ := hφ j hj
  have hX : (X j : MvPolynomial σ R) ∈ supported R (Set.Iio i) :=
    Algebra.subset_adjoin ⟨j, hj, rfl⟩
  rw [h]
  exact add_mem (mul_mem (Subalgebra.algebraMap_mem _ _) hX)
    (supported_mono (Set.Iio_subset_Iio (le_of_lt hj)) hg)

variable (σ R) in
/-- **The triangular subgroup** of the automorphism group of `R[X_σ]`, for a well-founded order on
the variables: the automorphisms `α` for which every `α (X i)` is a unit multiple of `X i` plus a
polynomial in the variables `X j` with `j < i`. -/
def triangularSubgroup [WellFoundedLT σ] :
    Subgroup (MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R) where
  carrier := {α | IsTriangular (· < ·) fun i ↦ α (X i)}
  one_mem' := isTriangular_X _
  mul_mem' {α β} hα hβ := by
    simp only [Set.mem_ofPred_eq, isTriangular_iff_supported, Set.Iio_def] at hα hβ ⊢
    intro i
    obtain ⟨u, g, hg, h⟩ := hβ i
    obtain ⟨u', g', hg', h'⟩ := hα i
    refine ⟨u * u', C (u : R) * g' + α g, add_mem (mul_mem (Subalgebra.algebraMap_mem _ _) hg')
      (apply_mem_supported_Iio (φ := α) (fun j _ ↦ hα j) hg), ?_⟩
    rw [AlgEquiv.mul_apply, h, map_add, map_mul, h', algEquiv_C, Units.val_mul, C_mul]
    ring
  inv_mem' {α} hα := by
    simp only [Set.mem_ofPred_eq, isTriangular_iff_supported, Set.Iio_def] at hα ⊢
    intro i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      obtain ⟨u, g, hg, h⟩ := hα i
      refine ⟨u⁻¹, -(C ((u⁻¹ : Rˣ) : R) * α⁻¹ g), neg_mem (mul_mem (Subalgebra.algebraMap_mem _ _)
        (apply_mem_supported_Iio (φ := (α⁻¹ : _ ≃ₐ[R] _)) ih hg)), ?_⟩
      have h' : X i = C (u : R) * α⁻¹ (X i) + α⁻¹ g := by
        rw [← algEquiv_C α⁻¹ (u : R), ← map_mul, ← map_add, ← h, AlgEquiv.aut_inv,
          α.symm_apply_apply]
      linear_combination (-C ((u⁻¹ : Rˣ) : R)) * h' - α⁻¹ (X i) * C_inv_mul_C (σ := σ) u

/-- An automorphism `α` is in the triangular subgroup when the family of the `α (X i)` is
triangular for the order of the variables. -/
@[simp]
theorem mem_triangularSubgroup [WellFoundedLT σ] {α : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R} :
    α ∈ triangularSubgroup σ R ↔ IsTriangular (· < ·) fun i ↦ α (X i) :=
  Iff.rfl

end MvPolynomial
