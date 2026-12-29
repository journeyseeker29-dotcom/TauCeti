/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.DiscreteSeries.FlenstedJensen
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic

/-!
# Flensted–Jensen invariance on a zero-weight block

## Main results

* `TauCeti.DiscreteSeries.flenstedJensen_mul_eq_of_eq_one_of_ne_zero`: zero-weight row invariance.
* `TauCeti.DiscreteSeries.flenstedJensen_mul_eq_of_sub_one_eq_submatrix_one_mul`: block invariance.

* The zero-weight translation step in `src/New/Appendix/DiscreteSeries/Localization.lean` of
  <https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh>
  (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Matrix

namespace TauCeti.DiscreteSeries

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ} {l : ι → ℤ}

/-- An invertible left translator that is sign-block-diagonal, is block triangular for the lowest
`K`-type, and fixes the rows of nonzero weight leaves the coefficient unchanged. -/
theorem flenstedJensen_mul_eq_of_eq_one_of_ne_zero {x : GL ι ℂ}
    (hx : compactPart ε x.val = x.val) (htri : x.val.BlockTriangular (lowestKType ε l))
    (hrow : ∀ i j, lowestKType ε l i ≠ 0 → x.val i j = (1 : Matrix ι ι ℂ) i j)
    (g : Matrix ι ι ℂ) : flenstedJensen ε l (x.val * g) = flenstedJensen ε l g := by
  simp only [flenstedJensen_def, compactPart_mul_of_compactPart_eq_left hx]
  have hnorm : (x.val * compactPart ε g)⁻¹ * (x.val * g) = (compactPart ε g)⁻¹ * g := by
    rw [Matrix.mul_inv_rev, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul_cancel_left _ _ x.det_ne_zero.isUnit]
  simp only [hnorm, flenstedJensenIntegral_def, Matrix.mul_assoc,
    principalMinorProd_mul_of_eq_one_of_ne_zero x.det_ne_zero htri hrow]

/-- A left translator supported on a block of constant sign and zero lowest `K`-type weight
leaves Flensted–Jensen's coefficient unchanged. -/
theorem flenstedJensen_mul_eq_of_sub_one_eq_submatrix_one_mul {X : Type*} [Fintype X]
    {σ : X → ι} {c : ℤˣ} (hsign : ∀ i, ε (σ i) = c) (hweight : ∀ i, lowestKType ε l (σ i) = 0)
    {x : GL ι ℂ} {u : Matrix X X ℂ}
    (hx : x.val - 1 = (1 : Matrix ι ι ℂ).submatrix id σ * (u * (1 : Matrix ι ι ℂ).submatrix σ id))
    (g : Matrix ι ι ℂ) : flenstedJensen ε l (x.val * g) = flenstedJensen ε l g := by
  refine flenstedJensen_mul_eq_of_eq_one_of_ne_zero ?_ ?_ ?_ g
  · simpa only [noncompactPart_eq_zero_of_sub_one_eq_submatrix_one_mul hsign hx, add_zero] using
      compactPart_add_noncompactPart ε x.val
  · intro i j hij
    have hne : i ≠ j := fun h ↦ hij.ne (congrArg (lowestKType ε l) h).symm
    refine apply_eq_zero_of_sub_one_eq_submatrix_one_mul hx hne ?_
    by_contra! h
    obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := h
    exact (ne_of_gt hij) ((hweight a).trans (hweight b).symm)
  · intro i j hi
    have hi' : i ∉ Set.range σ := fun ⟨a, ha⟩ ↦ hi (ha ▸ hweight a)
    apply sub_eq_zero.mp
    simpa only [← Matrix.sub_apply, hx] using submatrix_one_mul_apply_eq_zero
      (u * (1 : Matrix ι ι ℂ).submatrix σ id) hi' j

end TauCeti.DiscreteSeries
