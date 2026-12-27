/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.SpecialLinearGroup

/-!
# The special linear group of `n → R` and matrices of determinant one

Mathlib's `Matrix.SpecialLinearGroup.toLin'_equiv` identifies the matrix group `SL(n, R)` with the
special linear group of the module `n → R`. This file records that a matrix acts through it by
multiplication of vectors.

## Main results

* `Matrix.SpecialLinearGroup.toLin'_equiv_apply`: `toLin'_equiv A` is the map `v ↦ A *ᵥ v`.
-/

public section

namespace Matrix.SpecialLinearGroup

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- The isomorphism from `SL(n, R)` to the special linear group of `n → R` sends `A` to the map
`v ↦ A *ᵥ v`. -/
@[simp]
theorem toLin'_equiv_apply (A : SpecialLinearGroup n R) (v : n → R) :
    toLin'_equiv A v = A.val *ᵥ v :=
  toLin'_apply A v

end Matrix.SpecialLinearGroup
