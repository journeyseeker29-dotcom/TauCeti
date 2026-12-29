/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AddChar
import TauCeti.Algebra.Group.AddChar.Star

/-!
# The self-adjoint part of a CM adele

The standard additive character of a CM number field's adeles takes the same value at an adele
and its self-adjoint part. This lets one project the argument of the character to the
self-adjoint adeles before evaluating it.

## Main results

* `TauCeti.GlobalNumberFields.adeleAddChar_star`: the standard adelic character is invariant
  under conjugation.
* `TauCeti.GlobalNumberFields.adeleAddChar_inv_two_smul_add_star`: the standard adelic character
  takes the same value at `x` and `(x + star x) / 2`.
-/

public section

open NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.GlobalNumberFields

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- The standard additive character of the adeles of a CM field is invariant under conjugation. -/
@[simp]
theorem adeleAddChar_star (x : 𝔸[E]) :
    adeleAddChar E (star x.1, star x.2) = adeleAddChar E x := by
  rw [adeleAddChar_apply, adeleAddChar_apply]
  exact congrArg₂ (· * ·) (infiniteAdeleAddChar_star x.1) (finiteAdeleAddChar_star x.2)

/-- Evaluating the standard character on the self-adjoint part of a CM adele gives the same
value as evaluating it on the adele itself. -/
theorem adeleAddChar_inv_two_smul_add_star (x : 𝔸[E]) :
    adeleAddChar E ((2 : E)⁻¹ • (x.1 + star x.1), (2 : E)⁻¹ • (x.2 + star x.2)) =
      adeleAddChar E x := by
  rw [adeleAddChar_apply, adeleAddChar_apply]
  refine congrArg₂ (· * ·) ?_ (finiteAdeleAddChar_inv_two_smul_add_star x.2)
  let : Invertible (2 : E) := invertibleOfNonzero two_ne_zero
  simpa only [invOf_eq_inv] using
    AddChar.map_invOf_two_smul_add_star E (infiniteAdeleAddChar E) infiniteAdeleAddChar_star x.1

end TauCeti.GlobalNumberFields
