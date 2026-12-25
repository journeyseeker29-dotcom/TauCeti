/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.Basic

/-!
# The product of the linear factors over a finite field

Over a finite field `K` with `q` elements, the polynomial `X ^ q - X` is monic of degree `q` and
has every element of `K` as a simple root (`FiniteField.roots_X_pow_card_sub_X`), so it is the
product of the linear factors `X - a` over all `a : K`.

Substituting a polynomial `h` for `X` gives `∏ a : K, (h - a) = h ^ q - h`, the identity behind
Berlekamp's factorization algorithm.

## Main results

* `TauCeti.FiniteField.prod_X_sub_C_eq_X_pow_card_sub_X`: `∏ a : K, (X - a) = X ^ q - X`.
* `Polynomial.prod_sub_C_eq_pow_card_sub`: `∏ a : K, (h - a) = h ^ q - h` for every `h : K[X]`.
-/

public section

open Polynomial

namespace TauCeti.FiniteField

variable (K : Type*) [Field K] [Fintype K]

/-- Over a finite field `K` with `q` elements, `X ^ q - X` is the product of the linear factors
`X - a` over all `a : K`. -/
theorem prod_X_sub_C_eq_X_pow_card_sub_X :
    ∏ a : K, (X - C a) = (X ^ Fintype.card K - X : K[X]) := by
  have hcard : 1 < Fintype.card K := Fintype.one_lt_card
  have hroots := _root_.FiniteField.roots_X_pow_card_sub_X K
  have h := prod_multiset_X_sub_C_of_monic_of_roots_card_eq
    (monic_X_pow_sub (p := (X : K[X])) (by rw [degree_X]; exact_mod_cast hcard))
    (by rw [natDegree_X_pow_sub_X hcard, hroots]; simp)
  rwa [hroots] at h

end TauCeti.FiniteField

namespace Polynomial

variable {K : Type*} [Field K] [Fintype K]

/-- `∏_{a ∈ K} (h - a) = h ^ q - h`: the factorization `∏_{a ∈ K} (X - a) = X ^ q - X` with `h`
substituted for `X`. -/
theorem prod_sub_C_eq_pow_card_sub (h : K[X]) :
    ∏ a : K, (h - C a) = h ^ Fintype.card K - h := by
  simpa [prod_comp] using
    congrArg (fun P : K[X] ↦ P.comp h) (TauCeti.FiniteField.prod_X_sub_C_eq_X_pow_card_sub_X K)

end Polynomial
