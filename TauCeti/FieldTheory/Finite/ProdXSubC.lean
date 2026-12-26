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

Evaluating at an element `x` of a commutative `K`-algebra gives `∏ a : K, (x - a) = x ^ q - x`. For
a polynomial `h` this is `∏ a : K, (h - a) = h ^ q - h`, the identity behind Berlekamp's
factorization algorithm.

## Main results

* `TauCeti.FiniteField.prod_X_sub_C_eq_X_pow_card_sub_X`: `∏ a : K, (X - a) = X ^ q - X`.
* `TauCeti.FiniteField.prod_sub_algebraMap_eq_pow_card_sub`: `∏ a : K, (x - a) = x ^ q - x` for
  every element `x` of a commutative `K`-algebra.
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

/-- In a commutative algebra over a finite field `K` with `q` elements, `x ^ q - x` is the product
of the translates `x - a` over all `a : K`. -/
theorem prod_sub_algebraMap_eq_pow_card_sub {A : Type*} [CommRing A] [Algebra K A] (x : A) :
    ∏ a : K, (x - algebraMap K A a) = x ^ Fintype.card K - x := by
  simpa [map_prod] using congrArg (aeval x) (prod_X_sub_C_eq_X_pow_card_sub_X K)

end TauCeti.FiniteField

namespace Polynomial

variable {K : Type*} [Field K] [Fintype K]

/-- `∏_{a ∈ K} (h - a) = h ^ q - h`: the case `A = K[X]` of
`TauCeti.FiniteField.prod_sub_algebraMap_eq_pow_card_sub`. -/
theorem prod_sub_C_eq_pow_card_sub (h : K[X]) :
    ∏ a : K, (h - C a) = h ^ Fintype.card K - h :=
  TauCeti.FiniteField.prod_sub_algebraMap_eq_pow_card_sub K h

end Polynomial
