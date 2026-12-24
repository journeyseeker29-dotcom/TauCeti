/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
import TauCeti.Algebra.BigOperators.Finprod

/-!
# Splitting a finitely supported product at a finite set

`TauCeti.finprod_eq_prod_mul_finprod_compl` splits a finitely supported product at a finset, with
the second factor indexed by the subtype of the complement. This file has the form in which the
second factor is a product over the members of the complement.

## Main results

* `TauCeti.finprod_eq_prod_mul_finprod_mem_compl`, `TauCeti.finsum_eq_sum_add_finsum_mem_compl`: a
  finitely supported product (sum) in a commutative monoid is the product (sum) over a finset times
  (plus) the product (sum) over its complement.
-/

public section

namespace TauCeti

/-- In a commutative monoid, a finitely supported product is the product over a finset `T` times
the product over the members of the complement of `T`. -/
@[to_additive /-- In an additive commutative monoid, a finitely supported sum is the sum over a
finset `T` plus the sum over the members of the complement of `T`. -/]
theorem finprod_eq_prod_mul_finprod_mem_compl {ι M : Type*} [CommMonoid M] {f : ι → M}
    (hf : Function.HasFiniteMulSupport f) (T : Finset ι) :
    ∏ᶠ i, f i = (∏ i : T, f i) * ∏ᶠ i ∈ (↑T : Set ι)ᶜ, f i := by
  rw [finprod_eq_prod_mul_finprod_compl hf T, finprod_subtype_eq_finprod_cond (f := f) (· ∉ T)]
  simp only [Set.mem_compl_iff, Finset.mem_coe]

end TauCeti
