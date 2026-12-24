/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
public import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Bergström's inequality for finitely supported sums

`Finset.sq_sum_div_le_sum_sq_div` is Bergström's inequality (Sedrakyan's lemma) for a sum over a
finite set on which all weights are positive. This file has the version for `finsum`, over an
arbitrary index type and with weights that may vanish.

## Main results

* `TauCeti.sq_finsum_div_le_finsum_sq_div`: `(∑ᶠ i, f i) ^ 2 / ∑ᶠ i, g i ≤ ∑ᶠ i, f i ^ 2 / g i` in a
  linearly ordered semifield in which `a ≤ b` gives `b = a + c` for some `c`, for weights `g ≥ 0`
  such that `f` vanishes wherever `g` does.
-/

public section

namespace TauCeti

/-- **Bergström's inequality** for `finsum`, in a linearly ordered semifield in which `a ≤ b` gives
`b = a + c` for some `c` (`ExistsAddOfLE`; every linearly ordered field is one): the weights `g` are
nonnegative and `f` vanishes wherever `g` does. If `g` has infinite support, then `∑ᶠ i, g i = 0`
and the left side is `0`. -/
theorem sq_finsum_div_le_finsum_sq_div {ι R : Type*} [Semifield R] [LinearOrder R]
    [IsStrictOrderedRing R] [ExistsAddOfLE R] {f g : ι → R} (hg0 : ∀ i, 0 ≤ g i)
    (h : ∀ i, g i = 0 → f i = 0) :
    (∑ᶠ i, f i) ^ 2 / ∑ᶠ i, g i ≤ ∑ᶠ i, f i ^ 2 / g i := by
  obtain hg | hg := (Function.support g).finite_or_infinite
  · have hf : Function.support f ⊆ hg.toFinset := fun i hi ↦ by simpa using mt (h i) hi
    have hfg : (Function.support fun i ↦ f i ^ 2 / g i) ⊆ hg.toFinset := by
      simp +contextual [Set.subset_def]
    rw [finsum_eq_sum_of_support_subset f hf, finsum_eq_sum_of_support_subset _ hfg,
      finsum_eq_sum_of_support_subset g hg.coe_toFinset.ge]
    exact Finset.sq_sum_div_le_sum_sq_div _ f fun i hi ↦ (hg0 i).lt_of_ne' (by simpa using hi)
  · rw [finsum_of_infinite_support hg, div_zero]
    exact finsum_nonneg fun i ↦ div_nonneg (sq_nonneg _) (hg0 i)

end TauCeti
