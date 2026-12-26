/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import Mathlib.RingTheory.Ideal.Pointwise

/-!
# Inertia groups and adic valuations

Let `R` be a Dedekind domain with fraction field `L`, and let a group `G` act compatibly on `R` and
`L` by ring automorphisms. An element of the inertia group of a height-one prime `v` of `R` acts
trivially on `R / v`. This file extends that statement from `R` to the `v`-integral elements of
`L`, and deduces that an inertia element cannot change the sign of an element whose valuation is
attained by a fixed element, when the residue characteristic is not two. This is how tame inertia
acts on square roots.

## Main results

* `IsDedekindDomain.HeightOneSpectrum.valuation_smul_sub_lt_one_of_mem_inertia`: an inertia
  element is trivial modulo the maximal ideal on every `v`-integral element of `L`.
* `IsDedekindDomain.HeightOneSpectrum.smul_eq_self_of_mem_inertia_of_valuation_eq`: if `2 ∉ v`,
  an inertia element that sends `x` to `x` or `-x` fixes `x`, provided it fixes an element with the
  same valuation as `x`.
-/

public section

namespace IsDedekindDomain.HeightOneSpectrum

variable {R L G : Type*} [CommRing R] [IsDedekindDomain R] [Field L] [Algebra R L]
  [IsFractionRing R L] [Group G] [MulSemiringAction G L] [MulSemiringAction G R]
  [SMulDistribClass G R L] {v : HeightOneSpectrum R} {σ : G}

/-- An element `σ` of the inertia group of `v` satisfies `σ x ≡ x` modulo the maximal ideal of the
valuation ring of `v`, for every `v`-integral element `x` of the fraction field. -/
theorem valuation_smul_sub_lt_one_of_mem_inertia (hσ : σ ∈ v.asIdeal.inertia G) {x : L}
    (hx : v.valuation L x ≤ 1) : v.valuation L (σ • x - x) < 1 := by
  obtain ⟨n, ⟨d, hd⟩, hnd⟩ := v.exists_primeCompl_mul_eq_of_integer x hx
  -- `σ d ≡ d` is a unit at `v`, and `(σ x - x) σ(d) = (σ n - n) - x (σ d - d)`.
  have hint (r : R) : v.valuation L (algebraMap R L (σ • r - r)) < 1 :=
    (v.valuation_lt_one_iff_mem _).mpr (Ideal.mem_inertia.mp hσ r)
  have hσd : v.valuation L (algebraMap R L (σ • d)) = 1 := by
    refine v.valuation_eq_one_iff_notMem.mpr fun hmem ↦ hd ?_
    simpa using sub_mem hmem (Ideal.mem_inertia.mp hσ d)
  have hσnd : σ • x * algebraMap R L (σ • d) = algebraMap R L (σ • n) := by
    rw [algebraMap.smul', algebraMap.smul', ← smul_mul', hnd]
  have hkey : (σ • x - x) * algebraMap R L (σ • d) =
      algebraMap R L (σ • n - n) - x * algebraMap R L (σ • d - d) := by
    rw [map_sub, map_sub, ← hσnd, ← hnd]
    ring
  calc v.valuation L (σ • x - x)
      = v.valuation L ((σ • x - x) * algebraMap R L (σ • d)) := by rw [map_mul, hσd, mul_one]
    _ < 1 := by
      rw [hkey]
      refine Valuation.map_sub_lt _ (hint n) ?_
      rw [map_mul]
      exact (mul_le_of_le_one_left' hx).trans_lt (hint d)

/-- **Inertia fixes square roots of fixed valuation.** Let `v` be a prime with `2 ∉ v`, and let
`σ` be an element of its inertia group with `σ x = x` or `σ x = -x`. If `σ` fixes an element `c`
with the same `v`-adic valuation as `x`, then `σ` fixes `x`. -/
theorem smul_eq_self_of_mem_inertia_of_valuation_eq (h2 : (2 : R) ∉ v.asIdeal)
    (hσ : σ ∈ v.asIdeal.inertia G) {x c : L} (hx : σ • x = x ∨ σ • x = -x) (hc : σ • c = c)
    (hxc : v.valuation L x = v.valuation L c) : σ • x = x := by
  rcases eq_or_ne c 0 with rfl | hc0
  · obtain rfl : x = 0 := by simpa using hxc
    exact hc
  refine hx.resolve_right fun hneg ↦ ?_
  have hw : v.valuation L (x / c) = 1 := by
    rw [map_div₀, hxc, div_self ((Valuation.ne_zero_iff _).mpr hc0)]
  have hlt := valuation_smul_sub_lt_one_of_mem_inertia hσ hw.le
  have h2' : v.valuation L (2 : L) = 1 := by
    rw [← map_ofNat (algebraMap R L) 2]
    exact v.valuation_eq_one_iff_notMem.mpr h2
  rw [smul_div₀', hneg, hc, show -x / c - x / c = -(2 * (x / c)) by ring, Valuation.map_neg,
    map_mul, h2', hw, mul_one] at hlt
  exact lt_irrefl _ hlt

end IsDedekindDomain.HeightOneSpectrum
