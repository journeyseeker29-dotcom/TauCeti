/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.Coefficient

/-!
# Factorization of vacuum coefficients over the finite places

The vacuum coefficient of a product of finite unitary points with disjoint supports factors as
the product of their coefficients. In particular, cutting a point along a conjugation-stable set
and its complement factors the coefficient into the contributions from the two sets of places.
These identities supply the multiplicativity used to factor sums of vacuum coefficients.

## Main results

* `TauCeti.WeilData.vacuumCoeff_mul_of_disjoint` gives the coefficient of a product with disjoint
  supports.
* `TauCeti.WeilData.vacuumCoeff_eq_vacuumCoeff_cut_mul_vacuumCoeff_cut_compl`
  factors the coefficient along a conjugation-stable set of places and its complement.

## Provenance

The disjoint-support identity is `New.SiegelWeil.vacuumCoeff_mul_of_disjoint` in
`grh/src/Lib/SiegelWeil/UnramifiedSeries/VacuumCoefficients.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at commit `72fead1` (Apache 2.0, Copyright 2026
Anthropic, PBC). Here it follows from `TauCeti.WeilData.finMultiplier_mul_of_mem_supportedOn_compl`.
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open TauCeti.GlobalNumberFields.HeckeCharacter

namespace TauCeti.WeilData

open finiteAdelicUnitaryGroup

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n : Type*} [Fintype n] [DecidableEq n]

/-- The vacuum coefficient of a product of finite unitary points with disjoint supports is the
product of their vacuum coefficients. -/
theorem vacuumCoeff_mul_of_disjoint (M : ℕ) (b : normOneAutomorphicCharacters E)
    {S T : Set (HeightOneSpectrum (𝓞 E))} (hST : Disjoint S T)
    {g h : finiteAdelicUnitaryGroup E n} (hg : g ∈ supportedOn E n S)
    (hh : h ∈ supportedOn E n T) :
    W.vacuumCoeff M b (g * h) = W.vacuumCoeff M b g * W.vacuumCoeff M b h := by
  have hΔ := W.finMultiplier_mul_of_mem_supportedOn_compl hg
    (supportedOn_mono hST.subset_compl_left hh)
  simp only [vacuumCoeff_def, Subgroup.coe_mul, hΔ, map_mul, Units.val_mul, mul_pow, mul_inv_rev]
  ac_rfl

/-- For a conjugation-stable set of finite places, the vacuum coefficient of a finite unitary
point is the product of the coefficients of its cuts along the set and its complement. -/
theorem vacuumCoeff_eq_vacuumCoeff_cut_mul_vacuumCoeff_cut_compl (M : ℕ)
    (b : normOneAutomorphicCharacters E)
    {S : Set (HeightOneSpectrum (𝓞 E))} (hS : conjPlace ⁻¹' S = S)
    (g : finiteAdelicUnitaryGroup E n) :
    W.vacuumCoeff M b g = W.vacuumCoeff M b (cut E n S hS g) *
      W.vacuumCoeff M b (cut E n Sᶜ (by rw [Set.preimage_compl, hS]) g) := by
  have hSc : conjPlace ⁻¹' Sᶜ = Sᶜ := by rw [Set.preimage_compl, hS]
  simpa only [cut_mul_cut_compl] using
    W.vacuumCoeff_mul_of_disjoint M b disjoint_compl_right
      (cut_mem_supportedOn hS g) (cut_mem_supportedOn hSc g)

end TauCeti.WeilData
