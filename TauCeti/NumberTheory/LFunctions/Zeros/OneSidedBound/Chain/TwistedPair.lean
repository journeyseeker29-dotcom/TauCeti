/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.TwistModulus
public import TauCeti.NumberTheory.ModularForms.ThetaLift.CriticalPair.Ratio

/-!
# Critical pairs at the twist modulus

For admissible data, a ramified critical pair twisted by an `m`-fold twist with `1 ≤ m`
has a tame presentation at every positive auxiliary depth. Its inverse has the opposite
weight and inverse residue character. For normalized uniformizers, the L-value product at
the support of the same twist modulus factors into the untwisted product, the twist norm
raised to the square of the critical point, and the square of the ratio product. The same
formula holds for the inverse character.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.exists_isTameFor_twistModulus_mul_and_inv`: the
  two tame presentations at the twist modulus.
* `TauCeti.OneSidedBound.AdmissibleData.normOnePartialLValueProd_twistModulus_mul_eq` and
  `normOnePartialLValueProd_twistModulus_mul_inv_eq`: the two L-value product identities.

## References

* `New.Data.CriticalPair.isTameFor_mul_and_lValueProd_eq` in
  [grh-lean, New/Determinant/Chain/Moduli.lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public noncomputable section

open IsDedekindDomain NumberField TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "E" => P.hostField (22 * D.e)

variable [IsCMField (P.hostField (22 * D.e))] {m c t B : ℕ}
  {p : CriticalPair (P.hostCMType (22 * D.e)) D.auxiliaryPrimePlaces t B}

/-- A critical pair ramified at the auxiliary places stays tame after twisting by an `m`-fold
twist with `1 ≤ m`, at every positive auxiliary depth `c`. Its inverse is tame for the same
ideal with the opposite weight and inverse residue character. -/
theorem exists_isTameFor_twistModulus_mul_and_inv
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) (hp : p.IsRamified) (hm : 1 ≤ m) (hc : c ≠ 0) :
    ∃ χ : (𝓞 E ⧸ D.twistModulus ξ c)ˣ →* Circle,
      (P.hostCMType (22 * D.e)).IsTameFor (D.twistModulus ξ c)
        (p.character * ξ.toTameCharacter.toContinuousMonoidHom)
        (fun w ↦ -(p.negWeight w : ℤ)) χ ∧
      (P.hostCMType (22 * D.e)).IsTameFor (D.twistModulus ξ c)
        (p.character * ξ.toTameCharacter.toContinuousMonoidHom)⁻¹
        (fun w ↦ (p.negWeight w : ℤ)) χ⁻¹ := by
  classical
  obtain ⟨χ, hχ⟩ := hp.exists_isTameFor_mul_twist hm ξ (D.disjoint_auxiliaryPrimePlaces_modulus ξ)
    (fun w ↦ (D.twistModulus_le_asIdeal_iff ξ hc w).symm) (D.twistModulus_ne_top ξ hc)
  exact ⟨χ, hχ, by simpa only [Pi.neg_apply, neg_neg] using hχ.inv⟩

/-- At the support of the twist modulus of positive auxiliary depth `c`, the L-value product
of the twisted critical pair equals the untwisted product times the twist norm to the square
of the critical point and the squared ratio product, for normalized uniformizers `ϖ`. -/
theorem normOnePartialLValueProd_twistModulus_mul_eq
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    (ϖ : ∀ v : HeightOneSpectrum (𝓞 E), (v.adicCompletion E)ˣ)
    (hϖ : ∀ v, Valued.v (ϖ v : v.adicCompletion E) = WithZero.exp (-1)) (hc : c ≠ 0) :
    normOnePartialLValueProd (p.automorphicCharacter * ξ.toTameCharacter.automorphicCharacter) ϖ
        (Modulus.ofIdeal (D.twistModulus ξ c) (D.twistModulus_ne_bot ξ c)).support p.point =
      normOnePartialLValueProd p.automorphicCharacter ϖ D.auxiliaryPrimePlaces p.point *
        (ξ.modulusNorm : ℝ) ^ p.point ^ 2 * p.ratioProd ϖ ξ.toTameCharacter ^ 2 := by
  classical
  have hS : ((Modulus.ofIdeal (D.twistModulus ξ c) (D.twistModulus_ne_bot ξ c)).support :
      Set (HeightOneSpectrum (𝓞 E))) = ↑D.auxiliaryPrimePlaces ∪ ↑ξ.modulus := by
    rw [← Finset.coe_union]
    exact Finset.coe_inj.mpr (Finset.ext (D.mem_support_ofIdeal_twistModulus_iff ξ hc))
  rw [hS, ξ.modulusNorm_def, Nat.cast_prod]
  exact CriticalPair.normOnePartialLValueProd_union_mul hϖ p ξ.toTameCharacter
    (D.disjoint_auxiliaryPrimePlaces_modulus ξ)

/-- For normalized uniformizers `ϖ` and positive auxiliary depth `c`, the product of L-values
of the inverse twisted character at the twist modulus has the same factorization into the
untwisted product, the twist norm raised to the square of the critical point, and the squared
ratio product. -/
theorem normOnePartialLValueProd_twistModulus_mul_inv_eq
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    (ϖ : ∀ v : HeightOneSpectrum (𝓞 E), (v.adicCompletion E)ˣ)
    (hϖ : ∀ v, Valued.v (ϖ v : v.adicCompletion E) = WithZero.exp (-1)) (hc : c ≠ 0) :
    normOnePartialLValueProd (p.automorphicCharacter * ξ.toTameCharacter.automorphicCharacter)⁻¹ ϖ
        (Modulus.ofIdeal (D.twistModulus ξ c) (D.twistModulus_ne_bot ξ c)).support p.point =
      normOnePartialLValueProd p.automorphicCharacter ϖ D.auxiliaryPrimePlaces p.point *
        (ξ.modulusNorm : ℝ) ^ p.point ^ 2 * p.ratioProd ϖ ξ.toTameCharacter ^ 2 := by
  rw [normOnePartialLValueProd_inv,
    D.normOnePartialLValueProd_twistModulus_mul_eq ξ ϖ hϖ hc]

end TauCeti.OneSidedBound.AdmissibleData
