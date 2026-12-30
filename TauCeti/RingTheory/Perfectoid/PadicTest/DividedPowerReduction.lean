/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DividedPowers.Padic.FontaineThetaReduction
public import TauCeti.RingTheory.Perfectoid.PadicTest.PeriodAlgebra

import TauCeti.RingTheory.Perfectoid.Integral.Map
import TauCeti.RingTheory.Perfectoid.Integral.Pi

/-!
# Reduction of period algebras of `p`-adic tests modulo divided powers

Write `𝔡(B)` for `TauCeti.factorialDvdPowIdeal B`. Let `R` be integral perfectoid and let
`Λ` be a `W(R♭)`-algebra whose structure map sends `ker θ_R` into `𝔡(Λ)`. For a test with ring `S`,
the map `W(S♭) → P_Λ(S♭)` sending `w` to the image of `1 ⊗ w` descends along `θ_S` to a map
`S → P_Λ(S♭) ⧸ 𝔡(P_Λ(S♭))`. This map is natural in the test.

## Provenance

The construction is from `New.Variety.testToPdReduction` in
`src/Lib/PadicComparison/Crystalline/ComparisonMap.lean` of
[grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207)
(Apache 2.0, Copyright 2026 Anthropic, PBC). Here `Λ` can be any coefficient algebra satisfying
the kernel condition.
-/

public section

noncomputable section

open CategoryTheory WittVector
open scoped TensorProduct

universe u

namespace TauCeti.PadicTest

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] [Fact ¬IsUnit (p : R)]

variable (Λ : Type u) [CommRing Λ] [Algebra (WittVector p (PreTilt R p)) Λ]

private abbrev periodBaseChangeAdj :=
  CommAlgCat.completedExtendRestrictScalarsAdj.{u, u, u} (WittVector p (PreTilt R p)) Λ
    (Ideal.span {(p : WittVector p (PreTilt R p))}) (Submodule.fg_span_singleton _)

private theorem periodBaseChangeUnit_apply_map (c : PadicTest p R)
    (x : WittVector p (PreTilt R p)) :
    ((periodBaseChangeAdj Λ).unit.app ((wittVectorTilt p R).obj c)).hom
        (WittVector.map (PreTilt.map p c.structureMap) x) =
      algebraMap Λ ((periodAlg Λ).obj c) (algebraMap (WittVector p (PreTilt R p)) Λ x) := by
  have he := (CommAlgCat.algebraMap_wittVector_obj p (tilt.obj c) x).trans
    (congrArg (fun f : PreTilt R p →+* c.TiltRing ↦ WittVector.map f x) c.algebraMap_tiltRing)
  rw [← he]
  exact (((periodBaseChangeAdj Λ).unit.app ((wittVectorTilt p R).obj c)).hom.commutes x).trans
    (CommAlgCat.algebraMap_restrictScalarsObj _ _ x)

variable [Perfectoid.IsIntegralPerfectoid p R]
  (hΛ : RingHom.ker (fontaineTheta R p) ≤
    (factorialDvdPowIdeal Λ).comap (algebraMap (WittVector p (PreTilt R p)) Λ))

include hΛ in
/-- The ring of a `p`-adic test maps to its period algebra modulo the factorial-divisibility
ideal, sending `θ_S(w)` to the class of `1 ⊗ w` in the completed tensor product. -/
def toPeriodAlgFactorialDvdPowQuotient (c : PadicTest p R) :
    c.ProdRing →+* (periodAlg Λ).obj c ⧸ factorialDvdPowIdeal ((periodAlg Λ).obj c) := by
  let η := (periodBaseChangeAdj Λ).unit.app ((wittVectorTilt p R).obj c)
  refine toQuotFactorialDvdPowIdealOfFontaineTheta p η.hom.toRingHom
    Perfectoid.IsIntegralPerfectoid.surjective_fontaineTheta ?_
  rw [← WittVector.map_ker_fontaineTheta c.structureMap, Ideal.map_le_iff_le_comap]
  intro x hx
  refine Ideal.mem_comap.mpr (Ideal.mem_comap.mpr ?_)
  have hm := map_mem_factorialDvdPowIdeal (algebraMap Λ ((periodAlg Λ).obj c)) (hΛ hx)
  rw [← periodBaseChangeUnit_apply_map Λ c x] at hm
  exact hm

/-- On Fontaine representatives, the reduction map sends `θ_S(w)` to the image of `1 ⊗ w`. -/
@[simp]
theorem toPeriodAlgFactorialDvdPowQuotient_fontaineTheta (c : PadicTest p R)
    (w : (wittVectorTilt p R).obj c) :
    toPeriodAlgFactorialDvdPowQuotient Λ hΛ c (fontaineTheta c.ProdRing p w) =
      Ideal.Quotient.mk _
        (AdicCompletion.of _ _ (1 ⊗ₜ[WittVector p (PreTilt R p)] w) : (periodAlg Λ).obj c) := by
  rw [toPeriodAlgFactorialDvdPowQuotient, toQuotFactorialDvdPowIdealOfFontaineTheta_fontaineTheta]
  exact congrArg (Ideal.Quotient.mk _) <|
    CommAlgCat.completedExtendRestrictScalarsAdj_unit_app_hom
      (WittVector p (PreTilt R p)) Λ _ _ _ w

/-- The map from the ring of a test to the divided-power quotient of its period algebra commutes
with maps of tests. -/
theorem toPeriodAlgFactorialDvdPowQuotient_natural {c d : PadicTest p R} (f : c ⟶ d) :
    (Ideal.quotientMap _ ((periodAlg Λ).map f).hom.toRingHom
        (factorialDvdPowIdeal_le_comap ((periodAlg Λ).map f).hom.toRingHom)).comp
        (toPeriodAlgFactorialDvdPowQuotient Λ hΛ c) =
      (toPeriodAlgFactorialDvdPowQuotient Λ hΛ d).comp f.toRingHom := by
  apply RingHom.ext
  intro y
  obtain ⟨w, rfl⟩ := Perfectoid.IsIntegralPerfectoid.surjective_fontaineTheta (p := p) y
  rw [RingHom.comp_apply, toPeriodAlgFactorialDvdPowQuotient_fontaineTheta, Ideal.quotientMap_mk,
    RingHom.comp_apply, ← WittVector.theta_natural f.toRingHom w,
    toPeriodAlgFactorialDvdPowQuotient_fontaineTheta]
  have hmap : ((wittVectorTilt p R).map f).hom w =
      WittVector.map (PreTilt.map p f.toRingHom) w := by
    rw [Functor.comp_map, CommAlgCat.wittVector_map_hom_apply, tilt_map, CommAlgCat.hom_ofHom,
      coe_tiltAlgHom]
  have hn := (periodBaseChangeAdj Λ).unit.naturality ((wittVectorTilt p R).map f)
  rw [← hmap]
  simpa only [CommAlgCat.hom_comp, AlgHom.comp_apply, Functor.id_map, Functor.comp_map,
    ObjectProperty.ι_map, CommAlgCat.restrictScalarsMap_hom_apply,
    CommAlgCat.completedExtendRestrictScalarsAdj_unit_app_hom] using
    congrArg (fun f ↦ Ideal.Quotient.mk _ (CommAlgCat.Hom.hom f w)) hn.symm

/-- Reduction of a test's period algebra extends the reduction map of the base coefficient
algebra along the structure map of the test. -/
theorem toPeriodAlgFactorialDvdPowQuotient_comp_structureMap (c : PadicTest p R) :
    (toPeriodAlgFactorialDvdPowQuotient Λ hΛ c).comp c.structureMap =
      (Ideal.quotientMap _ (algebraMap Λ ((periodAlg Λ).obj c))
        (factorialDvdPowIdeal_le_comap (algebraMap Λ ((periodAlg Λ).obj c)))).comp
        (toQuotFactorialDvdPowIdealOfFontaineTheta p (algebraMap (WittVector p (PreTilt R p)) Λ)
          Perfectoid.IsIntegralPerfectoid.surjective_fontaineTheta hΛ) := by
  apply RingHom.ext
  intro y
  obtain ⟨w, rfl⟩ := Perfectoid.IsIntegralPerfectoid.surjective_fontaineTheta (p := p) y
  rw [RingHom.comp_apply, ← WittVector.theta_natural c.structureMap w,
    toPeriodAlgFactorialDvdPowQuotient, toQuotFactorialDvdPowIdealOfFontaineTheta_fontaineTheta,
    RingHom.comp_apply, toQuotFactorialDvdPowIdealOfFontaineTheta_fontaineTheta,
    Ideal.quotientMap_mk]
  exact congrArg (Ideal.Quotient.mk _) (periodBaseChangeUnit_apply_map Λ c w)

end TauCeti.PadicTest
