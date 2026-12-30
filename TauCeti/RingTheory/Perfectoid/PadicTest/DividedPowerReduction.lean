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

variable [Perfectoid.IsIntegralPerfectoid p R]
  (hΛ : RingHom.ker (fontaineTheta R p) ≤
    (factorialDvdPowIdeal Λ).comap (algebraMap (WittVector p (PreTilt R p)) Λ))

include hΛ in
private theorem periodBaseChangeUnit_properties (c : PadicTest p R) :
    let η := (periodBaseChangeAdj Λ).unit.app ((wittVectorTilt p R).obj c)
    (∀ x : WittVector p (PreTilt R p),
      η.hom (WittVector.map (PreTilt.map p c.structureMap) x) =
        algebraMap Λ ((periodAlg Λ).obj c) (algebraMap (WittVector p (PreTilt R p)) Λ x)) ∧
      RingHom.ker (fontaineTheta c.ProdRing p) ≤
        (factorialDvdPowIdeal ((periodAlg Λ).obj c)).comap η.hom.toRingHom := by
  let η := (periodBaseChangeAdj Λ).unit.app ((wittVectorTilt p R).obj c)
  have happ (x : WittVector p (PreTilt R p)) :
      η.hom (WittVector.map (PreTilt.map p c.structureMap) x) =
        algebraMap Λ ((periodAlg Λ).obj c) (algebraMap (WittVector p (PreTilt R p)) Λ x) := by
    have he := (CommAlgCat.algebraMap_wittVector_obj p (tilt.obj c) x).trans
      (congrArg (fun f : PreTilt R p →+* c.TiltRing ↦ WittVector.map f x) c.algebraMap_tiltRing)
    rw [← he]
    exact (η.hom.commutes x).trans (CommAlgCat.algebraMap_restrictScalarsObj _ _ x)
  refine ⟨happ, ?_⟩
  rw [← WittVector.map_ker_fontaineTheta c.structureMap, Ideal.map_le_iff_le_comap]
  intro x hx
  refine Ideal.mem_comap.mpr (Ideal.mem_comap.mpr ?_)
  have hm := map_mem_factorialDvdPowIdeal (algebraMap Λ ((periodAlg Λ).obj c)) (hΛ hx)
  rw [← happ x] at hm
  exact hm

/-- The ring of a `p`-adic test maps to its period algebra modulo the factorial-divisibility
ideal, sending `θ_S(w)` to the class of `1 ⊗ w` in the completed tensor product. -/
def toPeriodAlgFactorialDvdPowQuotient (c : PadicTest p R) :
    c.ProdRing →+* (periodAlg Λ).obj c ⧸ factorialDvdPowIdeal ((periodAlg Λ).obj c) :=
  let η := (periodBaseChangeAdj Λ).unit.app ((wittVectorTilt p R).obj c)
  toQuotFactorialDvdPowIdealOfFontaineTheta p η.hom.toRingHom
    Perfectoid.IsIntegralPerfectoid.surjective_fontaineTheta
    (periodBaseChangeUnit_properties Λ hΛ c).2

/-- On Fontaine representatives, the reduction map sends `θ_S(w)` to the image of `1 ⊗ w`. -/
@[simp]
theorem toPeriodAlgFactorialDvdPowQuotient_fontaineTheta (c : PadicTest p R)
    (w : (wittVectorTilt p R).obj c) :
    toPeriodAlgFactorialDvdPowQuotient Λ hΛ c (fontaineTheta c.ProdRing p w) =
      Ideal.Quotient.mk _
        (AdicCompletion.of _ _ (1 ⊗ₜ[WittVector p (PreTilt R p)] w) : (periodAlg Λ).obj c) := by
  let η := (periodBaseChangeAdj Λ).unit.app ((wittVectorTilt p R).obj c)
  have he := toQuotFactorialDvdPowIdealOfFontaineTheta_fontaineTheta p
    (A := c.ProdRing) (D := (periodAlg Λ).obj c) η.hom.toRingHom
    Perfectoid.IsIntegralPerfectoid.surjective_fontaineTheta
    (periodBaseChangeUnit_properties Λ hΛ c).2 w
  exact he.trans <| congrArg (Ideal.Quotient.mk _) <|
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
  let g := (wittVectorTilt p R).map f
  let w' := g.hom w
  have hw : w' = WittVector.map (PreTilt.map p f.toRingHom) w := by
    exact (CommAlgCat.wittVector_map_hom_apply p (tilt.map f) w).trans <|
      congrArg (fun φ ↦ WittVector.map φ w) (c.coe_tiltAlgHom f)
  have hθ : fontaineTheta d.ProdRing p w' = f.toRingHom (fontaineTheta c.ProdRing p w) :=
    (congrArg (fontaineTheta d.ProdRing p) hw).trans (WittVector.theta_natural f.toRingHom w)
  simp only [RingHom.comp_apply, ← hθ,
    toPeriodAlgFactorialDvdPowQuotient_fontaineTheta Λ hΛ c w,
    toPeriodAlgFactorialDvdPowQuotient_fontaineTheta Λ hΛ d w', Ideal.quotientMap_mk]
  have hn := congrArg (fun φ ↦ (CommAlgCat.Hom.hom φ) w)
    ((periodBaseChangeAdj Λ).unit.naturality g).symm
  simp only [CommAlgCat.hom_comp, Functor.id_map] at hn
  have hunit := CommAlgCat.completedExtendRestrictScalarsAdj_unit_app_hom
    (WittVector p (PreTilt R p)) Λ (Ideal.span {(p : WittVector p (PreTilt R p))})
    (Submodule.fg_span_singleton _)
  exact congrArg (Ideal.Quotient.mk _) <|
    (congrArg ((periodAlg Λ).map f).hom (hunit ((wittVectorTilt p R).obj c) w).symm).trans
      (hn.trans (hunit ((wittVectorTilt p R).obj d) w'))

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
  let η := (periodBaseChangeAdj Λ).unit.app ((wittVectorTilt p R).obj c)
  have he := toQuotFactorialDvdPowIdealOfFontaineTheta_fontaineTheta p
    (A := c.ProdRing) (D := (periodAlg Λ).obj c) η.hom.toRingHom
    Perfectoid.IsIntegralPerfectoid.surjective_fontaineTheta
    (periodBaseChangeUnit_properties Λ hΛ c).2 (WittVector.map (PreTilt.map p c.structureMap) w)
  simp only [RingHom.comp_apply, ← WittVector.theta_natural c.structureMap w,
    toQuotFactorialDvdPowIdealOfFontaineTheta_fontaineTheta p
      (algebraMap (WittVector p (PreTilt R p)) Λ) _ hΛ w, Ideal.quotientMap_mk]
  exact he.trans (congrArg (Ideal.Quotient.mk _) ((periodBaseChangeUnit_properties Λ hΛ c).1 w))

end TauCeti.PadicTest
