/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.RingTheory.Valuation.ValuationSubring

import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Realizing specializations by valuation subrings

A field-valued point of a scheme extends over a valuation subring of its own field with closed
point over any specialization of its image. This gives valuative arcs with a prescribed generic
point. For a family of field-valued points with finite image, each point in the closure of that
image is the centre of an arc extending one member of the family.

## Main results

* `AlgebraicGeometry.Scheme.Hom.specializes_iff_exists_valuationSubring`: a specialization of
  a field-valued point is exactly a centre of an extension to a valuation subring of the field.
* `AlgebraicGeometry.Scheme.exists_valuationSubring_of_mem_closure_range`: if the images of a
  family of field-valued points form a finite set, every point in its closure is a centre of
  an extension of some member of the family.

## References

* Compare the use of valuation subrings in Mathlib's
  `AlgebraicGeometry.ValuativeCriterion.Existence.specializingMap` (Stacks Project, Tag 01KE).
-/

public section

open CategoryTheory IsLocalRing

universe u

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} {K : Type u} [Field K]

/-- A point specializes from the image of a `K`-point if and only if it is the image of the
closed point of an extension to the spectrum of a valuation subring of `K`. -/
theorem Hom.specializes_iff_exists_valuationSubring (f : Spec (.of K) ⟶ X) {x : X} :
    f (closedPoint (CommRingCat.of K)) ⤳ x ↔
      ∃ (V : ValuationSubring K) (g : Spec (.of V) ⟶ X),
        Spec.map (CommRingCat.ofHom V.subtype) ≫ g = f ∧
          g (closedPoint (CommRingCat.of V)) = x := by
  constructor
  · intro h
    let ψ : X.presheaf.stalk x ⟶ CommRingCat.of K :=
      X.presheaf.stalkSpecializes h ≫ stalkClosedPointTo f
    obtain ⟨V, hV, hlocal⟩ := IsLocalRing.exists_factor_valuationRing ψ.hom
    let φ : X.presheaf.stalk x →+* V := ψ.hom.codRestrict V.toSubring hV
    have hφ : IsLocalHom (CommRingCat.ofHom φ).hom := by
      rw [CommRingCat.hom_ofHom]
      exact hlocal
    have hcomp : CommRingCat.ofHom φ ≫ CommRingCat.ofHom V.subtype = ψ := by
      refine CommRingCat.hom_ext (RingHom.ext fun a ↦ ?_)
      rw [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom,
        CommRingCat.hom_ofHom, ValuationSubring.subtype_apply]
      exact RingHom.codRestrict_apply ψ.hom V.toSubring hV a
    refine ⟨V, Spec.map (CommRingCat.ofHom φ) ≫ X.fromSpecStalk x, ?_, ?_⟩
    · rw [← Spec.map_comp_assoc, hcomp]
      dsimp only [ψ]
      rw [Spec.map_comp_assoc, SpecMap_stalkSpecializes_fromSpecStalk,
        Spec_stalkClosedPointTo_fromSpecStalk]
    · let q := closedPoint (CommRingCat.of V)
      calc
        (Spec.map (CommRingCat.ofHom φ) ≫ X.fromSpecStalk x) q =
            X.fromSpecStalk x (Spec.map (CommRingCat.ofHom φ) q) :=
          Hom.comp_apply (Spec.map (CommRingCat.ofHom φ)) (X.fromSpecStalk x) q
        _ = X.fromSpecStalk x (closedPoint (X.presheaf.stalk x)) :=
          congrArg (X.fromSpecStalk x) (Spec_closedPoint (f := CommRingCat.ofHom φ))
        _ = x := fromSpecStalk_closedPoint
  · rintro ⟨V, g, hg, hx⟩
    rw [← hg, ← hx]
    let q := closedPoint (CommRingCat.of K)
    exact (Hom.comp_apply (Spec.map (CommRingCat.ofHom V.subtype)) g q).symm ▸
      (specializes_closedPoint (Spec.map (CommRingCat.ofHom V.subtype) q)).map g.continuous

/-- If the images of a family of `K`-points form a finite set, every point in its closure is
the centre of an extension of one member to the spectrum of a valuation subring of `K`. -/
theorem exists_valuationSubring_of_mem_closure_range {ι : Type*} (f : ι → (Spec (.of K) ⟶ X))
    (hfin : (Set.range fun i ↦ f i (closedPoint (CommRingCat.of K))).Finite) {x : X}
    (hx : x ∈ closure (Set.range fun i ↦ f i (closedPoint (CommRingCat.of K)))) :
    ∃ (i : ι) (V : ValuationSubring K) (g : Spec (.of V) ⟶ X),
      Spec.map (CommRingCat.ofHom V.subtype) ≫ g = f i ∧
        g (closedPoint (CommRingCat.of V)) = x := by
  have hclosure :
      closure (Set.range fun i ↦ f i (closedPoint (CommRingCat.of K))) =
        ⋃ y ∈ Set.range (fun i ↦ f i (closedPoint (CommRingCat.of K))), closure {y} := by
    rw [← hfin.closure_biUnion, Set.biUnion_of_singleton]
  rw [hclosure] at hx
  obtain ⟨y, hy, hx⟩ := Set.mem_iUnion₂.mp hx
  obtain ⟨i, rfl⟩ := hy
  obtain ⟨V, g, hrestriction, hcentre⟩ :=
    (f i).specializes_iff_exists_valuationSubring.mp (specializes_iff_mem_closure.mpr hx)
  exact ⟨i, V, g, hrestriction, hcentre⟩

end AlgebraicGeometry.Scheme
