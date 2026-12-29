/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.IdealFamily.TopPoints
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.RelativeProduct
import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Excision

/-!
# Transport of relative cup product support

Suppose two ideal families `L` and `L'` agree on the zero locus of `J`. The diagonal pullback
of a product class relative to the unit loci of `L` and `J` then has a lift relative to the
unit locus of `L'`, for coefficients with Zariski descent. The diagonal pullback first factors
through the quotient relative to the intersection of the unit locus of `L'` with the union of
those of `L` and `J`. Excision extends the class from this quotient to the desired one.

This applies to a relative class multiplied by a diagonal-supported projective-line class:
the pullbacks of the same ideal family along the two sections agree wherever their diagonal
ideal vanishes.

## Main results

* `CategoryTheory.IdealFamily.exists_relativeProduct_supported_of_eq_on_botLocus`
  lifts the diagonal pullback to the relative quotient for `L'.topLocus`.

## Provenance

The support step is adapted from `New.Variety.IdealFamily.exists_move_kernel_of_eq_imp_eq`
(`src/Lib/PadicComparison/Duality/LineIntegration.lean`) in
[riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c6),
Apache 2.0, Copyright 2026 Anthropic, PBC.
-/

public section

open CategoryTheory Limits Abelian

universe t w w' v u

namespace CategoryTheory.IdealFamily

variable {C : Type u} [Category.{v} C] {ι : C ⥤ CommRingCat.{w'}}
  [HasExt.{t} (C ⥤ AddCommGrpCat.{max u v w})]

local notation "P" => Functor.obj (Functor.const C) PUnit.{max u v w + 1}
local notation "Q[" U "]" => cokernel (Functor.whiskerRight (Subfunctor.ι U) AddCommGrpCat.free)
local notation "π[" U "]" =>
  cokernel.π (Functor.whiskerRight (Subfunctor.ι U) AddCommGrpCat.free)

/-- If `L` and `L'` agree wherever `J` is zero, a diagonal pullback of a class from the tensor
of the relative quotients for `L.topLocus` and `J.topLocus` has a lift to the relative quotient
for `L'.topLocus`. The two sides are compared after forgetting supports. -/
theorem exists_relativeProduct_supported_of_eq_on_botLocus
    {F : C ⥤ AddCommGrpCat.{max u v w}} (hF : HasZariskiDescent.{t} ι F)
    (hmax : ∀ (c : C) (m : Ideal (ι.obj c)), m.IsMaximal →
      ∃ (d : C) (f : c ⟶ d), RingHom.ker (ι.map f).hom = m)
    {L L' J : IdealFamily ι} (heq : ∀ c : C, J.ideal c = ⊥ → L.ideal c = L'.ideal c)
    {n : ℕ} (δ : Ext.{t} (((objectwiseTensor C).obj Q[L.topLocus.{max u v w}]).obj
      Q[J.topLocus.{max u v w}]) F n) :
    ∃ γ : Ext.{t} Q[L'.topLocus.{max u v w}] F n,
      (Ext.mk₀ π[L'.topLocus.{max u v w}]).comp γ (zero_add n) =
        (Ext.mk₀ (π[(⊥ : Subfunctor P)] ≫
          Subfunctor.relFreeToTensor L.topLocus J.topLocus (𝟙 P) (𝟙 P) bot_le)).comp δ
          (zero_add n) := by
  let U := L.topLocus.{max u v w}
  let U' := L'.topLocus.{max u v w}
  let V := J.topLocus.{max u v w}
  let W := U' ⊓ (U ⊔ V)
  have hW : W ≤ U' := inf_le_left
  have hWV : W ≤ U.preimage (𝟙 P) ⊔ V.preimage (𝟙 P) := by
    simpa only [Subfunctor.preimage_id] using (inf_le_right : W ≤ U ⊔ V)
  let r := W.relativeFreeMap U' (𝟙 P) (hW.trans U'.preimage_id.ge)
  let d := Subfunctor.relFreeToTensor U V (𝟙 P) (𝟙 P) hWV
  have hdense : (W.preimage U'.ι).IsDenseFor.{t} F :=
    hF _ (isZariskiLocallyTop_preimage_topLocus_inf_sup hmax heq)
  have hr : IsExtEquivFor.{t} F r := hdense.isExtEquivFor_relativeFreeMap_id hW
  obtain ⟨γ, hγ⟩ := (hr.bijective n).surjective ((Ext.mk₀ d).comp δ (zero_add n))
  simp only [Ext.precomp, Ext.bilinearComp_apply_apply] at hγ
  have hπ : π[W] ≫ r = π[U'] := by
    simp only [r, Subfunctor.π_comp_relativeFreeMap, Functor.whiskerRight_id', Category.id_comp]
  have hdiag : π[W] ≫ d = π[(⊥ : Subfunctor P)] ≫
      Subfunctor.relFreeToTensor U V (𝟙 P) (𝟙 P) bot_le := by
    simp only [d, Subfunctor.relFreeToTensor_def, Subfunctor.π_comp_relativeFreeMap_assoc]
  refine ⟨γ, ?_⟩
  calc
    (Ext.mk₀ π[U']).comp γ (zero_add n) =
        (Ext.mk₀ π[W]).comp ((Ext.mk₀ r).comp γ (zero_add n)) (zero_add n) := by
      rw [Ext.mk₀_comp_mk₀_assoc, hπ]
    _ = (Ext.mk₀ (π[W] ≫ d)).comp δ (zero_add n) := by
      rw [hγ, Ext.mk₀_comp_mk₀_assoc]
    _ = _ := by rw [hdiag]

end CategoryTheory.IdealFamily
