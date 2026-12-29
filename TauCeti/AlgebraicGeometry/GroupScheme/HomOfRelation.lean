/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import Mathlib.CategoryTheory.Sites.Over
import Mathlib.CategoryTheory.Sites.SubcanonicalOver
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.Morphisms.FormallySmooth.Lift.Torsor
import TauCeti.CategoryTheory.Comma.Over.Pullback
import TauCeti.CategoryTheory.Sites.HomOfRelation

/-!
# Homomorphisms of group schemes from relations total on an fpqc cover

Let `A`, `B`, `W` be group objects over a scheme `S` and `f : W ⟶ B` a homomorphism. A
relation `R` between the points of `W` and of `A`, stable under pull-back and quotients, whose only
points related to `1` are killed by `f`, defines a homomorphism `F : A ⟶ B` with `y ≫ F = x ≫ f`
whenever `R x y`, as soon as every member of an fpqc cover of `A` is related to some point of `W`
(`TauCeti.GroupScheme.exists_isMonHom_of_rel`). This is the case of the fpqc topology of
`CategoryTheory.GrothendieckTopology.exists_isMonHom_of_rel`.

## Main results

* `TauCeti.GroupScheme.exists_isMonHom_of_rel`: descend a homomorphism along a relation that is
  total on an fpqc cover.
* `TauCeti.GroupScheme.exists_isMonHom_of_agree_on_thickening`: Drinfeld lifting from matching
  reductions of points, when the given homomorphism kills points with trivial reduction.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/General/Geometry/PointsOfProperSchemes.lean` (`New.Variety.exists_hom_of_rel`), with
multiplicative group objects in place of additive ones. The application to nilpotent thickenings
adapts `New.Variety.drinfeld_lift` in `src/Lib/Shimura/Deformation/TangentBound.lean` of the same
source, using group objects over a scheme and a general homomorphism in place of scalar
multiplication.
-/

public section

open CategoryTheory GrothendieckTopology CartesianMonoidalCategory MonObj
open CategoryTheory.Limits AlgebraicGeometry

open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace TauCeti.GroupScheme

universe u

variable {S : AlgebraicGeometry.Scheme.{u}} {A B W : Over S} [GrpObj A] [GrpObj B] [GrpObj W]

/-- **Homomorphisms from a relation total on an fpqc cover.** Let `f : W ⟶ B` be a homomorphism of
group objects over `S`, and `R` a relation between the points of `W`
and of `A` with values in the same `S`-scheme, stable under pull-back and under quotients, such that
`x ≫ f = 1` whenever `x` is related to `1`. If every member of an fpqc cover of `A` is related to
some point of `W`, then there is a homomorphism `F : A ⟶ B` with `y ≫ F = x ≫ f` whenever `x` is
related to `y`. -/
theorem exists_isMonHom_of_rel (f : W ⟶ B) [IsMonHom f]
    (R : ∀ {T : Over S}, (T ⟶ W) → (T ⟶ A) → Prop)
    (h_nat : ∀ {T' T : Over S} {x : T ⟶ W} {y : T ⟶ A} (a : T' ⟶ T),
      R x y → R (a ≫ x) (a ≫ y))
    (h_div : ∀ {T : Over S} {x x' : T ⟶ W} {y y' : T ⟶ A},
      R x y → R x' y' → R (x / x') (y / y'))
    (h_ker : ∀ {T : Over S} (x : T ⟶ W), R x 1 → x ≫ f = 1) (P : Presieve A.left)
    (hP : P ∈ AlgebraicGeometry.Scheme.fpqcPrecoverage A.left)
    (h_total : ∀ (Z : AlgebraicGeometry.Scheme.{u}) (g : Z ⟶ A.left),
      P g → ∃ x : Over.mk (g ≫ A.hom) ⟶ W, R x (Over.homMk g)) :
    ∃ F : A ⟶ B, IsMonHom F ∧
      ∀ (T : Over S) (x : T ⟶ W) (y : T ⟶ A), R x y → y ≫ F = x ≫ f := by
  -- The points of `A` related to some point of `W` form a sieve, which contains the fpqc cover.
  let D : Sieve A :=
    { arrows _ y := ∃ x, R x y, downward_closed := fun ⟨x, hx⟩ a ↦ ⟨a ≫ x, h_nat a hx⟩ }
  have hD : Sieve.overEquiv A D ∈ AlgebraicGeometry.Scheme.fpqcTopology A.left :=
    Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition.2
      ⟨P, hP, fun Z g hg ↦ (Sieve.overEquiv_iff D g).2 (h_total Z g hg)⟩
  exact GrothendieckTopology.exists_isMonHom_of_rel f R h_nat h_div h_ker
    ((AlgebraicGeometry.Scheme.fpqcTopology.mem_over_iff D).2 hD) fun _ _ hy ↦ hy

section Thickening

open TauCeti.AlgebraicGeometry

private theorem exists_cover_with_agreeing_reductions {S₀ : Scheme.{u}} (i : S₀ ⟶ S)
    [IsClosedImmersion i] (hi : IsNilpotent i.ker) {A W : Over S} [Smooth W.hom]
    (e : (Over.pullback i).obj A ⟶ (Over.pullback i).obj W) :
    ∃ (P : Presieve A.left), P ∈ Scheme.fpqcPrecoverage A.left ∧
      ∀ (T : Scheme.{u}) (g : T ⟶ A.left), P g →
        ∃ x : Over.mk (g ≫ A.hom) ⟶ W,
          (Over.pullback i).map x = (Over.pullback i).map (Over.homMk g) ≫ e := by
  let j := pullback.fst A.hom i
  let a := e.left ≫ pullback.fst W.hom i
  have ha : a ≫ W.hom = j ≫ A.hom := by
    dsimp only [a, j]
    rw [Category.assoc, pullback.condition, pullback.condition]
    exact Over.w_assoc e i
  have hj : IsNilpotent j.ker := by
    obtain ⟨n, hn⟩ := hi
    refine ⟨n, ?_⟩
    dsimp only [j]
    rw [Scheme.IdealSheafData.ker_fst_of_isClosedImmersion, ← Scheme.IdealSheafData.comap_pow,
      hn, Scheme.IdealSheafData.comap_bot]
  -- Lift the point on the base change locally along its projection to `A`.
  choose U hU hL using fun t ↦ exists_thickeningLift_restrict (i := j) (a := a) (f := W.hom)
    hj A.hom ha t
  let cover : A.left.OpenCover := A.left.openCoverOfIsOpenCover U
    (TopologicalSpace.IsOpenCover.mk (top_le_iff.mp fun t _ ↦
      TopologicalSpace.Opens.mem_iSup.mpr ⟨t, hU t⟩))
  refine ⟨Presieve.ofArrows (fun t : A.left ↦ (U t : Scheme)) (fun t ↦ (U t).ι),
    Scheme.zariskiPrecoverage_le_fpqcPrecoverage _ cover.mem₀, ?_⟩
  rintro _ _ ⟨t⟩
  obtain ⟨l⟩ := hL t
  let y : Over.mk ((U t).ι ≫ A.hom) ⟶ A := Over.homMk (U t).ι
  let x : Over.mk ((U t).ι ≫ A.hom) ⟶ W := Over.homMk l.hom l.hom_comp
  refine ⟨x, show (Over.pullback i).map x = (Over.pullback i).map y ≫ e from ?_⟩
  let r := ((Over.pullback i).map y).left
  let jU := pullback.fst ((U t).ι ≫ A.hom) i
  have hr : jU ≫ (U t).ι = r ≫ j := by
    simp only [r, j, jU, Over.pullback_map_left, pullback.lift_fst, y, Over.mk_hom, Over.homMk_left]
  let z := (isPullback_morphismRestrict j (U t)).lift jU r hr
  have hz₁ : z ≫ (j ∣_ U t) = jU := IsPullback.lift_fst _ _ _ _
  have hz₂ : z ≫ (j ⁻¹ᵁ U t).ι = r := IsPullback.lift_snd _ _ _ _
  have hl : (j ∣_ U t) ≫ l.hom = (j ⁻¹ᵁ U t).ι ≫ a := l.comp_hom
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · calc
      ((Over.pullback i).map x).left ≫ pullback.fst W.hom i = jU ≫ l.hom := by
        simp only [Over.pullback_map_left, pullback.lift_fst, x, Over.mk_hom, Over.homMk_left, jU]
      _ = r ≫ a := by rw [← hz₁, Category.assoc, hl, ← Category.assoc, hz₂]
      _ = (((Over.pullback i).map y) ≫ e).left ≫ pullback.fst W.hom i := by
        simp only [r, a, Over.comp_left, Category.assoc]
  · exact (Over.w ((Over.pullback i).map x)).trans (Over.w (_ ≫ e)).symm

/-- **Drinfeld lifting.** Let `e` be a homomorphism from the reduction of `A` to the reduction
of a smooth group scheme `W` along a nilpotent closed immersion. A homomorphism `f` out of `W`
that kills points with trivial reduction descends to a homomorphism `F` out of `A`. Its reduction
is the composite of `e` and the reduction of `f`. If the reduction of a point of `W` equals the
image under `e` of the reduction of a point of `A`, then `F` and `f` agree on these points. -/
theorem exists_isMonHom_of_agree_on_thickening {S₀ : Scheme.{u}} (i : S₀ ⟶ S)
    [IsClosedImmersion i] (hi : IsNilpotent i.ker) [Smooth W.hom]
    (e : (Over.pullback i).obj A ⟶ (Over.pullback i).obj W) [IsMonHom e]
    (f : W ⟶ B) [IsMonHom f]
    (hf : ∀ {T : Over S} (x : T ⟶ W), (Over.pullback i).map x = 1 → x ≫ f = 1) :
    ∃ F : A ⟶ B, IsMonHom F ∧
      (Over.pullback i).map F = e ≫ (Over.pullback i).map f ∧
      ∀ (T : Over S) (x : T ⟶ W) (y : T ⟶ A),
        (Over.pullback i).map x = (Over.pullback i).map y ≫ e → y ≫ F = x ≫ f := by
  let R {T : Over S} (x : T ⟶ W) (y : T ⟶ A) :=
    (Over.pullback i).map x = (Over.pullback i).map y ≫ e
  obtain ⟨P, hP, htotal⟩ := exists_cover_with_agreeing_reductions i hi e
  have hnat {T' T : Over S} {x : T ⟶ W} {y : T ⟶ A} (b : T' ⟶ T) (h : R x y) :
      R (b ≫ x) (b ≫ y) := by
    dsimp only [R] at h ⊢
    simp only [Functor.map_comp, Category.assoc, h]
  have hdiv {T : Over S} {x x' : T ⟶ W} {y y' : T ⟶ A} (h : R x y) (h' : R x' y') :
      R (x / x') (y / y') := by
    dsimp only [R] at h h' ⊢
    have map_div_pullback {G : Over S} [GrpObj G] (p q : T ⟶ G) :
        (Over.pullback i).map (p / q) = (Over.pullback i).map p / (Over.pullback i).map q :=
      map_div (Over.pullback i).homMonoidHom p q
    rw [map_div_pullback, map_div_pullback, GrpObj.div_comp, h, h']
  have hker {T : Over S} (x : T ⟶ W) (h : R x 1) : x ≫ f = 1 :=
    hf x (by simpa only [R, Functor.map_one, MonObj.one_comp] using h)
  obtain ⟨F, hF, h⟩ := exists_isMonHom_of_rel f R hnat hdiv hker P hP htotal
  refine ⟨F, hF, ?_, h⟩
  -- Apply the agreement to the universal pair of points on the base change of `A`.
  let adj := Over.mapPullbackAdj i
  let c := adj.counit.app A
  let a := (adj.homEquiv ((Over.pullback i).obj A) W).symm e
  let u := adj.unit.app ((Over.pullback i).obj A)
  have hc : u ≫ (Over.pullback i).map c = 𝟙 _ := adj.right_triangle_components A
  have ha : u ≫ (Over.pullback i).map a = e :=
    (adj.homEquiv_unit _ _ a).symm.trans ((adj.homEquiv _ _).apply_symm_apply e)
  have hR : R a c := by
    unfold R
    rw [← cancel_epi u, ha, ← Category.assoc, hc, Category.id_comp]
  have hagree := h _ a c hR
  apply (adj.homEquiv ((Over.pullback i).obj A) B).symm.injective
  rw [adj.homEquiv_naturality_right_symm]
  rw [Adjunction.homEquiv_counit]
  exact (adj.counit.naturality F).trans hagree

end Thickening

end TauCeti.GroupScheme
