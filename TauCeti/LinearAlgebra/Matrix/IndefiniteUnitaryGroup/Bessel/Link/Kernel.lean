/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.IsotropicFlags
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.MulVec

/-!
# Kernel of the middle-coordinate projection for Bessel frames

## Main result

* `TauCeti.map_ker_besselFramePerpToMiddle`: for regular `N` and anisotropic positive middle form,
  the kernel of the middle-coordinate projection on the common orthogonal complement of `f` and
  `γ f` is `A ∩ γ A`, where `A` is the isotropic span of `f` and `γ` is a split-form isometry.

Adapted from `New.Filling.ker_framePerpToX₀` in `New/Spanning/Unfolding/TermStructure.lean`
of [grh-lean][short-proof].
[short-proof]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open Matrix

namespace TauCeti

variable {K : Type*} [CommRing K] [StarRing K]
  {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

local notation "M" => Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K

/-- If `N` is regular and the positive middle form is anisotropic, the kernel of
the projection of the common orthogonal complement of `f` and `γ f` is `A ∩ γ A`, where `γ` is a
split-form isometry and `A` spans the isotropic part of the standard Bessel frame `f`. -/
theorem map_ker_besselFramePerpToMiddle {N : K} (hN : IsLeftRegular N)
    {γ : GL (BesselIndex ϱ κ) K} (hγ : γ ∈ unitaryGroupOf (splitGram ϱ (middleGram N)))
    (hpos : ∀ t : κ → K, star t ⬝ᵥ t = 0 → t = 0) :
    (LinearMap.ker (besselFramePerpToMiddle N (γ : M))).map (besselFramePerp N (γ : M)).subtype =
      besselCommonIsotropic (γ : M) := by
  let e := (GeneralLinearGroup.toLin γ).toLinearEquiv
  have he' (t : BesselIndex ϱ κ → K) : e.symm t = (↑γ⁻¹ : M) *ᵥ t := by
    simpa only [e, map_inv, LinearMap.GeneralLinearGroup.toLinearEquiv_inv, LinearEquiv.coe_inv]
      using GeneralLinearGroup.toLinearEquiv_toLin_apply γ⁻¹ t
  have htranslate (t : BesselIndex ϱ κ → K) :
      t ∈ besselIsotropicSpan (γ : M) ↔
        ((↑γ⁻¹ : M) *ᵥ t) ∈ besselIsotropicSpan (1 : M) := by
    have hmap : e.toLinearMap = (γ : M).mulVecLin := GeneralLinearGroup.coe_toLin γ
    simpa only [besselFlagSpan_eq_map (γ : M), hmap, he'] using
      (Submodule.mem_map_equiv (p := besselIsotropicSpan (1 : M)) (e := e) (x := t))
  ext t
  simp only [Submodule.mem_map, Submodule.coe_subtype, mem_besselCommonIsotropic, htranslate,
    mem_besselIsotropicSpan_one]
  constructor
  · rintro ⟨⟨y, hy⟩, hyker, rfl⟩
    let z := (↑γ⁻¹ : M) *ᵥ y
    have hback : (γ : M) *ᵥ z = y := by
      simpa only [e, GeneralLinearGroup.toLinearEquiv_toLin_apply, he'] using e.apply_symm_apply y
    have hcoords := (mem_besselFramePerp_iff_apply_eq_zero_of_isLeftRegular hN hγ).1 hy
    have hz : z ∈ besselFramePerp N (↑γ⁻¹ : M) :=
      (mem_besselFramePerp_iff_apply_eq_zero_of_isLeftRegular hN (inv_mem hγ)).2
        ⟨hcoords.2, by rw [inv_inv, hback]; exact hcoords.1⟩
    let y' : besselFramePerp N (γ : M) := ⟨y, hy⟩
    let z' : besselFramePerp N (↑γ⁻¹ : M) := ⟨z, hz⟩
    have hyzero : besselFramePerpToMiddle N (γ : M) y' = 0 := LinearMap.mem_ker.mp hyker
    have hzzero : besselFramePerpToMiddle N (↑γ⁻¹ : M) z' = 0 := hpos _ <| calc
      _ = star z ⬝ᵥ splitGram ϱ (middleGram N) *ᵥ z :=
        (star_dotProduct_splitGram_mulVec_of_besselFramePerp z' z').symm
      _ = star y ⬝ᵥ splitGram ϱ (middleGram N) *ᵥ y :=
        (mem_unitaryGroupOf_iff_forall_dotProduct.1 (inv_mem hγ)) y y
      _ = 0 := by
        have hform := star_dotProduct_splitGram_mulVec_of_besselFramePerp y' y'
        rw [hyzero, dotProduct_zero] at hform
        exact hform
    refine ⟨⟨hcoords.1, fun i ↦ ?_⟩, ⟨hcoords.2, fun i ↦ ?_⟩⟩
    · simpa only [besselFramePerpToMiddle_apply, Pi.zero_apply] using congrFun hyzero i
    · simpa only [besselFramePerpToMiddle_apply, Pi.zero_apply] using congrFun hzzero i
  · rintro ⟨⟨ht, hm⟩, ⟨ht', -⟩⟩
    refine ⟨⟨t, (mem_besselFramePerp_iff_apply_eq_zero_of_isLeftRegular hN hγ).2 ⟨ht, ht'⟩⟩,
      LinearMap.mem_ker.mpr (funext fun i ↦ ?_), rfl⟩
    simpa only [besselFramePerpToMiddle_apply, Pi.zero_apply] using hm i

end TauCeti
