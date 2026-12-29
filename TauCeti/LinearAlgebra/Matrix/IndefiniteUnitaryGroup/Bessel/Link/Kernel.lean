/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.IsotropicFlags

/-!
# Kernel of the middle-coordinate projection for Bessel frames

Let `f` be the standard Bessel frame and `A` the span of its isotropic vectors. For an isometry
`γ` of the split form with middle block `diag(1, …, 1, -N)`, suppose `N ≠ 0` and the standard
form on the positive middle coordinates is anisotropic. The kernel of the projection of the
common orthogonal complement of `f` and `γ f` onto those coordinates is `A ∩ γ A`.

## Main result

* `TauCeti.map_ker_besselFramePerpToMiddle`: the kernel, viewed in the ambient module, is the
  common isotropic space. This also applies when the Gram matrix of the two frames is singular.

## References

* Adapted from `New.Filling.ker_framePerpToX₀` in `New/Spanning/Unfolding/TermStructure.lean`
  of [grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open Matrix

namespace TauCeti

variable {K : Type*} [CommRing K] [NoZeroDivisors K] [StarRing K]
  {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

local notation "M" => Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K

/-- If `N ≠ 0` and the form on the positive middle coordinates is anisotropic, the kernel of
the projection of the common orthogonal complement of `f` and `γ f` is `A ∩ γ A`, where `γ` is a
split-form isometry and `A` spans the isotropic part of the standard Bessel frame `f`. -/
theorem map_ker_besselFramePerpToMiddle {N : K} (hN : N ≠ 0)
    {γ : GL (BesselIndex ϱ κ) K} (hγ : γ ∈ unitaryGroupOf (splitGram ϱ (middleGram N)))
    (hpos : ∀ t : κ → K, star t ⬝ᵥ t = 0 → t = 0) :
    (LinearMap.ker (besselFramePerpToMiddle N (γ : M))).map (besselFramePerp N (γ : M)).subtype =
      besselCommonIsotropic (γ : M) := by
  have hspan (t : BesselIndex ϱ κ → K) :
      t ∈ besselIsotropicSpan (1 : M) ↔
        ((∀ a : Fin ϱ, t (.inr (.inr a)) = 0) ∧ t (BesselIndex.z ϱ κ) = 0) ∧
          ∀ i : κ, t (.inr (.inl (.inl i))) = 0 := by
    rw [besselIsotropicSpan_one_eq_splitIsotropicFrameSpan, mem_splitIsotropicFrameSpan_iff]
    refine ⟨fun h ↦ ⟨⟨fun a ↦ h (.inr a), h (.inl (.inr ()))⟩, fun i ↦ h (.inl (.inl i))⟩, ?_⟩
    rintro ⟨⟨he, hz⟩, hm⟩ ((i | u) | a)
    · exact hm i
    · cases u
      exact hz
    · exact he a
  have htranslate (t : BesselIndex ϱ κ → K) :
      t ∈ besselIsotropicSpan (γ : M) ↔
        ((↑γ⁻¹ : M) *ᵥ t) ∈ besselIsotropicSpan (1 : M) := by
    rw [besselIsotropicSpan, besselFlagSpan_eq_map, Submodule.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa only [mulVecLin_apply, mulVec_mulVec, Units.inv_mul, one_mulVec] using hx
    · exact fun ht ↦ ⟨_, ht, by rw [mulVecLin_apply, mulVec_mulVec, Units.mul_inv, one_mulVec]⟩
  ext t
  simp only [Submodule.mem_map, Submodule.coe_subtype, mem_besselCommonIsotropic, htranslate, hspan]
  constructor
  · rintro ⟨⟨y, hy⟩, hyker, rfl⟩
    let z := (↑γ⁻¹ : M) *ᵥ y
    have hback : (γ : M) *ᵥ z = y := by
      dsimp only [z]
      rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
    have hcoords := (mem_besselFramePerp_iff_apply_eq_zero hN hγ).1 hy
    have hz : z ∈ besselFramePerp N (↑γ⁻¹ : M) :=
      (mem_besselFramePerp_iff_apply_eq_zero hN (inv_mem hγ)).2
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
    refine ⟨⟨t, (mem_besselFramePerp_iff_apply_eq_zero hN hγ).2 ⟨ht, ht'⟩⟩,
      LinearMap.mem_ker.mpr (funext fun i ↦ ?_), rfl⟩
    simpa only [besselFramePerpToMiddle_apply, Pi.zero_apply] using hm i

end TauCeti
