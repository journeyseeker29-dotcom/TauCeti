/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.AMax.BDeRham.Basic
public import TauCeti.RingTheory.Perfectoid.AMax.Frobenius.Equation

import TauCeti.RingTheory.Perfectoid.AMax.MuUnit

/-!
# The fundamental period equation on `B_max`

When the tilt is absolutely integrally closed, the Frobenius difference `φ - 1` on `B_max`
is surjective even on elements mapping into `B_dR⁺`. Consequently one can prescribe both a
Frobenius difference and a principal part in `B_dR / B_dR⁺`.

The denominator calculation follows `New.Period.Bmax.exists_frobEnd_sub_eq_and_coe_eq` in
`grh-lean`, `src/Lib/PadicHodge/PeriodRings/DeRhamPeriods.lean` at `72fead1` (Apache 2.0).
-/

public section

open _root_.WittVector Ideal

namespace TauCeti.Perfectoid.BMaxAwayPeriod

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [IsDomain A] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (span {(p : A)}) A] [IsLocalRing (BDeRhamPlus A p)]
  [Algebra ℤ_[p] (WittVector p (PreTilt A p))] [IsAbsolutelyIntegrallyClosed (PreTilt A p)]
  (hp : (p : A) ≠ 0) {ε : PreTilt A p}
  (hker : RingHom.ker (fontaineTheta A p) = span {xi p ε})
  (hmax : IsLocalRing.maximalIdeal (BDeRhamPlus A p) =
    RingHom.ker (fontaineThetaBDeRhamPlus A p))

local notation "W" => WittVector p (PreTilt A p)
local notation "B₀" => BMaxPlus p ε
local notation "B" => BMaxAwayPeriod p ε
local notation "D₀" => BDeRhamPlus A p
local notation "D" => BDeRham A p
local notation "φ" => BMaxAwayPeriod.frobenius p ε
local notation "i" => algebraMap W B
local notation "j" => algebraMap B₀ B
local notation "k" => algebraMap D₀ D
local notation "ι" => toBDeRham hp hker hmax
local notation "s" => BMaxPlus.toBDeRhamPlus p (PreTilt.isSMulRegular_xi_of_ker hp hker) hker
local notation "μ" => mu p ε
local notation "ξ" => xi p ε
local notation "τ" => RingEquiv.symm (WittVector.frobeniusEquiv p (PreTilt A p)) μ

/-- Every Frobenius difference in `B_max` can be realized by an element whose image in `B_dR`
belongs to `B_dR⁺`. -/
theorem exists_frobenius_sub_eq_and_toBDeRham_eq_algebraMap (a : B) :
    ∃ y : B, ∃ z : D₀, φ y - y = a ∧ ι y = k z := by
  obtain ⟨m, b, hb⟩ := IsLocalization.Away.surj (algebraMap W B₀ μ) a
  have hclear : a * i μ ^ m = j b := by
    simpa only [← IsScalarTower.algebraMap_apply] using hb
  obtain ⟨n, c, d, h⟩ := BMaxPlus.exists_natCast_pow_mul_eq_frobenius_sub p ε m b
  have hnum := congrArg j h
  simp only [map_mul, map_pow, map_sub, map_add, map_natCast,
    ← IsScalarTower.algebraMap_apply] at hnum
  have hμ : IsUnit (i μ) := by
    simpa only [← IsScalarTower.algebraMap_apply] using
      IsLocalization.Away.algebraMap_isUnit (S := B) (algebraMap W B₀ μ)
  have hmul : i μ = i ξ * i τ := by
    rw [← map_mul, ← mu_eq_xi_mul_frobeniusEquiv_symm]
  obtain ⟨u, hu⟩ := isUnit_of_mul_isUnit_right (hmul ▸ hμ)
  have hφτ : φ (i τ) = i μ := by
    rw [frobenius_algebraMap_wittVector, ← WittVector.frobeniusEquiv_apply,
      RingEquiv.apply_symm_apply]
  have hφμ : φ (i μ) = i (WittVector.frobenius ξ) * i μ := by
    conv_lhs => rw [hmul, map_mul, frobenius_algebraMap_wittVector, hφτ]
  have huμ : (↑u⁻¹ : B) * i μ = i ξ := by
    rw [hmul, ← hu, mul_left_comm, u.inv_mul, mul_one]
  have hφuμ : φ (↑u⁻¹ : B) * i μ = 1 := by
    rw [← hφτ, ← map_mul, ← hu, u.inv_mul, map_one]
  have huμm := congrArg (· ^ m) huμ
  have hφuμm := congrArg (· ^ m) hφuμ
  rw [mul_pow] at huμm
  rw [mul_pow, one_pow] at hφuμm
  have hφd : φ (j d) = j (BMaxPlus.frobenius p ε d) :=
    bMaxAwayFrobenius_algebraMap p ε _ _ d
  let y₀ := i c * (↑u⁻¹ : B) ^ m - i μ * j d
  have hy₀ : φ y₀ - y₀ = (p : B) ^ n * a := by
    refine (hμ.pow m).mul_right_cancel ?_
    calc
      _ = i (WittVector.frobenius c) * (φ (↑u⁻¹ : B) ^ m * i μ ^ m) -
            i c * ((↑u⁻¹ : B) ^ m * i μ ^ m) + i μ ^ (m + 1) *
              (j d - i (WittVector.frobenius ξ) * j (BMaxPlus.frobenius p ε d)) := by
        simp only [y₀, map_sub, map_mul, map_pow, hφμ, hφd,
          frobenius_algebraMap_wittVector, pow_succ]
        ring
      _ = _ := by
        rw [huμm, hφuμm, mul_one]
        linear_combination -hnum - (p : B) ^ n * hclear
  obtain ⟨q, hq⟩ := IsLocalization.Away.algebraMap_isUnit (S := B₀) (p : AMax p ε)
  have hq₀ : (q : B₀) = (p : B₀) := hq.trans (map_natCast _ _)
  have hqp : (p : B) * j (↑q⁻¹ : B₀) = 1 := by
    rw [← map_natCast j p, ← map_mul, ← hq₀, q.mul_inv, map_one]
  have hφq : φ (j (↑q⁻¹ : B₀)) = j (↑q⁻¹ : B₀) := by
    refine (isUnit_iff_exists_inv.mpr ⟨_, hqp⟩).mul_left_cancel ?_
    rw [hqp, ← map_natCast φ p, ← map_mul, hqp, map_one]
  obtain ⟨v, hv⟩ := PreTilt.isUnit_toBDeRhamPlus_frobeniusEquiv_symm_mu ε hp hmax
    (PreTilt.untilt_frobeniusEquiv_symm_ne_one_of_ker hp hker)
  have huv : Units.map (RingHom.toMonoidHom ι) u = Units.map (RingHom.toMonoidHom k) v := by
    apply Units.ext
    simp only [Units.coe_map, RingHom.coe_toMonoidHom, hu, hv,
      IsScalarTower.algebraMap_apply W B₀ B, toBDeRham_algebraMap,
      BMaxPlus.toBDeRhamPlus_algebraMap]
  have hinv : ι (↑u⁻¹ : B) = k (↑v⁻¹ : D₀) := by
    simpa only [Units.coe_map_inv, RingHom.coe_toMonoidHom] using
      congrArg (fun w : Dˣ ↦ (↑w⁻¹ : D)) huv
  refine ⟨y₀ * j (↑q⁻¹ : B₀) ^ n,
    (TauCeti.toBDeRhamPlus A p c * (↑v⁻¹ : D₀) ^ m -
      TauCeti.toBDeRhamPlus A p μ * s d) * s (↑q⁻¹ : B₀) ^ n, ?_, ?_⟩
  · rw [map_mul, map_pow, hφq, ← sub_mul, hy₀, mul_comm ((p : B) ^ n), mul_assoc,
      ← mul_pow, hqp, one_pow, mul_one]
  · simp only [y₀, map_mul, map_pow, map_sub, hinv, IsScalarTower.algebraMap_apply W B₀ B,
      toBDeRham_algebraMap, BMaxPlus.toBDeRhamPlus_algebraMap]

/-- The fundamental period equation allows one to prescribe the Frobenius difference in `B_max`
and the image modulo `B_dR⁺` independently. -/
theorem exists_frobenius_sub_eq_and_toBDeRham_sub_eq_algebraMap (a : B) (β : D) :
    ∃ y : B, ∃ z : D₀, φ y - y = a ∧ ι y - β = k z := by
  obtain ⟨x, b, hb⟩ := exists_toBDeRham_sub_eq_algebraMap hp hker hmax β
  obtain ⟨y, c, hy, hc⟩ := exists_frobenius_sub_eq_and_toBDeRham_eq_algebraMap hp hker hmax
    (a - (φ x - x))
  refine ⟨y + x, c + b, ?_, ?_⟩
  · rw [map_add]
    linear_combination hy
  · simp only [map_add]
    linear_combination hc + hb

end TauCeti.Perfectoid.BMaxAwayPeriod
