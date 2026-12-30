/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic
public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.WeierstrassModel
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TwoTorsion

/-!
# Coordinates along the uniformization of a normalised pointed lattice

For a normalised pointed lattice `(Λ, t, a₁)`, let `φ` be the uniformization of
`y² + a₁xy = x³ + x`, and let `P = (0, 0)`. Write `x(z)` and `y(z)` for the
translated coordinates. For `z + t ∉ Λ`, the coordinates of `φ(z)` are
`1 / x(z)` and `-(y(z) + a₁ x(z)) / x(z)²`. Thus the parameter `-X / Y` read along
`φ` is `x / (y + a₁ x)` and the `Y`-coordinate read along `φ + P` is `y`.

## Main results

* `PeriodPair.IsNormalizedPointed.xCoord_yCoord_weierstrassPointEquiv_mk`: the two coordinate
  formulas for `φ(z)` when `z + t ∉ Λ`.
* `PeriodPair.IsNormalizedPointed.neg_xCoord_div_yCoord_weierstrassPointEquiv_mk`: the parameter
  `-X / Y` along `φ(z)` when `z + t ∉ Λ`.
* `PeriodPair.IsNormalizedPointed.yCoord_weierstrassPointEquiv_mk_add_orderTwoFormPoint`: the
  `Y`-coordinate of `φ(z) + P` when `z + t ∉ Λ`.

At the point at infinity both affine coordinate projections have value zero.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.2 and VI.3.
-/

public section

open WeierstrassCurve Affine

namespace PeriodPair.IsNormalizedPointed

variable {L : PeriodPair} {t a₁ z : ℂ}

/-- For a normalised pointed lattice and `z + t ∉ Λ`, the coordinates of the uniformized
point `φ(z)` are `1 / x(z)` and `-(y(z) + a₁ x(z)) / x(z)²`. The two formulas also
give the coordinate projections at infinity by the zero conventions. -/
theorem xCoord_yCoord_weierstrassPointEquiv_mk (h : L.IsNormalizedPointed t a₁)
    (hzt : z + t ∉ L.lattice) :
    (h.weierstrassPointEquiv (QuotientAddGroup.mk z)).xCoord = 1 / L.translatedX t z ∧
    (h.weierstrassPointEquiv (QuotientAddGroup.mk z)).yCoord =
      -(L.translatedY t a₁ z + a₁ * L.translatedX t z) / L.translatedX t z ^ 2 := by
  by_cases hz : z ∈ L.lattice
  · have hq : (QuotientAddGroup.mk z : ℂ ⧸ L.lattice.toAddSubgroup) = 0 :=
      (QuotientAddGroup.eq_zero_iff z).2 hz
    have hx := (L.translatedX_eq_zero_iff h.notMem h.two_mul_mem hzt).2 hz
    simp only [hq, map_zero, Point.xCoord_zero, Point.yCoord_zero, hx,
      zero_pow (by decide : (2 : ℕ) ≠ 0), div_zero, and_self]
  have hx : L.translatedX t z ≠ 0 :=
    (L.translatedX_eq_zero_iff h.notMem h.two_mul_mem hzt).not.mpr hz
  have hadd :
      h.weierstrassPointEquiv (QuotientAddGroup.mk z) + orderTwoFormPoint a₁ =
        .some (L.translatedX t z) (L.translatedY t a₁ z) (h.nonsingular_orderTwoForm hzt) := by
    rw [← h.weierstrassPointEquiv_mk_self, ← map_add, ← QuotientAddGroup.mk_add,
      h.weierstrassPointEquiv_mk_add hzt]
  have hPP : orderTwoFormPoint a₁ + orderTwoFormPoint a₁ = 0 := by
    rw [← neg_eq_iff_add_eq_zero, neg_orderTwoFormPoint]
  have htranslate :
      h.weierstrassPointEquiv (QuotientAddGroup.mk z) =
        .some (L.translatedX t z) (L.translatedY t a₁ z) (h.nonsingular_orderTwoForm hzt) +
          orderTwoFormPoint a₁ := by
    rw [← hadd, add_assoc, hPP, add_zero]
  have hψ : (orderTwoForm a₁).toAffine.polynomialY.evalEval 0 0 = 0 := by
    rw [evalEval_polynomialY_zero, orderTwoForm_a₃]
  have hX := Point.xCoord_add_sub_mul_sub (orderTwoForm_nonsingular_zero a₁) hψ
    (h.nonsingular_orderTwoForm hzt) hx
  have hY := Point.yCoord_add_sub_mul_sub (orderTwoForm_nonsingular_zero a₁) hψ
    (h.nonsingular_orderTwoForm hzt)
  rw [← orderTwoFormPoint_def, ← htranslate, evalEval_polynomialX_zero, orderTwoForm_a₄] at hX
  rw [← orderTwoFormPoint_def, ← htranslate, orderTwoForm_a₁] at hY
  simp only [sub_zero, neg_neg] at hX
  simp only [sub_zero] at hY
  have hxCoord := (eq_div_iff hx).2 hX
  refine ⟨hxCoord, (eq_div_iff (pow_ne_zero 2 hx)).2 ?_⟩
  rw [pow_two, ← mul_assoc, hY, hxCoord, mul_assoc, one_div_mul_cancel hx, mul_one]

/-- For a normalised pointed lattice and `z + t ∉ Λ`, the parameter `-X / Y` of the
uniformized point `φ(z)` equals `x(z) / (y(z) + a₁ x(z))`. -/
theorem neg_xCoord_div_yCoord_weierstrassPointEquiv_mk (h : L.IsNormalizedPointed t a₁)
    (hzt : z + t ∉ L.lattice) :
    -(h.weierstrassPointEquiv (QuotientAddGroup.mk z)).xCoord /
        (h.weierstrassPointEquiv (QuotientAddGroup.mk z)).yCoord =
      L.translatedX t z / (L.translatedY t a₁ z + a₁ * L.translatedX t z) := by
  obtain ⟨hX, hY⟩ := h.xCoord_yCoord_weierstrassPointEquiv_mk hzt
  rw [hX, hY, div_div_eq_mul_div, neg_mul, neg_div_neg_eq]
  by_cases hx : L.translatedX t z = 0
  · simp only [hx, div_zero, zero_mul, zero_div]
  · rw [pow_two, ← mul_assoc, one_div_mul_cancel hx, one_mul]

/-- For a normalised pointed lattice and `z + t ∉ Λ`, the `Y`-coordinate of the
uniformized point `φ(z)` translated by `(0, 0)` is `y(z)`. -/
theorem yCoord_weierstrassPointEquiv_mk_add_orderTwoFormPoint (h : L.IsNormalizedPointed t a₁)
    (hzt : z + t ∉ L.lattice) :
    (h.weierstrassPointEquiv (QuotientAddGroup.mk z) + orderTwoFormPoint a₁).yCoord =
      L.translatedY t a₁ z := by
  rw [← h.weierstrassPointEquiv_mk_self, ← map_add, ← QuotientAddGroup.mk_add,
    h.weierstrassPointEquiv_mk_add hzt, Point.yCoord_some]

end PeriodPair.IsNormalizedPointed
