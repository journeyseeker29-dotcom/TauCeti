/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.NoncompactPart
public import TauCeti.RepresentationTheory.DiscreteSeries.FlenstedJensen
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.NoncompactPart
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Polar
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.PrincipalMinor
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary
import TauCeti.RepresentationTheory.DiscreteSeries.FlenstedJensen.Splitting

/-!
# Noncompact decay of Flensted-Jensen's function

For a doubled Harish-Chandra parameter with gap `h` and a signed unitary matrix `g`, the fourth
power of the norm of Flensted-Jensen's function at `g` is at most `(1 + ‖y‖²)⁻ʰ`, where `y`
is the noncompact part of `g` and the norm of `y` is the Frobenius norm. This bounds the part
of a discrete-series period away from the maximal compact subgroup.

## Main results

* `TauCeti.DiscreteSeries.norm_flenstedJensen_pow_four_le_of_hasGap`: noncompact decay for a
  signed unitary matrix and a parameter with the stated gap.

## References

* `New.DiscreteSeries.norm_dsCoeff_pow_four_le` in `src/New/Appendix/DiscreteSeries/`
  (`Localization.lean`) of <https://github.com/leanprover-community/riemann-hypothesis>
  at `bc0e48a9c6` (Apache 2.0), descended from <https://github.com/lsernau/grh-lean>.
-/

public section

open MeasureTheory Matrix TauCeti.Fock
open scoped ComplexConjugate ComplexOrder Matrix.Norms.Frobenius

namespace TauCeti.DiscreteSeries

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ} {l : ι → ℤ}

/-- For a compact factor `p`, a positive uniform lower bound `b` on the norms of the
principal-minor denominators bounds the norm of the normalized integral by `b⁻¹`. -/
private theorem norm_flenstedJensenIntegral_le_inv (p : maxCompact ε) (z : Matrix ι ι ℂ)
    {b : ℝ} (hb : 0 < b) (hden : ∀ u : maxCompact ε,
      b ≤ ‖(star ((u : GL ι ℂ) : Matrix ι ι ℂ) * z * (u : GL ι ℂ)).principalMinorProd
        (-paramAddRho l)‖) :
    ‖flenstedJensenIntegral ε l p.val.val z‖ ≤ b⁻¹ := by
  let w (u : maxCompact ε) := ‖u.val.val.principalMinorProd (lowestKType ε l)‖ ^ 2
  have hw : Integrable w (haarProb (maxCompact ε)) :=
    integrable_norm_principalMinorProd_sq_maxCompact ε (lowestKType ε l)
  have hpw : Integrable (fun u ↦ w (p * u)) (haarProb (maxCompact ε)) :=
    ((continuous_norm_principalMinorProd_sq_maxCompact ε (lowestKType ε l)).comp
      (continuous_const.mul continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hK := kTypeNormSq_pos ε (lowestKType ε l)
  rw [flenstedJensenIntegral_def, norm_div, Complex.norm_real, Real.norm_of_nonneg hK.le,
    div_le_iff₀ hK]
  refine (norm_integral_le_of_norm_le (((hpw.add hw).div_const 2).div_const b)
    (Filter.Eventually.of_forall fun u ↦ ?_)).trans_eq ?_
  · rw [norm_div, norm_mul, Complex.norm_conj]
    have hnum := mul_nonneg (norm_nonneg ((p.val.val * u.val.val).principalMinorProd
      (lowestKType ε l))) (norm_nonneg (u.val.val.principalMinorProd (lowestKType ε l)))
    refine (div_le_div_of_nonneg_left hnum hb (hden u)).trans
      ((div_le_div_iff_of_pos_right hb).2 ?_)
    simp only [Pi.add_apply, w, Subgroup.coe_mul, Units.val_mul]
    nlinarith [sq_nonneg (‖(p.val.val * u.val.val).principalMinorProd (lowestKType ε l)‖ -
      ‖u.val.val.principalMinorProd (lowestKType ε l)‖)]
  · have hw_int : (∫ u, w u ∂haarProb (maxCompact ε)) = kTypeNormSq ε (lowestKType ε l) := by
      simp only [w, kTypeNormSq_def]
    simp only [Pi.add_apply, integral_div]
    rw [integral_add hpw hw, integral_mul_left_eq_self, hw_int]
    ring

/-- If `l` has gap `h` for the signs `ε` and `g` preserves the corresponding Hermitian form,
then the fourth power of the norm of its Flensted-Jensen coefficient is at most
`((1 + ‖y‖ ^ 2) ^ h)⁻¹`, where `y` is the noncompact part of `g`. -/
theorem norm_flenstedJensen_pow_four_le_of_hasGap {h : ℕ} (hl : HasGap h ε l)
    (g : TauCeti.Fock.unitaryGroup ε) :
    ‖flenstedJensen ε l g.val.val‖ ^ 4 ≤ ((1 + ‖noncompactPart ε g.val.val‖ ^ 2) ^ h)⁻¹ := by
  obtain ⟨k, hk, hku, z, hz, hz_pos, hg⟩ :=
    Matrix.unitaryGroupOf.exists_unitary_mul_posDef_eq signMatrix_mul_signMatrix g.property
  have hk_mem : k ∈ maxCompact ε :=
    (mem_maxCompact_iff ε).2 ⟨hk, mem_unitarySubgroup_GL_iff_mem_unitaryGroup.2 hku⟩
  have hk_diag := (mem_maxCompact_iff_mem_blockDiagonalSubalgebra ε hk).1 hk_mem
  have hpar (i j : ι) : Even (l i - l j) := by
    obtain ⟨a, ha⟩ := hl.parity i
    obtain ⟨b, hb⟩ := hl.parity j
    exact ⟨a - b, by omega⟩
  have hkz : k.val⁻¹ * g.val.val = z.val := by
    rw [hg, Units.val_mul, nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.2 k.det_ne_zero)]
  rw [flenstedJensen_eq_flenstedJensenIntegral hl.injective hpar
    (isStrictlyAccretive_inv_compactPart_mul_coe g) hk_diag
    (hkz.symm ▸ hz_pos.isStrictlyAccretive), hkz]
  have hz_form : z.valᴴ * diagonal (fun i ↦ ((ε i : ℤ) : ℂ)) * z.val =
      diagonal (fun i ↦ ((ε i : ℤ) : ℂ)) := by
    simpa only [signMatrix_eq_diagonal, star_eq_conjTranspose] using mem_unitaryGroupOf_iff.1 hz
  let D := ‖(compactPart ε z.val).det‖
  have hD : 0 < D := norm_pos_iff.2 (det_compactPart_ne_zero hz_form)
  have hDh : 0 < D ^ h := pow_pos hD _
  have hden (u : maxCompact ε) :
      √(D ^ h) ≤ ‖(star u.val.val * z.val * u.val.val).principalMinorProd (-paramAddRho l)‖ := by
    have hu := mem_maxCompact_iff_mem_unitaryGroup_and_mem_blockDiagonalSubalgebra.1 u.property
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [Real.sq_sqrt hDh.le, star_eq_conjTranspose]
    refine hz_pos.norm_det_compactPart_pow_le_of_mem_unitaryGroup hz_form
      (fun i j hij ↦ ?_) hu.1
      (compactPart_eq_self_iff_mem_blockDiagonalSubalgebra.2 hu.2)
    simpa only [Pi.neg_apply, neg_sub_neg, abs_sub_comm] using hl.le_abs_paramAddRho_sub hij
  have hbound := norm_flenstedJensenIntegral_le_inv (l := l) ⟨k, hk_mem⟩ z.val
    (Real.sqrt_pos.2 hDh) hden
  have hnc : ‖noncompactPart ε g.val.val‖ = ‖noncompactPart ε z.val‖ := by
    rw [hg, Units.val_mul]
    exact frobenius_norm_noncompactPart_mul_of_noncompactPart_eq_zero
      (by simpa only [signMatrix_eq_diagonal, star_eq_conjTranspose] using
        mem_unitaryGroupOf_iff.1 hk)
      (noncompactPart_eq_zero_iff.2 (mem_blockDiagonalSubalgebra_iff_apply_eq_zero.1 hk_diag)) _
  calc
    _ ≤ ((√(D ^ h))⁻¹) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hbound 4
    _ = ((D ^ 2) ^ h)⁻¹ := by
      rw [inv_pow, show (√(D ^ h)) ^ 4 = ((√(D ^ h)) ^ 2) ^ 2 by rw [← pow_mul],
        Real.sq_sqrt hDh.le, ← pow_mul, ← pow_mul, Nat.mul_comm h 2]
    _ ≤ _ := by
      rw [hnc]
      apply (inv_le_inv₀ (by positivity) (by positivity)).2
      exact pow_le_pow_left₀ (by positivity)
        (one_add_frobenius_norm_noncompactPart_sq_le_norm_det_compactPart_sq hz_form) h

end TauCeti.DiscreteSeries
