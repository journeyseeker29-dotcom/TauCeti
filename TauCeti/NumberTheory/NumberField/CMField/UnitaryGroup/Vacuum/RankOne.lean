/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IntegralOn
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitPlace.LatticeIndex
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.Modulus
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.Coefficient
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.CosetSum.RankOne
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion

/-!
# The vacuum sum at one place in rank one

Let `E` be a CM field and `G_f = U(1)(𝔸_f)` the finite adelic unitary group in rank one, written
with an index type `ι` with one element. For a finite place `w` of `E` let `K_w` be the level at
`{w, conj w}` (`TauCeti.finiteAdelicUnitaryGroup.integralOn`). This file sums over `G_f/K_w` the
moduli `[L : L ∩ g⁻¹L] ^ (-M/2)` of the vacuum coefficients
(`TauCeti.finiteAdelicUnitaryGroup.vacuumCoeffNorm`), where `L = Ô`.

If `conj w = w` there is one coset
(`TauCeti.finiteAdelicUnitaryGroup.integralOn_pair_eq_top_of_conjPlace_eq`), and the sum is `1`. If
`conj w ≠ w`, the cosets are represented by the elements `ι_w(ϖ ^ z)`, `z ∈ ℤ`, for a uniformizer
`ϖ` at `w` (`TauCeti.finiteAdelicUnitaryGroup.mk_ofSplitPlace_scalar_zpow_bijective`), and the
lattice index of `ι_w(ϖ ^ z)` is `q_w ^ |z|`
(`TauCeti.finiteAdelicUnitaryGroup.relIndexLattice_ofSplitPlace_scalar_zpow`). The sum is then a
geometric series in both directions, with value `(1 - q_w ^ (-M)) / (1 - q_w ^ (-M/2)) ^ 2`.
For the complex coefficients and a positive exponent `M`, the ratios are the coefficients at a
split uniformizer and its inverse. If the determinant character is trivial on the supported
integral subgroup, their product is `q_w ^ (-M)` and the two ratios give the Euler denominator.

## Main results

* `TauCeti.finiteAdelicUnitaryGroup.hasSum_vacuumCoeffNorm_cosetRep_of_conjPlace_eq` and
  `TauCeti.finiteAdelicUnitaryGroup.hasSum_vacuumCoeffNorm_cosetRep_of_conjPlace_ne`: the sums of
  the moduli over `G_f/K_w`.
* `TauCeti.WeilData.hasSum_vacuumCoeff_cosetRep_of_conjPlace_ne`: the complex vacuum sum for
  positive `M` at a split place when the determinant character is trivial on the supported
  integral subgroup.

## Attribution

Adapted from `New.vacuumCoeff_ofSplitPlace_uniformizer_zpow` and
`New.exists_hasSum_vacuumCoeff_at_place` in `src/Lib/SiegelWeil/RallisInner/SharpData.lean` of
leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0), which
descends from grh-lean (https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). There
the original vacuum coefficients include the character of `U(1)`.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix NumberField
  NumberField.IsCMField NumberField.FiniteAdeleRing
open scoped NumberField.AdeleRing ComplexConjugate

namespace TauCeti.finiteAdelicUnitaryGroup

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  [Unique ι] {w : HeightOneSpectrum (𝓞 E)}

/-- **The sum of the moduli at a place fixed by conjugation.** In rank one, if `conj w = w`, the
moduli of the vacuum coefficients have sum `1` over the cosets of the level at `{w, conj w}`: there
is one coset. -/
theorem hasSum_vacuumCoeffNorm_cosetRep_of_conjPlace_eq (hw : w.conjPlace = w) (M : ℕ) :
    HasSum (fun q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι {w, w.conjPlace} ↦
      vacuumCoeffNorm M (cosetRep q)) 1 := by
  have h1 {k : finiteAdelicUnitaryGroup E ι} (hk : k ∈ integralAdelicUnitaryGroup E ι) :
      vacuumCoeffNorm M k = 1 :=
    vacuumCoeffNorm_eq_one_of_mem_integralAdelicUnitaryGroup hk M
  simpa only [h1 (one_mem _)] using hasSum_comp_cosetRep_of_conjPlace_eq
    (f := vacuumCoeffNorm M) hw fun k hk ↦ (h1 hk.1).trans (h1 (one_mem _)).symm

/-- **The sum of the moduli at a split place.** In rank one, if `conj w ≠ w` and `M ≠ 0`, the moduli
`[L : L ∩ g⁻¹L] ^ (-M/2)` of the vacuum coefficients have sum
`(1 - q_w ^ (-M)) / (1 - q_w ^ (-M/2)) ^ 2` over the cosets of the level at `{w, conj w}`. -/
theorem hasSum_vacuumCoeffNorm_cosetRep_of_conjPlace_ne (hw : w.conjPlace ≠ w) {M : ℕ}
    (hM : M ≠ 0) :
    HasSum (fun q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι {w, w.conjPlace} ↦
        vacuumCoeffNorm M (cosetRep q))
      ((1 - (w.asIdeal.absNorm : ℝ) ^ (-(M : ℝ))) /
        (1 - (w.asIdeal.absNorm : ℝ) ^ (-(M : ℝ) / 2)) ^ 2) := by
  set r : ℝ := (w.asIdeal.absNorm : ℝ) ^ (-(M : ℝ) / 2)
  have hq : (1 : ℝ) < w.asIdeal.absNorm := mod_cast Ideal.one_lt_absNorm w.ne_bot w.isPrime.ne_top
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq
    (by have : (0 : ℝ) < M := mod_cast Nat.pos_of_ne_zero hM; linarith)
  have hr2 : (w.asIdeal.absNorm : ℝ) ^ (-(M : ℝ)) = r ^ 2 := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  obtain ⟨ϖ, hϖ⟩ := w.exists_unit_valued_eq_exp E (-1)
  -- The value at `ι_w(ϖ ^ z)` is `r ^ |z|`.
  have hterm (z : ℤ) : vacuumCoeffNorm M
      (ofSplitPlace E ι w hw (GeneralLinearGroup.scalar ι (ϖ ^ z))) = r ^ z.natAbs := by
    rw [vacuumCoeffNorm_def, relIndexLattice_ofSplitPlace_scalar_zpow hw hϖ, Fintype.card_unique,
      one_mul, Nat.cast_pow]
    exact (Real.rpow_pow_comm (Nat.cast_nonneg _) _ _).symm
  have hr : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  rw [hr2, sq, sq]
  exact hasSum_comp_cosetRep_of_conjPlace_ne hw hϖ
    (fun u _ k hk ↦ vacuumCoeffNorm_mul_right_of_mem hk.1 M u) hr hr
    (fun n ↦ by rw [hterm, Int.natAbs_natCast])
    (fun n ↦ by rw [hterm, show (-(n + 1 : ℤ)).natAbs = n + 1 by lia])

end TauCeti.finiteAdelicUnitaryGroup

namespace TauCeti.WeilData

open finiteAdelicUnitaryGroup
open TauCeti.GlobalNumberFields.HeckeCharacter

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E}
  (W : WeilData Φ) {ι : Type*} [Fintype ι] [DecidableEq ι]
  {w : HeightOneSpectrum (𝓞 E)}

private theorem finMultiplier_pow_ofSplitPlace (hw : w.conjPlace ≠ w)
    {g : GL ι (w.adicCompletion E)}
    (hg : ∀ i j, (g : Matrix ι ι (w.adicCompletion E)) i j ∈ w.adicCompletionIntegers E)
    (k : ℕ) :
    W.finMultiplier ((ofSplitPlace E ι w hw g : GL ι 𝔸ᶠ[E]) ^ k) =
      W.finMultiplier (ofSplitPlace E ι w hw g : GL ι 𝔸ᶠ[E]) ^ k := by
  have hk : ∀ i j, (↑(g ^ k) : Matrix ι ι (w.adicCompletion E)) i j ∈
      w.adicCompletionIntegers E := by
    rw [Units.val_pow_eq_pow_val]
    have hg' : (g : Matrix ι ι (w.adicCompletion E)) ∈
        (w.adicCompletionIntegers E).toSubring.matrix :=
      Subring.mem_matrix.2 fun i j ↦ ValuationSubring.mem_toSubring.2 (hg i j)
    exact fun i j ↦ ValuationSubring.mem_toSubring.1 (Subring.mem_matrix.1 (pow_mem hg' k) i j)
  have heq : (ofSplitPlace E ι w hw (g ^ k) : GL ι 𝔸ᶠ[E]) =
      (ofSplitPlace E ι w hw g : GL ι 𝔸ᶠ[E]) ^ k := by
    rw [map_pow, Subgroup.coe_pow]
  rw [← heq, (isSaturating_ofSplitPlace hw hk).finMultiplier_eq,
    (isSaturating_ofSplitPlace hw hg).finMultiplier_eq]
  simp only [map_pow, star_pow, Units.val_pow_eq_pow_val]

private theorem vacuumCoeff_mul_inv_eq (M : ℕ) (b : normOneAutomorphicCharacters E)
    (g : finiteAdelicUnitaryGroup E ι) :
    W.vacuumCoeff M b g * W.vacuumCoeff M b g⁻¹ = (relIndexLattice g : ℂ)⁻¹ ^ M := by
  rw [W.vacuumCoeff_def, W.vacuumCoeff_def]
  simp only [map_inv, Units.val_inv_eq_inv_val, Subgroup.coe_inv, W.finMultiplier_coe_inv]
  rw [← mul_inv, mul_mul_mul_comm, mul_inv_cancel₀ (Units.ne_zero _), one_mul, ← mul_pow,
    Complex.mul_conj', ← Complex.ofReal_pow, W.norm_finMultiplier_sq_eq_relIndexLattice,
    Complex.ofReal_natCast, inv_pow]

/-- At a split finite place `w` in rank one, let `ϖ` be a uniformizer, `g` its image in the
finite adelic unitary group, and `M` a positive natural exponent. If the automorphic character
`b` is trivial after determinant on integral elements supported on `{w, conj w}`, then its complex
vacuum coefficients sum over the local level cosets to `(1 - q_w ^ (-M)) / ((1 - mc(g)) *
(1 - mc(g⁻¹)))`, where `q_w` is the residue field cardinality. -/
theorem hasSum_vacuumCoeff_cosetRep_of_conjPlace_ne [Unique ι] (hw : w.conjPlace ≠ w)
    {ϖ : (w.adicCompletion E)ˣ} (hϖ : Valued.v (ϖ : w.adicCompletion E) = WithZero.exp (-1))
    {M : ℕ} (hM : 0 < M) (b : normOneAutomorphicCharacters E)
    (hb : ∀ k ∈ integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι {w, w.conjPlace},
      b.val (detNormOneIdele E k) = 1) :
    let g := ofSplitPlace E ι w hw (GeneralLinearGroup.scalar ι ϖ)
    HasSum (fun q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι {w, w.conjPlace} ↦
      W.vacuumCoeff M b (cosetRep q))
      ((1 - (w.asIdeal.absNorm : ℂ)⁻¹ ^ M) /
        ((1 - W.vacuumCoeff M b g) * (1 - W.vacuumCoeff M b g⁻¹))) := by
  dsimp only
  set g := ofSplitPlace E ι w hw (GeneralLinearGroup.scalar ι ϖ)
  have hϖint : (ϖ : w.adicCompletion E) ∈ w.adicCompletionIntegers E := by
    rw [mem_adicCompletionIntegers, hϖ, ← WithZero.exp_zero, WithZero.exp_le_exp]
    norm_num
  have hint : ∀ i j,
      (GeneralLinearGroup.scalar ι ϖ : Matrix ι ι (w.adicCompletion E)) i j ∈
        w.adicCompletionIntegers E := by
    rw [GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
    exact Set.mem_matrix.1 <|
      (Matrix.diagonal_mem_matrix_iff (zero_mem (w.adicCompletionIntegers E))).2 fun _ ↦ hϖint
  have hΔ (k : ℕ) : W.finMultiplier ((g : GL ι 𝔸ᶠ[E]) ^ k) =
      W.finMultiplier (g : GL ι 𝔸ᶠ[E]) ^ k :=
    W.finMultiplier_pow_ofSplitPlace hw hint k
  have hΔinv (k : ℕ) : W.finMultiplier ((↑(g⁻¹) : GL ι 𝔸ᶠ[E]) ^ k) =
      W.finMultiplier (↑(g⁻¹) : GL ι 𝔸ᶠ[E]) ^ k := by
    simp only [Subgroup.coe_inv]
    rw [← inv_pow, W.finMultiplier_inv_of_mem (pow_mem g.property k), hΔ,
      map_pow, W.finMultiplier_coe_inv]
  have hcoeff {x : finiteAdelicUnitaryGroup E ι} (k : ℕ)
      (hx : W.finMultiplier ((x : GL ι 𝔸ᶠ[E]) ^ k) =
        W.finMultiplier (x : GL ι 𝔸ᶠ[E]) ^ k) :
      W.vacuumCoeff M b (x ^ k) = W.vacuumCoeff M b x ^ k := by
    simp only [W.vacuumCoeff_def, map_pow, Units.val_pow_eq_pow_val, Subgroup.coe_pow, hx]
    rw [pow_right_comm _ k M, ← mul_pow, inv_pow]
  have hidx : relIndexLattice g = w.asIdeal.absNorm := by
    simpa [g] using relIndexLattice_ofSplitPlace_scalar_zpow (ι := ι) hw hϖ 1
  have hidx' : relIndexLattice g⁻¹ = w.asIdeal.absNorm := by
    simpa [g, zpow_neg] using relIndexLattice_ofSplitPlace_scalar_zpow (ι := ι) hw hϖ (-1)
  have hq : (1 : ℝ) < w.asIdeal.absNorm := mod_cast Ideal.one_lt_absNorm w.ne_bot w.isPrime.ne_top
  have hsmall : (w.asIdeal.absNorm : ℝ) ^ (-(M : ℝ) / 2) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hq
      (div_neg_of_neg_of_pos (neg_neg_of_pos (Nat.cast_pos.2 hM)) (by norm_num))
  have hright : ∀ (u : finiteAdelicUnitaryGroup E ι),
      ∀ k ∈ integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι {w, w.conjPlace},
        W.vacuumCoeff M b (u * k) = W.vacuumCoeff M b u := by
    intro u k hk
    have hmul := W.finMultiplier_mul_mul_of_mem (one_mem _) hk.1 (u : GL ι 𝔸ᶠ[E])
    simp only [OneMemClass.coe_one, one_mul] at hmul
    rw [W.vacuumCoeff_def, W.vacuumCoeff_def, Subgroup.coe_mul, hmul, map_mul, map_mul, hb k hk]
    simp only [mul_one]
  rw [← hidx, ← W.vacuumCoeff_mul_inv_eq M b g]
  refine hasSum_comp_cosetRep_of_conjPlace_ne hw hϖ (fun u _ ↦ hright u) ?_ ?_ ?_ ?_
  · rwa [W.norm_vacuumCoeff, vacuumCoeffNorm_def, hidx]
  · rwa [W.norm_vacuumCoeff, vacuumCoeffNorm_def, hidx']
  · intro k
    simpa only [g, zpow_natCast, map_pow] using hcoeff k (hΔ k)
  · intro k
    simpa only [g, zpow_neg, ← Nat.cast_succ, zpow_natCast, map_pow, map_inv, inv_pow] using
      hcoeff (k + 1) (hΔinv _)

end TauCeti.WeilData
