/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.KHighest
public import TauCeti.RepresentationTheory.DiscreteSeries.FlenstedJensen.Casimir
import TauCeti.Analysis.Calculus.RightLineDeriv.PrincipalMinorProd
import TauCeti.RepresentationTheory.DiscreteSeries.LowestKType.Order

/-!
# The highest weight of Flensted-Jensen's function

For an injective doubled parameter `l` with entries of one parity:

## Main results

* `TauCeti.DiscreteSeries.flenstedJensen_mul_right_of_blockTriangular`: right multiplication by a
  block diagonal matrix triangular for `-l` acts by the diagonal character of the lowest `K`-type
  whenever the normalized matrices before and after multiplication are strictly accretive.
* `TauCeti.DiscreteSeries.rightLineDeriv_single_flenstedJensen`: a compact matrix unit `E_ab` with
  `l b ≤ l a` acts on the function, at any strictly accretively normalized matrix, by the weight
  entry for `a = b` and by zero for `a ≠ b`.
* `TauCeti.DiscreteSeries.isKHighest_flenstedJensen`: on `U(ε)` the function is `K`-highest of
  the lowest `K`-type for the action by right derivatives.

## References

The highest-weight statement corresponds to `New.isKHighest_dsGenerator` in
`src/Lib/DiscreteSeries/FlenstedJensen/SquareIntegrability.lean` of
[leanprover-community/riemann-hypothesis][rh] (Apache 2.0, Copyright 2026 Anthropic, PBC).

[rh]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c6
-/

public section

open MeasureTheory Matrix TauCeti.Fock
open scoped ComplexConjugate Matrix.Norms.Operator Topology

namespace TauCeti.DiscreteSeries

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ} {l : ι → ℤ}

/-- For an injective doubled parameter of one parity, right multiplication by a block diagonal
matrix triangular for `-l` acts on `c_λ` by the diagonal character of the lowest `K`-type, if the
block-diagonally normalized matrices before and after multiplication are strictly accretive. -/
theorem flenstedJensen_mul_right_of_blockTriangular (hl : l.Injective)
    (hpar : ∀ i j, Even (l i - l j)) {g b : Matrix ι ι ℂ}
    (hbε : b ∈ blockDiagonalSubalgebra ε) (hbl : b.BlockTriangular (-l))
    (hg : ((compactPart ε g)⁻¹ * g).IsStrictlyAccretive)
    (hgb : ((compactPart ε (g * b))⁻¹ * (g * b)).IsStrictlyAccretive) :
    flenstedJensen ε l (g * b) = diagChar (lowestKType ε l) b * flenstedJensen ε l g := by
  set a := compactPart ε g
  set z := a⁻¹ * g
  have haz : a * z = g := mul_nonsing_inv_cancel_left a g hg.det_ne_zero_of_inv_mul.isUnit
  have haz' : a * z * (1 : Matrix ι ι ℂ)ᴴ = g := by simp [haz]
  have hb' : bᴴ ∈ blockDiagonalSubalgebra ε :=
    mem_blockDiagonalSubalgebra_iff_apply_eq_zero.2 fun i j hij ↦ by
      simp [mem_blockDiagonalSubalgebra_iff_apply_eq_zero.1 hbε j i hij.symm]
  have hbdet : b.det ≠ 0 := by
    have h : g.det * b.det ≠ 0 := by
      simpa only [det_mul] using
        (isStrictlyAccretive_inv_mul_comm.mp hgb).det_ne_zero_of_inv_mul
    exact (mul_ne_zero_iff.mp h).2
  have ho : (-l).Injective := neg_injective.comp hl
  have hbdiag := apply_self_ne_zero_of_mem_blockTriangularGroup ℂ
    (g := GeneralLinearGroup.mkOfDetNeZero b hbdet) (mem_blockTriangularGroup_iff.2 hbl) ho
  have hbase := flenstedJensen_mul_mul_conjTranspose hl hpar (p := a) (q := 1) (z := z)
    (compactPart_mem_blockDiagonalSubalgebra ε g) (one_mem _) hg
    (by simpa only [haz'] using hg)
  have hmul := flenstedJensen_mul_mul_conjTranspose hl hpar (p := a) (q := bᴴ) (z := z)
    (compactPart_mem_blockDiagonalSubalgebra ε g) hb' hg
    (by simpa only [conjTranspose_conjTranspose, haz] using hgb)
  simp only [haz', Matrix.one_mul] at hbase
  rw [conjTranspose_conjTranspose, haz] at hmul
  rw [hmul, hbase, ← mul_div_assoc, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun k ↦ ?_)
  dsimp only
  rw [← Complex.star_def, ← principalMinorProd_conjTranspose, conjTranspose_mul,
    conjTranspose_conjTranspose, (isKDominant_lowestKType ε hl hpar).principalMinorProd_mul_right
      ho (mem_blockDiagonalSubalgebra_iff_apply_eq_zero.1 hbε) hbl hbdiag,
    principalMinorProd_conjTranspose, Complex.star_def]
  ring

/-- For an injective doubled parameter of one parity and a matrix whose block-diagonal
normalization is strictly accretive, the right derivative along `E_ab` with `ε a = ε b` and
`l b ≤ l a` acts on `c_λ` by the lowest `K`-type entry at `a = b`, and vanishes at `a ≠ b`. -/
theorem rightLineDeriv_single_flenstedJensen (hl : l.Injective) (hpar : ∀ i j, Even (l i - l j))
    {g : Matrix ι ι ℂ} (hg : ((compactPart ε g)⁻¹ * g).IsStrictlyAccretive)
    {a b : ι} (hε : ε a = ε b) (hab : l b ≤ l a) :
    rightLineDeriv ℂ (single a b 1) (flenstedJensen ε l) g =
      (if a = b then (lowestKType ε l a : ℂ) else 0) • flenstedJensen ε l g := by
  refine rightLineDeriv_single_eq_of_eventually (analyticAt_flenstedJensen hg).differentiableAt
    (lowestKType ε l) ?_
  have hc : Continuous (compactPart ε : Matrix ι ι ℂ → Matrix ι ι ℂ) := by
    simp only [funext (compactPart_eq_inv_two_smul ε)]
    fun_prop
  have ht : ContinuousAt (fun t : ℂ ↦ g * (1 + t • single a b 1)) 0 := by fun_prop
  have hnear := ((ContinuousAt.matrix_inv hc.continuousAt hg.det_ne_zero_of_inv_mul).mul
    continuousAt_id).eventually hg.eventually_nhds
  have hline : ∀ᶠ t : ℂ in 𝓝 0,
      ((compactPart ε (g * (1 + t • single a b 1)))⁻¹ *
        (g * (1 + t • single a b 1))).IsStrictlyAccretive :=
    ht.tendsto.eventually (by simpa only [zero_smul, add_zero, Matrix.mul_one] using hnear)
  filter_upwards [hline] with t ht
  rw [smul_eq_mul]
  exact flenstedJensen_mul_right_of_blockTriangular hl hpar
    (add_mem (one_mem _) (Subalgebra.smul_mem _ (single_mem_blockDiagonalSubalgebra hε 1) t))
    (blockTriangular_one.add ((blockTriangular_single (b := -l) (neg_le_neg hab) 1).smul t))
    hg ht

/-- For an injective doubled parameter of one parity, the smooth restriction of `c_λ` to `U(ε)`
is `K`-highest of weight `lowestKType ε l` under the action by right derivatives. -/
theorem isKHighest_flenstedJensen (hl : l.Injective) (hpar : ∀ i j, Even (l i - l j)) :
    IsKHighest
      (rightDeriv (V := ℂ) (conjTranspose_signMatrix (ε := ε)) signMatrix_mul_signMatrix)
      (fun a ↦ decide (ε a = 1)) l (fun a ↦ (lowestKType ε l a : ℂ))
      (⟨_, flenstedJensen_mem_smoothUnitaryFunctions ε l⟩ :
        smoothUnitaryFunctions (signMatrix ε) ℂ) := by
  rw [isKHighest_iff]
  -- The smooth restriction is the subtype pair with the matrix function on `U(ε)` as its value.
  have h (g : unitaryGroup ε) {a b : ι} (hε : ε a = ε b) (hab : l b ≤ l a) :=
    (rightDeriv_apply_eq_rightLineDeriv conjTranspose_signMatrix signMatrix_mul_signMatrix
      (f := ⟨_, flenstedJensen_mem_smoothUnitaryFunctions ε l⟩) (g := g)
      (analyticAt_flenstedJensen_coe g).differentiableAt (fun _ ↦ rfl) (single a b 1)).trans
      (rightLineDeriv_single_flenstedJensen hl hpar
        (isStrictlyAccretive_inv_compactPart_mul_coe g) hε hab)
  refine ⟨fun a ↦ Subtype.ext (funext fun g ↦ ?_), fun a b hε hab ↦
    Subtype.ext (funext fun g ↦ ?_)⟩
  · have ha := h g (a := a) (b := a) rfl le_rfl
    rw [ite_eq_left rfl] at ha
    simpa only [Submodule.coe_smul, Pi.smul_apply] using ha
  · have hs : ε a = ε b := (decide_eq_decide.trans Int.units_eq_one_iff_eq_one_iff_eq).1 hε
    have hne : a ≠ b := fun heq ↦ hab.ne (congrArg l heq).symm
    have hb := h g hs hab.le
    rw [ite_eq_right hne, zero_smul] at hb
    simpa only [Submodule.coe_zero, Pi.zero_apply] using hb

end TauCeti.DiscreteSeries
