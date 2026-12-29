/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.Valuation.ValuationSubring
import TauCeti.LinearAlgebra.Matrix.Residue.Kernel
import TauCeti.LinearAlgebra.Matrix.Spanning
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# Integral changes of basis up to scalar

If two families of integral square matrices over a valuation subring are intertwined over the
ambient field, and the source family spans the full integral matrix algebra, every nonzero
intertwiner is a nonzero scalar times an invertible integral matrix.

## Main result

* `Matrix.exists_eq_smul_of_span_range_eq_top`: factorization of a nonzero intertwining matrix
  into a scalar and an invertible matrix over the valuation subring.

## References

The main-summand application is `New.Selmer.IsMainSummandLike.eventually_lattice_unique` in
[grh-lean](https://github.com/lsernau/grh-lean), `grh/src/New/Congruences/GaloisRepresentations/`
`SelmerHypotheses.lean`, at commit `72fead102f663d5c7a407964a13dc0cf9d977207`.
-/

public section

namespace Matrix

open IsLocalRing

/-- A nonzero matrix over a field intertwining two integral matrix families is a nonzero scalar
multiple of an invertible integral matrix if the source family spans the full matrix algebra over
the valuation subring. -/
theorem exists_eq_smul_of_span_range_eq_top {K n ι : Type*} [Field K] [Fintype n] [DecidableEq n]
    {O : ValuationSubring K} {A B : ι → Matrix n n O} (P : Matrix n n K) (hP : P ≠ 0)
    (hA : Submodule.span O (Set.range A) = ⊤)
    (h : ∀ i, P * (A i).map O.subtype = (B i).map O.subtype * P) :
    ∃ (c : Kˣ) (Q : GL n O), P = (c : K) • Q.val.map O.subtype := by
  have hex : ∃ p : n × n, P p.1 p.2 ≠ 0 := not_forall.mp fun hz ↦
    hP (Matrix.ext fun i j ↦ by simpa using hz (i, j))
  obtain ⟨q, hq⟩ := hex
  obtain ⟨p, -, hp₀, hp⟩ := O.exists_ne_zero_and_div_mem (s := Finset.univ)
    (g := fun p : n × n ↦ P p.1 p.2) ⟨q, Finset.mem_univ _, hq⟩
  let c := P p.1 p.2
  have hc : c ≠ 0 := hp₀
  let Q : Matrix n n O := of fun i j ↦ ⟨P i j / c, hp (i, j) (Finset.mem_univ _)⟩
  have hP' : P = c • Q.map O.subtype := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.map_apply, Q, of_apply, ValuationSubring.subtype_apply,
      smul_eq_mul]
    rw [mul_comm, div_mul_cancel₀ _ hc]
  have hQ (i : ι) : Q * A i = B i * Q := by
    apply Matrix.map_injective O.subtype_injective
    simp only [Matrix.map_mul]
    apply smul_right_injective (Matrix n n K) hc
    simpa only [hP', smul_mul, Matrix.mul_smul] using h i
  have hdet : IsUnit Q.det := by
    rw [← residueKer_eq_bot_iff_isUnit_det, eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    by_contra hx₀
    obtain ⟨j, hj⟩ := not_forall.mp fun hj : ∀ j, x j = 0 ↦ hx₀ (funext hj)
    have hspan := span_range_map_eq_top (residue O) hA
    -- The kernel is preserved by the spanning family, hence by all residue matrices.
    have hstable (M : Matrix n n (ResidueField O)) : M *ᵥ x ∈ Q.residueKer := by
      have hm : M ∈ Submodule.span (ResidueField O) (Set.range fun i ↦ (A i).map (residue O)) :=
        hspan ▸ Submodule.mem_top
      induction hm using Submodule.span_induction with
      | mem M hm =>
        obtain ⟨i, rfl⟩ := hm
        have hi := congrArg (fun T : Matrix n n O ↦ T.map (residue O)) (hQ i)
        simp only [Matrix.map_mul] at hi
        rw [mem_residueKer, mulVec_mulVec, hi, ← mulVec_mulVec, mem_residueKer.mp hx, mulVec_zero]
      | zero => rw [zero_mulVec]; exact Submodule.zero_mem _
      | add M N _ _ hM hN => rw [add_mulVec]; exact Submodule.add_mem _ hM hN
      | smul a M _ hM => rw [smul_mulVec]; exact Submodule.smul_mem _ a hM
    have hs : Pi.single p.2 (1 : ResidueField O) ∈ Q.residueKer := by
      simpa only [single_mulVec_eq, inv_mul_cancel₀ hj, one_smul] using
        hstable (Matrix.single p.2 j (x j)⁻¹)
    have hentry := congrFun (mem_residueKer.mp hs) p.1
    rw [mulVec_single_one, col_apply, Matrix.map_apply] at hentry
    have hone : Q p.1 p.2 = 1 := by
      apply Subtype.ext
      simpa only [Q, of_apply, c, OneMemClass.coe_one] using div_self hc
    exact (one_ne_zero : (1 : ResidueField O) ≠ 0) (by simpa only [hone, map_one] using hentry)
  refine ⟨Units.mk0 c hc, GeneralLinearGroup.mk'' Q hdet, ?_⟩
  simpa only [Units.val_mk0, GeneralLinearGroup.val_mk''] using hP'

end Matrix
