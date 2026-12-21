/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.Sets.Opens
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Complex uniformly elliptic matrix coefficient fields

Let `ι` be a finite index type and `A : ℝ^ι → Matrix ι ι ℂ` a measurable complex matrix-valued
coefficient field on `EuclideanSpace ℝ ι`. This file defines the uniform ellipticity (accretivity)
and boundedness predicate `TauCeti.PDE.IsUniformlyEllipticComplex A lam Lam`:

`λ ‖ξ‖² ≤ Re ⟪A(x) ξ, ξ⟫_ℂ`  and  `‖⟪A(x) ξ, ζ⟫_ℂ‖ ≤ Λ ‖ξ‖ ‖ζ‖`

for almost every `x ∈ ℝ^ι` and all `ξ, ζ ∈ ℂ^ι`, where `0 < λ ≤ Λ`.

## Main declarations

* `TauCeti.PDE.IsUniformlyEllipticComplex`: the uniform ellipticity and boundedness predicate on
  complex matrix fields.
* `TauCeti.PDE.IsUniformlyEllipticComplex.norm_toEuclideanLin_ae`: pointwise operator norm bound
  `‖A(x) ξ‖ ≤ Λ ‖ξ‖` almost everywhere.
* `TauCeti.PDE.IsUniformlyEllipticComplex.arccos_div_lt_pi_div_two`: the sector angle
  `arccos (λ / Λ)` is strictly less than `π / 2`.
* `TauCeti.PDE.IsUniformlyEllipticComplex.conjTranspose`: closure under pointwise conjugate
  transpose `Aᴴ`.
* `TauCeti.PDE.IsUniformlyEllipticComplex.mulLpL`: bounded `L²` multiplication operator by `A`,
  with norm bound `norm_mulLpL_le` and adjoint identity `inner_mulLpL`.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix

namespace TauCeti.PDE

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Shorthand for the whole-space measure `volume.restrict (⊤ : Opens (EuclideanSpace ℝ ι))`. -/
noncomputable abbrev wholeSpaceMeasure (ι : Type*) [Fintype ι] : Measure (EuclideanSpace ℝ ι) :=
  volume.restrict (⊤ : Opens (EuclideanSpace ℝ ι))

/-- The whole-space restricted measure equals Lebesgue `volume`. -/
@[simp]
theorem wholeSpaceMeasure_eq_volume (ι : Type*) [Fintype ι] :
    wholeSpaceMeasure ι = (volume : Measure (EuclideanSpace ℝ ι)) := by
  rw [wholeSpaceMeasure, Opens.coe_top, Measure.restrict_univ]

/-- Uniform ellipticity (accretivity) and boundedness of a measurable complex matrix-valued
coefficient function `A : ℝ^ι → Matrix ι ι ℂ` with constants `0 < lam ≤ Lam`. -/
structure IsUniformlyEllipticComplex (A : EuclideanSpace ℝ ι → Matrix ι ι ℂ) (lam Lam : ℝ) :
    Prop where
  /-- Each matrix entry `x ↦ A x i j` is a.e. measurable with respect to Lebesgue measure. -/
  aemeasurable : ∀ i j, AEMeasurable (fun x => A x i j) volume
  /-- The ellipticity constant `lam` is strictly positive. -/
  lam_pos : 0 < lam
  /-- The ellipticity constant does not exceed the upper bound `Lam`. -/
  lam_le_Lam : lam ≤ Lam
  /-- Pointwise a.e. uniform accretivity `lam ‖ξ‖² ≤ Re ⟪A(x) ξ, ξ⟫`. -/
  accretive : ∀ᵐ x ∂volume, ∀ ξ : EuclideanSpace ℂ ι,
    lam * ‖ξ‖ ^ 2 ≤ (⟪Matrix.toEuclideanLin (A x) ξ, ξ⟫_ℂ).re
  /-- Pointwise a.e. uniform boundedness `‖⟪A(x) ξ, ζ⟫‖ ≤ Lam ‖ξ‖ ‖ζ‖`. -/
  bounded : ∀ᵐ x ∂volume, ∀ ξ ζ : EuclideanSpace ℂ ι,
    ‖⟪Matrix.toEuclideanLin (A x) ξ, ζ⟫_ℂ‖ ≤ Lam * ‖ξ‖ * ‖ζ‖

namespace IsUniformlyEllipticComplex

variable {A : EuclideanSpace ℝ ι → Matrix ι ι ℂ} {lam Lam : ℝ}

/-- `Lam` is positive. -/
theorem Lam_pos (hA : IsUniformlyEllipticComplex A lam Lam) : 0 < Lam :=
  lt_of_lt_of_le hA.lam_pos hA.lam_le_Lam

/-- The sector angle `ω = arccos(λ / Λ)` is strictly less than `π / 2`. -/
theorem arccos_div_lt_pi_div_two (hA : IsUniformlyEllipticComplex A lam Lam) :
    Real.arccos (lam / Lam) < Real.pi / 2 := by
  rw [← Real.arccos_zero]
  exact Real.arccos_lt_arccos (by linarith [div_pos hA.lam_pos hA.Lam_pos])
    (div_pos hA.lam_pos hA.Lam_pos) ((div_le_one hA.Lam_pos).mpr hA.lam_le_Lam)

/-- Pointwise operator norm bound `‖A(x) ξ‖ ≤ Λ ‖ξ‖` almost everywhere. -/
theorem norm_toEuclideanLin_ae (hA : IsUniformlyEllipticComplex A lam Lam) :
    ∀ᵐ x ∂volume, ∀ ξ : EuclideanSpace ℂ ι, ‖Matrix.toEuclideanLin (A x) ξ‖ ≤ Lam * ‖ξ‖ := by
  filter_upwards [hA.bounded] with x hx ξ
  by_cases h0 : Matrix.toEuclideanLin (A x) ξ = 0
  · rw [h0, norm_zero]
    exact mul_nonneg hA.Lam_pos.le (norm_nonneg _)
  · have hpos : 0 < ‖Matrix.toEuclideanLin (A x) ξ‖ := norm_pos_iff.mpr h0
    have hsq : ‖Matrix.toEuclideanLin (A x) ξ‖ ^ 2 ≤
        Lam * ‖ξ‖ * ‖Matrix.toEuclideanLin (A x) ξ‖ := by
      have h := hx ξ (Matrix.toEuclideanLin (A x) ξ)
      rwa [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
        abs_of_nonneg (norm_nonneg _)] at h
    nlinarith

/-- The pointwise conjugate transpose `Aᴴ` is uniformly elliptic with the same constants
`lam` and `Lam`. -/
theorem conjTranspose (hA : IsUniformlyEllipticComplex A lam Lam) :
    IsUniformlyEllipticComplex (fun x => (A x)ᴴ) lam Lam where
  aemeasurable := fun i j =>
    Complex.continuous_conj.measurable.comp_aemeasurable (hA.aemeasurable j i)
  lam_pos := hA.lam_pos
  lam_le_Lam := hA.lam_le_Lam
  accretive := by
    filter_upwards [hA.accretive] with x hx ξ
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left,
      ← inner_conj_symm, Complex.conj_re]
    exact hx ξ
  bounded := by
    filter_upwards [hA.bounded] with x hx ξ ζ
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left,
      ← inner_conj_symm, Complex.norm_conj]
    have h := hx ζ ξ
    linarith

/-- Pointwise multiplication by `A` preserves `MemLp · 2`. -/
theorem memLp_toEuclideanLin (hA : IsUniformlyEllipticComplex A lam Lam)
    (F : Lp (EuclideanSpace ℂ ι) 2 (wholeSpaceMeasure ι)) :
    MemLp (fun x => Matrix.toEuclideanLin (A x) (F x)) 2 (wholeSpaceMeasure ι) := by
  have hmeas : AEStronglyMeasurable
      (fun x => Matrix.toEuclideanLin (A x) (F x)) (wholeSpaceMeasure ι) := by
    have hcoord : ∀ i : ι, AEStronglyMeasurable
        (fun x => (Matrix.toEuclideanLin (A x) (F x)).ofLp i) (wholeSpaceMeasure ι) := by
      intro i
      have heq : (fun x => (Matrix.toEuclideanLin (A x) (F x)).ofLp i) =
          fun x => ∑ j : ι, A x i j * (F x).ofLp j := by
        ext x
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      rw [heq]
      refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ => ?_
      have hAij : AEStronglyMeasurable (fun x => A x i j) (wholeSpaceMeasure ι) := by
        rw [wholeSpaceMeasure_eq_volume]
        exact (hA.aemeasurable i j).aestronglyMeasurable
      have hFj : AEStronglyMeasurable (fun x => (F x).ofLp j) (wholeSpaceMeasure ι) :=
        (PiLp.continuous_apply 2 (fun _ : ι => ℂ) j).comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable F)
      exact hAij.mul hFj
    exact (PiLp.continuous_toLp 2 (fun _ : ι => ℂ)).comp_aestronglyMeasurable
      (aemeasurable_pi_iff.mpr fun i => (hcoord i).aemeasurable).aestronglyMeasurable
  have hacc : ∀ᵐ x ∂wholeSpaceMeasure ι,
      ∀ ξ : EuclideanSpace ℂ ι, ‖Matrix.toEuclideanLin (A x) ξ‖ ≤ Lam * ‖ξ‖ := by
    simpa only [wholeSpaceMeasure_eq_volume] using hA.norm_toEuclideanLin_ae
  exact ((Lp.memLp F).norm.const_mul Lam).mono' hmeas (by
    filter_upwards [hacc] with x hx
    exact hx (F x))

/-- Pointwise multiplication by `A` preserves `L²(ℝ^ι; ℂ^ι)` and has norm at most `Λ`. -/
def mulLpL (hA : IsUniformlyEllipticComplex A lam Lam) :
    Lp (EuclideanSpace ℂ ι) 2 (wholeSpaceMeasure ι) →L[ℂ]
      Lp (EuclideanSpace ℂ ι) 2 (wholeSpaceMeasure ι) :=
  LinearMap.mkContinuous
    { toFun F := (hA.memLp_toEuclideanLin F).toLp _
      map_add' F G := by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (hA.memLp_toEuclideanLin (F + G)),
          MemLp.coeFn_toLp (hA.memLp_toEuclideanLin F),
          MemLp.coeFn_toLp (hA.memLp_toEuclideanLin G),
          Lp.coeFn_add F G,
          Lp.coeFn_add ((hA.memLp_toEuclideanLin F).toLp _)
            ((hA.memLp_toEuclideanLin G).toLp _)] with x h1 h2 h3 h4 h5
        rw [h1, h5, Pi.add_apply, h2, h3, h4, Pi.add_apply, map_add]
      map_smul' c F := by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (hA.memLp_toEuclideanLin (c • F)),
          MemLp.coeFn_toLp (hA.memLp_toEuclideanLin F),
          Lp.coeFn_smul c F,
          Lp.coeFn_smul c ((hA.memLp_toEuclideanLin F).toLp _)] with x h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h4, Pi.smul_apply, h2, h3, Pi.smul_apply, map_smul] }
    Lam (fun F => by
      -- Unfold LinearMap.mkContinuous application to bound the L² norm by Λ ‖F‖.
      change ‖(hA.memLp_toEuclideanLin F).toLp _‖ ≤ Lam * ‖F‖
      have hacc : ∀ᵐ x ∂wholeSpaceMeasure ι,
          ∀ ξ : EuclideanSpace ℂ ι, ‖Matrix.toEuclideanLin (A x) ξ‖ ≤ Lam * ‖ξ‖ := by
        simpa only [wholeSpaceMeasure_eq_volume] using hA.norm_toEuclideanLin_ae
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [MemLp.coeFn_toLp (hA.memLp_toEuclideanLin F), hacc] with x h1 hx
      rw [h1]
      exact hx (F x))

/-- Pointwise a.e. formula for `hA.mulLpL F`. -/
theorem mulLpL_apply_ae (hA : IsUniformlyEllipticComplex A lam Lam)
    (F : Lp (EuclideanSpace ℂ ι) 2 (wholeSpaceMeasure ι)) :
    ∀ᵐ x ∂wholeSpaceMeasure ι, hA.mulLpL F x = Matrix.toEuclideanLin (A x) (F x) :=
  MemLp.coeFn_toLp (hA.memLp_toEuclideanLin F)

/-- Operator norm bound `‖hA.mulLpL F‖ ≤ Λ ‖F‖`. -/
theorem norm_mulLpL_le (hA : IsUniformlyEllipticComplex A lam Lam)
    (F : Lp (EuclideanSpace ℂ ι) 2 (wholeSpaceMeasure ι)) :
    ‖hA.mulLpL F‖ ≤ Lam * ‖F‖ := by
  have hnorm : ‖hA.mulLpL‖ ≤ Lam := by
    unfold mulLpL
    exact LinearMap.mkContinuous_norm_le _ hA.Lam_pos.le _
  exact (hA.mulLpL.le_opNorm F).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg F))

/-- Adjoint identity for `mulLpL`: `⟪hA.mulLpL F, G⟫ = ⟪F, hA.conjTranspose.mulLpL G⟫`. -/
theorem inner_mulLpL (hA : IsUniformlyEllipticComplex A lam Lam)
    (F G : Lp (EuclideanSpace ℂ ι) 2 (wholeSpaceMeasure ι)) :
    ⟪hA.mulLpL F, G⟫_ℂ = ⟪F, hA.conjTranspose.mulLpL G⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hA.mulLpL_apply_ae F, hA.conjTranspose.mulLpL_apply_ae G] with x h1 h2
  rw [h1, h2, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

end IsUniformlyEllipticComplex

end TauCeti.PDE
