/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Ellipticity.Complex
public import TauCeti.MeasureTheory.Function.L2Space.Integral
public import TauCeti.Analysis.PDE.Schrodinger.BoundedPotential
import TauCeti.Analysis.InnerProductSpace.Coercive

/-! # Throwaway use test -/

public section

open MeasureTheory Matrix TauCeti.PDE
open scoped ENNReal InnerProductSpace

#check @MeasureTheory.L2.mul_norm_sq_le_re_inner_of_ae
#check @IsUniformlyEllipticComplex.memLp_top_toEuclideanCLM
#check @IsUniformlyEllipticComplex.mul_norm_sq_le_re_inner_operatorMultiplication
#check @TauCeti.mul_norm_sq_le_re_inner_schrodingerOperator
#check @ContinuousLinearMap.isUnit_of_coercive
#check @TauCeti.mul_norm_le_norm_of_mul_norm_sq_le_re_inner

/-- General operator field, from the `L²` lemma. -/
theorem use_general {α 𝕜 E : Type*} [MeasurableSpace α] {μ : Measure α} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {T : Lp (E →L[𝕜] E) ∞ μ} {c : ℝ}
    (hT : ∀ᵐ x ∂μ, ∀ v, c * ‖v‖ ^ 2 ≤ RCLike.re ⟪T x v, v⟫_𝕜) (f : Lp E 2 μ) :
    c * ‖f‖ ^ 2 ≤ RCLike.re ⟪Lp.operatorMultiplication 2 T f, f⟫_𝕜 := by
  refine L2.mul_norm_sq_le_re_inner_of_ae ?_
  filter_upwards [hT, Lp.operatorMultiplication_ae T f] with x hx hf
  rw [hf]
  exact hx (f x)

/-- Positivity, `c = 0`. -/
theorem use_zero {α 𝕜 E : Type*} [MeasurableSpace α] {μ : Measure α} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {f g : Lp E 2 μ}
    (h : ∀ᵐ x ∂μ, 0 ≤ RCLike.re ⟪g x, f x⟫_𝕜) : 0 ≤ RCLike.re ⟪g, f⟫_𝕜 := by
  simpa using L2.mul_norm_sq_le_re_inner_of_ae (c := 0) (h.mono fun x hx ↦ by simpa using hx)

variable {X ι V : Type*} [MeasurableSpace X] [Fintype ι] [DecidableEq ι]
  {μ : Measure X} {A : X → Matrix ι ι ℂ} {lam Lam : ℝ}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Next step: the Kato form `J(u, v) = ⟪A D u, D v⟫` for a bounded gradient `D` is accretive. -/
theorem use_kato (hA : IsUniformlyEllipticComplex μ A lam Lam)
    (D : V →L[ℂ] Lp (EuclideanSpace ℂ ι) 2 μ) (u : V) :
    0 ≤ (⟪Lp.operatorMultiplication 2 (hA.memLp_top_toEuclideanCLM.toLp _) (D u), D u⟫_ℂ).re :=
  (mul_nonneg hA.pos.le (sq_nonneg _)).trans
    (hA.mul_norm_sq_le_re_inner_operatorMultiplication (D u))

/-- Gårding: `J + s ⟪·,·⟫` is coercive for the graph norm, as in the Lax–Milgram step of 12.1. -/
theorem use_garding (hA : IsUniformlyEllipticComplex μ A lam Lam) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (j : V →L[ℂ] H)
    (D : V →L[ℂ] Lp (EuclideanSpace ℂ ι) 2 μ) (hV : ∀ u, ‖u‖ ^ 2 = ‖j u‖ ^ 2 + ‖D u‖ ^ 2)
    (s : ℝ) (u : V) :
    min lam s * ‖u‖ ^ 2 ≤
      (⟪Lp.operatorMultiplication 2 (hA.memLp_top_toEuclideanCLM.toLp _) (D u), D u⟫_ℂ).re +
        s * ‖j u‖ ^ 2 := by
  have h := hA.mul_norm_sq_le_re_inner_operatorMultiplication (D u)
  rw [hV]
  nlinarith [min_le_left lam s, min_le_right lam s, sq_nonneg ‖j u‖, sq_nonneg ‖D u‖,
    mul_le_mul_of_nonneg_right (min_le_left lam s) (sq_nonneg ‖D u‖),
    mul_le_mul_of_nonneg_right (min_le_right lam s) (sq_nonneg ‖j u‖)]

/-- Multiplication by an elliptic field is invertible. -/
theorem use_unit (hA : IsUniformlyEllipticComplex μ A lam Lam) :
    IsUnit (Lp.operatorMultiplication 2 (hA.memLp_top_toEuclideanCLM.toLp _)) :=
  ContinuousLinearMap.isUnit_of_coercive _ hA.pos fun F ↦ by
    simpa only [RCLike.re_eq_complex_re] using
      hA.mul_norm_sq_le_re_inner_operatorMultiplication F
