/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Ellipticity.Complex
public import TauCeti.Analysis.PDE.Kato.Form
public import TauCeti.Analysis.PDE.Kato.OffDiagonal
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Sobolev.W1p.Complex.Multiplication

/-!
# Weighted estimates for the resolvent of a complex divergence-form operator

Let `A` be a uniformly elliptic field of complex matrices on an open set `Ω ⊆ ℝ^ι`, with constants
`λ ≤ Λ`, and `J(u, v) = ∫_Ω ⟪A ∇u, ∇v⟫` the form of `-div A∇` on `W^{1,2}(Ω; ℂ)`
(`TauCeti.PDE.katoForm`). This file tests `⟪u, v⟫ + t² J(u, v)`, the form of `1 - t² div A∇`,
against `v = exp (2 (c / t) φ) u`, where `φ` is a bounded smooth `1`-Lipschitz function and
`c = √λ / (4 Λ)` is the Davies–Gaffney rate. This is Davies' method of exponential conjugation.

## Main declarations

* `TauCeti.PDE.IsUniformlyEllipticComplex.exists_value_eq_exp_mul_and_integral_le_re`: the function
  `v = exp (2 (c / t) φ) u` lies in `W^{1,2}(Ω; ℂ)`, and the real part of `⟪u, v⟫ + t² J(u, v)`
  controls the weighted `L²` norms of `u` and `t ∇u`.

## References

* E. B. Davies, *Uniformly elliptic operators with measurable coefficients*, J. Funct. Anal. 132
  (1995), 141–169.
* P. Auscher, S. Hofmann, M. Lacey, A. McIntosh, Ph. Tchamitchian, *The solution of the Kato square
  root problem for second order elliptic operators on `ℝⁿ`*, Ann. of Math. (2) 156 (2002), 633–654.
-/

public section

open Matrix MeasureTheory TopologicalSpace
open scoped ContDiff Gradient InnerProductSpace

namespace TauCeti.PDE

variable {ι : Type*} [Fintype ι] {lam Lam : ℝ}

/-- A `1`-Lipschitz function `φ` has `‖∇φ‖ ≤ 1`. If moreover `|φ| ≤ M`, then the exponential weight
`exp (k φ)` and the norm of its gradient are at most `(1 + |k|) exp (|k| M)`. -/
private theorem exp_weight_bounds {φ : EuclideanSpace ℝ ι → ℝ} (hφL : LipschitzWith 1 φ) {M : ℝ}
    (hφM : ∀ x, |φ x| ≤ M) (k : ℝ) (x : EuclideanSpace ℝ ι) :
    ‖∇ φ x‖ ≤ 1 ∧ |Real.exp (k * φ x)| ≤ (1 + |k|) * Real.exp (|k| * M) ∧
      ‖∇ (fun y ↦ Real.exp (k * φ y)) x‖ ≤ (1 + |k|) * Real.exp (|k| * M) := by
  have hgrad : ‖∇ φ x‖ ≤ 1 := by
    rw [gradient, LinearIsometryEquiv.norm_map]
    exact norm_fderiv_le_of_lipschitz ℝ hφL
  have hexp : Real.exp (k * φ x) ≤ Real.exp (|k| * M) := by
    refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hφM x) (abs_nonneg k)
  refine ⟨hgrad, ?_, ?_⟩
  · rw [Real.abs_exp]
    nlinarith [abs_nonneg k, Real.exp_nonneg (|k| * M)]
  · rw [norm_gradient_exp_const_mul]
    calc |k| * Real.exp (k * φ x) * ‖∇ φ x‖ ≤ |k| * Real.exp (|k| * M) * 1 := by gcongr
      _ ≤ (1 + |k|) * Real.exp (|k| * M) := by nlinarith [Real.exp_nonneg (|k| * M)]

variable [DecidableEq ι] {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure]
  {Ω : Opens (EuclideanSpace ℝ ι)} {A : EuclideanSpace ℝ ι → Matrix ι ι ℂ}

/-- **Davies' test function for the form `J` of `-div A∇`.** Let `A` be uniformly elliptic on `Ω`,
with constants `λ ≤ Λ`, let `c = √λ / (4 Λ)` be the Davies–Gaffney rate, `t` a real number, and `φ`
a smooth `1`-Lipschitz function with `|φ| ≤ M`. For `u ∈ W^{1,2}(Ω; ℂ)` there is
`v ∈ W^{1,2}(Ω; ℂ)` with `v = ψ u` and `∇v = ψ ∇u + u ∇ψ` almost everywhere, where
`ψ = exp (2 (c / t) φ)`, and
`3/4 ∫ ψ (‖u‖² + λ t² ‖∇u‖²) ≤ Re (⟪u, v⟫ + t² J(u, v))`. -/
theorem IsUniformlyEllipticComplex.exists_value_eq_exp_mul_and_integral_le_re
    (hA : IsUniformlyEllipticComplex (μ.restrict Ω) A lam Lam) (t : ℝ) {φ : EuclideanSpace ℝ ι → ℝ}
    {M : ℝ} (hφ : ContDiff ℝ ∞ φ) (hφL : LipschitzWith 1 φ) (hφM : ∀ x, |φ x| ≤ M)
    (u : ComplexW12 μ Ω) :
    ∃ v : ComplexW12 μ Ω,
      (∀ᵐ x ∂μ.restrict Ω, ComplexW12.value v x =
        (Real.exp (2 * (daviesGaffneyRate lam Lam / t) * φ x) : ℂ) * ComplexW12.value u x) ∧
      (∀ᵐ x ∂μ.restrict Ω, ComplexW12.gradient v x =
        (Real.exp (2 * (daviesGaffneyRate lam Lam / t) * φ x) : ℂ) • ComplexW12.gradient u x +
          ComplexW12.value u x • EuclideanSpace.ofRealCLM
            (∇ (fun y ↦ Real.exp (2 * (daviesGaffneyRate lam Lam / t) * φ y)) x)) ∧
      3 / 4 * ∫ x in Ω, Real.exp (2 * (daviesGaffneyRate lam Lam / t) * φ x) *
          (‖ComplexW12.value u x‖ ^ 2 + lam * t ^ 2 * ‖ComplexW12.gradient u x‖ ^ 2) ∂μ ≤
        (⟪ComplexW12.value u, ComplexW12.value v⟫_ℂ +
          (t : ℂ) ^ 2 * katoForm hA.memLp_top_toEuclideanCLM u v).re := by
  have hb := exp_weight_bounds hφL hφM (2 * (daviesGaffneyRate lam Lam / t))
  have hψ : ContDiff ℝ ∞ fun x ↦ Real.exp (2 * (daviesGaffneyRate lam Lam / t) * φ x) :=
    (contDiff_const.mul hφ).exp
  have hB := (abs_nonneg _).trans (hb 0).2.1
  have hv := ComplexW12.value_contDiffSMulL_ae hψ hB (fun x _ ↦ (hb x).2.1)
    (fun x _ ↦ (hb x).2.2) u
  have hgv := ComplexW12.gradient_contDiffSMulL_ae hψ hB (fun x _ ↦ (hb x).2.1)
    (fun x _ ↦ (hb x).2.2) u
  set v := ComplexW12.contDiffSMulL _ hψ hB (fun x _ ↦ (hb x).2.1) (fun x _ ↦ (hb x).2.2) u
  refine ⟨v, hv, hgv, ?_⟩
  have hT := hA.memLp_top_toEuclideanCLM
  have hw : AEStronglyMeasurable
      (fun x ↦ Real.exp (2 * (daviesGaffneyRate lam Lam / t) * φ x)) (μ.restrict Ω) :=
    (Real.continuous_exp.comp (hφ.continuous.const_mul _)).aestronglyMeasurable
  have hint : Integrable (fun x ↦ ⟪toEuclideanCLM (𝕜 := ℂ) (A x) (ComplexW12.gradient u x),
      ComplexW12.gradient v x⟫_ℂ) (μ.restrict Ω) := by
    refine (L2.integrable_inner (𝕜 := ℂ) (Lp.operatorMultiplication 2 (hT.toLp _)
      (ComplexW12.gradient u)) (ComplexW12.gradient v)).congr ?_
    filter_upwards [Lp.operatorMultiplication_ae (hT.toLp _) (ComplexW12.gradient u),
      hT.coeFn_toLp] with x hx hTx
    rw [hx, hTx]
  have hu := (Lp.memLp (ComplexW12.value u)).norm.integrable_sq.bdd_mul hw
    (.of_forall fun x ↦ (hb x).2.1)
  have hgu := (Lp.memLp (ComplexW12.gradient u)).norm.integrable_sq.bdd_mul hw
    (.of_forall fun x ↦ (hb x).2.1)
  have hle := daviesGaffney_weighted_energy_le (t := t) hA.pos.le
    (w := fun x ↦ toEuclideanCLM (𝕜 := ℂ) (A x) (ComplexW12.gradient u x))
    (hA.accretive.mono fun x hx ↦ hx _)
    (hA.ae_norm_toEuclideanCLM_le.mono fun x hx ↦ ContinuousLinearMap.le_of_opNorm_le _ hx _)
    (.of_forall fun x ↦ (hb x).1) hu
    (hint.re.congr (hgv.mono fun x hx ↦ by simp only [hx, RCLike.re_eq_complex_re]))
    hgu.aestronglyMeasurable
  simp_rw [mul_add, mul_left_comm _ (lam * t ^ 2)]
  rw [integral_add hu (hgu.const_mul _), integral_const_mul]
  refine (le_of_eq (by ring)).trans (hle.trans_eq ?_)
  rw [Complex.add_re, ← Complex.ofReal_pow, Complex.re_ofReal_mul, L2.inner_def,
    katoForm_apply]
  congr 1
  · rw [← RCLike.re_eq_complex_re, ← integral_re (L2.integrable_inner _ _)]
    refine integral_congr_ae (hv.mono fun x hx ↦ ?_)
    simp only [hx, RCLike.re_eq_complex_re]
    rw [← smul_eq_mul (_ : ℂ), inner_smul_right, Complex.re_ofReal_mul,
      ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
  · rw [← RCLike.re_eq_complex_re, ← integral_re hint]
    congr 1
    exact integral_congr_ae (hgv.mono fun x hx ↦ by simp only [hx, RCLike.re_eq_complex_re])

end TauCeti.PDE
