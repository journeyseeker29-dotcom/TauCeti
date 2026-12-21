/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Kato.Operator
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Davies–Gaffney off-diagonal estimates for complex divergence-form operators

Foundational exponential-weight bounds, integral representation of the scaled Kato form, and
pointwise weighted coercivity estimates with decay rate `c = √λ / (4 Λ)`
(`TauCeti.PDE.daviesGaffneyRate`) for `TauCeti.PDE.IsUniformlyEllipticComplex`.

## References

* P. Auscher et al., *The solution of the Kato square root problem for second order elliptic
  operators on `ℝⁿ`*, Ann. of Math. 156 (2002), 633–654, §2.
* E. B. Davies, *Uniformly elliptic operators with measurable coefficients*, J. Funct. Anal. 132.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Topology
open scoped ENNReal InnerProductSpace Matrix

namespace TauCeti.PDE

variable {ι : Type*} [Fintype ι]

/-- The explicit Davies–Gaffney exponential decay rate `c = √λ / (4 Λ)`. -/
def daviesGaffneyRate (lam Lam : ℝ) : ℝ := Real.sqrt lam / (4 * Lam)

/-- Definitional formula for `daviesGaffneyRate`. -/
theorem daviesGaffneyRate_def (lam Lam : ℝ) :
    daviesGaffneyRate lam Lam = Real.sqrt lam / (4 * Lam) := (rfl)

/-- Positivity of the Davies–Gaffney decay rate `c = √λ / (4 Λ)`. -/
theorem daviesGaffneyRate_pos {lam Lam : ℝ} (hlam : 0 < lam) (hLam : 0 < Lam) :
    0 < daviesGaffneyRate lam Lam := div_pos (Real.sqrt_pos.mpr hlam) (by positivity)

/-- Smoothness, global bounds, and gradient identity for `ψ x = exp (2 α φ x)` when `φ` is smooth,
bounded above by `M`, and satisfies `‖∇φ‖ ≤ 1`. -/
theorem exp_two_mul_smooth_bounds {φ : EuclideanSpace ℝ ι → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    {M α : ℝ} (hα : 0 ≤ α) (hφ_le : ∀ x, φ x ≤ M) (hgradφ : ∀ x, ‖_root_.gradient φ x‖ ≤ 1) :
    let ψ : EuclideanSpace ℝ ι → ℝ := fun x => Real.exp (2 * α * φ x)
    let B : ℝ := max 1 (2 * α) * Real.exp (2 * α * M)
    ContDiff ℝ (⊤ : ℕ∞) ψ ∧ 0 ≤ B ∧ (∀ x, |ψ x| ≤ B) ∧ (∀ x, ‖_root_.gradient ψ x‖ ≤ B) ∧
      (∀ x, _root_.gradient ψ x = (2 * α * ψ x) • _root_.gradient φ x) := by
  intro ψ B
  have hB : 0 ≤ B := mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (Real.exp_nonneg _)
  have hgrad : ∀ x, _root_.gradient ψ x = (2 * α * ψ x) • _root_.gradient φ x := fun x => by
    have hfd : HasFDerivAt ψ ((2 * α * ψ x) • fderiv ℝ φ x) x := by
      simpa [ψ, smul_smul, mul_comm, mul_left_comm, mul_assoc] using
        ((hφ.differentiable (by simp) x).hasFDerivAt.const_mul (2 * α)).exp
    rw [gradient, hfd.fderiv, map_smul, gradient]
  refine ⟨(contDiff_const.mul hφ).exp, hB, fun x => ?_, fun x => ?_, hgrad⟩
  · rw [abs_of_pos (Real.exp_pos _)]
    exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hφ_le x) (by positivity))).trans <| by
      simpa using mul_le_mul_of_nonneg_right (le_max_left 1 (2 * α)) (Real.exp_nonneg (2 * α * M))
  · rw [hgrad x, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc 2 * α * Real.exp (2 * α * φ x) * ‖_root_.gradient φ x‖
        ≤ 2 * α * Real.exp (2 * α * M) * 1 := by have := hφ_le x; have := hgradφ x; gcongr
      _ ≤ B := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)

/-- Integrability of `exp (2 α φ x) * ‖g x‖ ^ 2` for `g ∈ L²` and measurable `φ ≤ M`. -/
theorem integrable_exp_mul_norm_sq {F : Type*} [NormedAddCommGroup F]
    {φ : EuclideanSpace ℝ ι → ℝ} (hφ : AEStronglyMeasurable φ (wholeSpaceMeasure ι))
    {M α : ℝ} (hα : 0 ≤ α) (hφ_le : ∀ x, φ x ≤ M) (g : Lp F 2 (wholeSpaceMeasure ι)) :
    Integrable (fun x => Real.exp (2 * α * φ x) * ‖g x‖ ^ 2) (wholeSpaceMeasure ι) := by
  refine (((Lp.memLp g).norm.integrable_sq).const_mul (Real.exp (2 * α * M))).mono'
    ((Real.continuous_exp.comp_aestronglyMeasurable (aestronglyMeasurable_const.mul hφ)).mul
      ((Lp.aestronglyMeasurable g).norm.pow 2))
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [hφ_le x])) (sq_nonneg _)

/-- AM-GM bound for the Davies–Gaffney cross term with `α = daviesGaffneyRate lam Lam / t`:
`2 α Λ t² a b ≤ (λ / 4) t² a² + (1 / 4) b²`. -/
theorem cross_term_am_gm {lam Lam t a b : ℝ} (hlam : 0 ≤ lam) :
    2 * (daviesGaffneyRate lam Lam / t) * Lam * t ^ 2 * a * b ≤
      (lam / 4) * t ^ 2 * a ^ 2 + (1 / 4) * b ^ 2 := by
  by_cases h0 : Lam = 0 ∨ t = 0
  · rcases h0 with rfl | rfl <;>
      simp only [daviesGaffneyRate, mul_zero, div_zero, zero_mul] <;> positivity
  · push Not at h0
    have hmul : 2 * (daviesGaffneyRate lam Lam / t) * Lam * t ^ 2 * a * b =
        (Real.sqrt lam / 2) * t * a * b := by
      simp only [daviesGaffneyRate]; field_simp [h0.1, h0.2]; ring
    have h1 : ((Real.sqrt lam / 2) * t * a) ^ 2 = (lam / 4) * t ^ 2 * a ^ 2 := by
      rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt hlam]; ring
    rw [hmul]; nlinarith [sq_nonneg ((Real.sqrt lam / 2) * t * a - (1 / 2) * b), h1]

section WeightedForm

variable [DecidableEq ι] {A : EuclideanSpace ℝ ι → Matrix ι ι ℂ} {lam Lam : ℝ}

/-- Real part of `scaledForm hA t u v` written as a single Bochner integral. -/
theorem re_scaledForm_eq_integral (hA : IsUniformlyEllipticComplex A lam Lam) (t : ℝ)
    (u v : ComplexW12 (volume : Measure (EuclideanSpace ℝ ι)) ⊤) :
    (scaledForm hA t u v).re =
      ∫ x, (t ^ 2 * (⟪hA.mulLpL (ComplexW12.gradient u) x, ComplexW12.gradient v x⟫_ℂ).re +
        (⟪ComplexW12.value u x, ComplexW12.value v x⟫_ℂ).re) ∂wholeSpaceMeasure ι := by
  have h1 := L2.integrable_inner (𝕜 := ℂ) (ComplexW12.value u) (ComplexW12.value v)
  have h2 := L2.integrable_inner (𝕜 := ℂ)
    (hA.mulLpL (ComplexW12.gradient u)) (ComplexW12.gradient v)
  rw [scaledForm_apply, Complex.add_re, ← Complex.ofReal_pow, Complex.re_ofReal_mul,
    katoForm_apply, L2.inner_def, L2.inner_def, ← Complex.reCLM_apply,
    ← ContinuousLinearMap.integral_comp_comm Complex.reCLM h2, ← Complex.reCLM_apply,
    ← ContinuousLinearMap.integral_comp_comm Complex.reCLM h1, ← integral_const_mul,
    ← integral_add ((Complex.reCLM.integrable_comp h2).const_mul _)
      (Complex.reCLM.integrable_comp h1)]
  congr 1

/-- Pointwise weighted Kato form lower bound at a single point `x`. -/
theorem pointwise_weighted_kato_bound {M : Matrix ι ι ℂ} {lam Lam ψ α : ℝ} (hψ : 0 ≤ ψ) (hα : 0 ≤ α)
    (hacc : ∀ ξ : EuclideanSpace ℂ ι, lam * ‖ξ‖ ^ 2 ≤ (⟪Matrix.toEuclideanLin M ξ, ξ⟫_ℂ).re)
    (hbdd : ∀ ξ ζ : EuclideanSpace ℂ ι, ‖⟪Matrix.toEuclideanLin M ξ, ζ⟫_ℂ‖ ≤ Lam * ‖ξ‖ * ‖ζ‖)
    {g : EuclideanSpace ℝ ι} (hg : ‖g‖ ≤ 1) (gu : EuclideanSpace ℂ ι) (ux : ℂ) :
    lam * ψ * ‖gu‖ ^ 2 - 2 * α * Lam * ψ * ‖gu‖ * ‖ux‖ ≤
      (⟪Matrix.toEuclideanLin M gu,
        (ψ : ℂ) • gu + ux • EuclideanSpace.ofRealCLM ((2 * α * ψ) • g)⟫_ℂ).re := by
  by_cases hgu : gu = 0; · simp [hgu]
  have hLam : 0 ≤ Lam := by
    nlinarith [hbdd gu gu, norm_nonneg (⟪Matrix.toEuclideanLin M gu, gu⟫_ℂ),
      sq_pos_of_pos (norm_pos_iff.mpr hgu)]
  rw [inner_add_right, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul]
  have hmain := mul_le_mul_of_nonneg_left (hacc gu) hψ
  have hnorm_vec : ‖ux • EuclideanSpace.ofRealCLM ((2 * α * ψ) • g)‖ ≤ 2 * α * ψ * ‖ux‖ := by
    rw [norm_smul, EuclideanSpace.norm_ofRealCLM, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    exact (by gcongr : ‖ux‖ * (2 * α * ψ * ‖g‖) ≤ ‖ux‖ * (2 * α * ψ * 1)).trans_eq (by ring)
  have hle : ‖⟪Matrix.toEuclideanLin M gu,
      ux • EuclideanSpace.ofRealCLM ((2 * α * ψ) • g)⟫_ℂ‖ ≤ 2 * α * Lam * ψ * ‖gu‖ * ‖ux‖ :=
    (hbdd gu _).trans <| (by gcongr : Lam * ‖gu‖ * _ ≤ Lam * ‖gu‖ * (2 * α * ψ * ‖ux‖)).trans_eq
      (by ring)
  linarith [(abs_le.mp (le_trans (Complex.abs_re_le_norm _) hle)).1]

end WeightedForm

end TauCeti.PDE
