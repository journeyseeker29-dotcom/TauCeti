/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.CalderonZygmund.T1.Basic
import TauCeti.MeasureTheory.Integral.CalderonZygmund.T1.Bump
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Bumps of large scale

Let the bilinear form `B` on Schwartz functions on a real normed space `V` of dimension `n` have the
weak boundedness property of order `N` and an off-diagonal kernel of size at most `C |x - y| ^ (-n)`
with respect to an additive Haar measure. For a fixed `g` with compact support,
`‖B φ g‖ ≤ C' * R ^ (n / 2)` for all normalized bumps `φ` of order `N` of scale `R ≥ 1`, at any
point (`TauCeti.HasOffDiagKernel.exists_norm_apply_le_mul_sqrt_pow`). No cancellation of `φ` or `g`
and no continuity of `B` is assumed.

In the proof of the `T(1)` theorem this controls the form on the averages of a function at a large
scale `R`, which are integrals of translates of such a bump divided by `R ^ n`.

## References

* G. David and J.-L. Journé, *A boundedness criterion for generalized Calderón–Zygmund
  operators*, Ann. of Math. 120 (1984), 371–397.
* E. M. Stein, *Harmonic Analysis*, Princeton University Press, 1993, Ch. VII, §3.
-/

public section

open MeasureTheory Metric Module SchwartzMap Set
open scoped NNReal

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]
  {B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ} {K : V → V → ℂ}

/-- Let `‖K u y‖ ≤ C / dist u y ^ dim V` for `u ≠ y`, let `‖ω‖ ≤ 1`, and let `ω` vanish outside
`ball x R` and on `ball u 1`, `R > 0`. Then `‖∫ y, K u y * ω y‖ ≤ 2 C μ (ball 0 1) √R ^ dim V`. -/
private theorem norm_integral_mul_le_mul_sqrt_pow {C : ℝ≥0}
    (hK : ∀ x y, x ≠ y → ‖K x y‖ ≤ C / dist x y ^ (finrank ℝ V : ℝ)) {ω : V → ℂ}
    (hω : ∀ y, ‖ω y‖ ≤ 1) {x u : V} {R : ℝ} (hR : 0 < R) (hωR : ∀ y ∉ ball x R, ω y = 0)
    (hω1 : ∀ y ∈ ball u 1, ω y = 0) :
    ‖∫ y, K u y * ω y ∂μ‖ ≤ 2 * C * μ.real (ball (0 : V) 1) * √R ^ finrank ℝ V := by
  set n := finrank ℝ V
  have hs : 0 < √R := Real.sqrt_pos.2 hR
  -- The integrand is at most `C` on `ball u √R` and at most `C / √R ^ n` elsewhere on `ball x R`.
  have hle (y : V) : ‖K u y * ω y‖ ≤ (ball u √R).indicator (fun _ ↦ (C : ℝ)) y +
      (ball x R).indicator (fun _ ↦ C * (√R ^ n)⁻¹) y := by
    have h₁ : 0 ≤ (ball u √R).indicator (fun _ ↦ (C : ℝ)) y := indicator_nonneg (by simp) _
    have h₂ : 0 ≤ (ball x R).indicator (fun _ ↦ C * (√R ^ n)⁻¹) y :=
      indicator_nonneg (fun _ _ ↦ by positivity) _
    by_cases h0 : ω y = 0
    · rw [h0, mul_zero, norm_zero]
      positivity
    have hyR : y ∈ ball x R := not_not.1 (mt (hωR y) h0)
    have hy1 : 1 ≤ dist u y := by
      rw [dist_comm]; exact not_lt.1 (mt (hω1 y) h0)
    have hKy : ‖K u y * ω y‖ ≤ C / dist u y ^ n := by
      rw [norm_mul, ← Real.rpow_natCast]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hω y)).trans
        (hK u y (dist_pos.1 (one_pos.trans_le hy1)))
    by_cases hy : y ∈ ball u √R
    · rw [indicator_of_mem hy]
      exact (hKy.trans (div_le_self C.coe_nonneg (one_le_pow₀ hy1))).trans
        (le_add_of_nonneg_right h₂)
    · rw [indicator_of_mem hyR]
      refine (hKy.trans ?_).trans (le_add_of_nonneg_left h₁)
      rw [div_eq_mul_inv]
      gcongr
      rw [dist_comm]
      exact not_lt.1 hy
  have hi (z : V) (r a : ℝ) : Integrable ((ball z r).indicator fun _ ↦ a) μ :=
    (integrable_indicator_iff measurableSet_ball).2 (integrableOn_const measure_ball_lt_top.ne)
  refine (norm_integral_le_of_norm_le ((hi _ _ _).add (hi _ _ _)) (.of_forall hle)).trans_eq ?_
  rw [integral_add' (hi _ _ _) (hi _ _ _), integral_indicator_const _ measurableSet_ball,
    integral_indicator_const _ measurableSet_ball, μ.addHaar_real_ball_of_pos _ hs,
    μ.addHaar_real_ball_of_pos _ hR, smul_eq_mul, smul_eq_mul]
  have hRn : R ^ n = √R ^ n * √R ^ n := by rw [← mul_pow, Real.mul_self_sqrt hR.le]
  rw [hRn]
  field_simp
  ring

/-- **Normalized bumps of large scale against a fixed function.** Let `B` have the weak boundedness
property of order `N` and an off-diagonal kernel `K` with `‖K x y‖ ≤ C_K / dist x y ^ dim V` for
`x ≠ y`, and let `g` have compact support. Then there is `C` such that `‖B φ g‖ ≤ C * √R ^ dim V`
for every normalized bump `φ` of order `N` of scale `R ≥ 1`, at any point. If `K` is continuous off
the diagonal, the same holds for `B g φ`, by `HasOffDiagKernel.flip`. -/
theorem HasOffDiagKernel.exists_norm_apply_le_mul_sqrt_pow (hB : HasOffDiagKernel B K μ) {C_K : ℝ≥0}
    (hK : ∀ x y, x ≠ y → ‖K x y‖ ≤ C_K / dist x y ^ (finrank ℝ V : ℝ)) {N : ℕ} {C_W : ℝ}
    (hW : HasWeakBoundedness B N C_W) {g : 𝓢(V, ℂ)} (hg : HasCompactSupport g) :
    ∃ C : ℝ, ∀ {φ : 𝓢(V, ℂ)} {x : V} {R : ℝ}, 1 ≤ R → IsNormalizedBump φ N x R →
      ‖B φ g‖ ≤ C * √R ^ finrank ℝ V := by
  obtain ⟨ρ, hρ, hgρ⟩ := hg.isCompact.isBounded.subset_ball_lt 1 0
  -- `χ` is a cutoff equal to `1` on `ball 0 (2 * ρ)`.
  let b : ContDiffBump (0 : V) := ⟨1, 2, one_pos, one_lt_two⟩
  have hs : 0 < 2 * ρ := by linarith
  set χ : 𝓢(V, ℂ) := b.cutoffAt 0 hs.ne'
  obtain ⟨C, hC⟩ := hW.exists_norm_apply_le_of_eq_mul (b.hasCompactSupport_cutoffAt 0 hs.ne') hg
  refine ⟨C + 2 * C_K * μ.real (ball (0 : V) 1) * ∫ u, ‖g u‖ ∂μ, fun {φ x R} hR hφ ↦ ?_⟩
  set θ : 𝓢(V, ℂ) := smulLeftCLM ℂ φ χ
  have hθ (u : V) : θ u = φ u * χ u := smulLeftCLM_apply_apply φ.hasTemperateGrowth _ _
  -- `ω` is `φ` away from the support of `g`, where the kernel gives `B`.
  set ω := φ - θ
  have hω (y : V) : ω y = φ y * (1 - χ y) := by rw [sub_apply, hθ, mul_one_sub]
  have hω0 (y : V) (hy : y ∈ ball (0 : V) (2 * ρ)) : ω y = 0 := by
    rw [hω, b.cutoffAt_eq_one_of_mem_closedBall hs (by simpa [b] using ball_subset_closedBall hy),
      sub_self, mul_zero]
  have hωR (y : V) (hy : y ∉ ball x R) : ω y = 0 := by
    rw [hω, image_eq_zero_of_notMem_tsupport fun h ↦ hy (hφ.tsupport_subset h), zero_mul]
  have hωc : HasCompactSupport ω := .intro (isCompact_closedBall x R) fun y hy ↦
    hωR y fun h ↦ hy (ball_subset_closedBall h)
  have hdisj : Disjoint (tsupport ω) (tsupport g) := disjoint_compl_left.mono
    (closure_minimal (fun y hy ↦ mt (hω0 y) hy) isOpen_ball.isClosed_compl)
    (hgρ.trans (ball_subset_ball (by linarith)))
  have hfar : ‖B ω g‖ ≤ 2 * C_K * μ.real (ball (0 : V) 1) * √R ^ finrank ℝ V *
      ∫ u, ‖g u‖ ∂μ := by
    rw [hB.eq_integral ω g hωc hg hdisj, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (g.integrable.norm.const_mul _) (.of_forall fun u ↦ ?_)
    rw [integral_mul_const, norm_mul]
    by_cases hu : g u = 0
    · simp [hu]
    have hu' : dist u 0 < ρ := hgρ (subset_tsupport _ hu)
    gcongr
    refine norm_integral_mul_le_mul_sqrt_pow hK (fun y ↦ ?_) hφ.radius_pos hωR fun y hy ↦ hω0 y ?_
    · rw [hω, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hφ.norm_le_one y)).trans
        (b.norm_one_sub_cutoffAt_le_one _ _ y)
    · rw [mem_ball] at hy ⊢
      linarith [dist_triangle y u 0]
  calc ‖B φ g‖ = ‖B θ g + B ω g‖ := by simp [ω]
    _ ≤ C * √R ^ finrank ℝ V +
        2 * C_K * μ.real (ball (0 : V) 1) * √R ^ finrank ℝ V * ∫ u, ‖g u‖ ∂μ := by
      have h := hC (fun i hi u ↦ (hφ.norm_iteratedFDeriv_le i hi u).trans
        (zpow_le_one_of_nonpos₀ hR (by simp))) hθ
      exact norm_add_le_of_le (h.trans (le_mul_of_one_le_right ((norm_nonneg _).trans h)
        (one_le_pow₀ (Real.one_le_sqrt.2 hR)))) hfar
    _ = _ := by ring

end TauCeti
