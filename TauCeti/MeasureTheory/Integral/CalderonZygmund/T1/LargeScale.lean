/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.CalderonZygmund.T1.Basic
import TauCeti.MeasureTheory.Integral.CalderonZygmund.T1.Bump

/-!
# Bumps of large scale

Let the bilinear form `B` on Schwartz functions on a real normed space `V` of dimension `n` have the
weak boundedness property and an off-diagonal kernel of size at most `C |x - y| ^ (-n)`. For a fixed
`g` with compact support, `‖B φ g‖ ≤ C' * R ^ (n / 2)` for all normalized bumps `φ` of scale `R ≥ 1`,
at any point (`TauCeti.HasOffDiagKernel.exists_norm_apply_le_mul_sqrt_pow`).

The normalization of `φ` in `L¹` is `R ^ (-n) φ`. So, if `n ≥ 1`, the contribution of the scale `R`
to a decomposition of the first argument of `B` tends to `0` as `R → ∞`. No cancellation of `φ` or
`g` and no continuity of `B` is used. In the proof of the `T(1)` theorem this removes the lower end
of the sum over the scales.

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
`ball x R` and on `ball u 1`, `R ≥ 0`. Then `‖∫ y, K u y * ω y‖ ≤ 2 C μ (ball 0 1) √R ^ dim V`. -/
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
      exact (hKy.trans (div_le_self C.2 (one_le_pow₀ hy1))).trans (le_add_of_nonneg_right h₂)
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
property and an off-diagonal kernel `K` with `‖K x y‖ ≤ C_K / dist x y ^ dim V` for `x ≠ y`, and let
`g` have compact support. Then there is `C` such that `‖B φ g‖ ≤ C * √R ^ dim V` for every
normalized bump `φ` of scale `R ≥ 1`, at any point. The transpose `B.flip` satisfies the same
hypotheses, which bounds `B g φ`. -/
theorem HasOffDiagKernel.exists_norm_apply_le_mul_sqrt_pow (hB : HasOffDiagKernel B K μ) {C_K : ℝ≥0}
    (hK : ∀ x y, x ≠ y → ‖K x y‖ ≤ C_K / dist x y ^ (finrank ℝ V : ℝ)) {N : ℕ} {C_W : ℝ}
    (hW : HasWeakBoundedness B N C_W) {g : 𝓢(V, ℂ)} (hg : HasCompactSupport g) :
    ∃ C : ℝ, ∀ {φ : 𝓢(V, ℂ)} {x : V} {R : ℝ}, 1 ≤ R → IsNormalizedBump φ N x R →
      ‖B φ g‖ ≤ C * √R ^ finrank ℝ V := by
  obtain ⟨ρ, hρ, hgρ⟩ := hg.isCompact.isBounded.subset_ball_lt 1 0
  have hρ0 : 0 < ρ := one_pos.trans hρ
  -- `χ` is `1` on `ball 0 (2 * ρ)`. Both `χ` and `g` are multiples of bumps of scale `S`.
  let b : ContDiffBump (0 : V) := ⟨1, 2, one_pos, one_lt_two⟩
  have hs : 0 < 2 * ρ := by positivity
  set χ : 𝓢(V, ℂ) := b.cutoffAt 0 hs.ne'
  set S := 5 * ρ
  have hS1 : 1 ≤ S := by simp only [S]; linarith
  have hS0 : 0 < S := one_pos.trans_le hS1
  obtain ⟨a, ha, haχ⟩ := χ.exists_isNormalizedBump_inv_smul N hS0
    ((b.tsupport_cutoffAt_subset_closedBall 0 hs).trans
      (closedBall_subset_ball (by simp only [b, S]; linarith)))
  obtain ⟨c, hc, hcg⟩ := g.exists_isNormalizedBump_inv_smul N hS0
    (hgρ.trans (ball_subset_ball (by simp only [S]; linarith)))
  refine ⟨a * (2 ^ N * S ^ N * c * (C_W * S ^ finrank ℝ V)) +
    2 * C_K * μ.real (ball (0 : V) 1) * ∫ u, ‖g u‖ ∂μ, fun {φ x R} hR hφ ↦ ?_⟩
  have hR0 := hφ.radius_pos
  set θ : 𝓢(V, ℂ) := smulLeftCLM ℂ φ (a⁻¹ • χ)
  have hθ (u : V) : θ u = φ u * (a⁻¹ • χ) u := smulLeftCLM_apply_apply φ.hasTemperateGrowth _ _
  -- Near the support of `g`: weak boundedness.
  have hnear : ‖B θ g‖ ≤ 2 ^ N * S ^ N * c * (C_W * S ^ finrank ℝ V) := by
    refine hW.norm_le_of_inv_smul (by positivity) hc
      (haχ.inv_smul_of_eq_mul (B := S ^ N) (fun i hi u _ ↦ ?_) hθ) hcg
    calc _ ≤ R ^ (-(i : ℤ)) := hφ.norm_iteratedFDeriv_le i hi u
      _ ≤ 1 := by rw [zpow_neg, zpow_natCast]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hR)
      _ ≤ S ^ N * (S ^ i)⁻¹ := by
        rw [← div_eq_mul_inv, one_le_div (by positivity)]; gcongr; exact hS1
      _ = _ := by rw [zpow_neg, zpow_natCast]
  -- Away from it: the kernel.
  set ω := φ - a • θ
  have hω (y : V) : ω y = φ y * (1 - χ y) := by
    simp only [ω, sub_apply, smul_apply, hθ, Complex.real_smul]
    push_cast
    field_simp
  have hω0 (y : V) (hy : y ∈ ball (0 : V) (2 * ρ)) : ω y = 0 := by
    rw [hω, b.cutoffAt_eq_one_of_mem_closedBall hs (by simpa [b] using ball_subset_closedBall hy),
      sub_self, mul_zero]
  have hωR (y : V) (hy : y ∉ ball x R) : ω y = 0 := by
    rw [hω, image_eq_zero_of_notMem_tsupport fun h ↦ hy (hφ.tsupport_subset h), zero_mul]
  have hωc : HasCompactSupport ω := .of_support_subset_closedBall (x := x) (r := R) fun y hy ↦
    ball_subset_closedBall (not_not.1 (mt (hωR y) hy))
  have hdisj : Disjoint (tsupport ω) (tsupport g) := by
    refine disjoint_of_subset (closure_minimal (fun y hy ↦ mt (hω0 y) hy)
      isOpen_ball.isClosed_compl) (hgρ.trans (ball_subset_ball (by linarith))) disjoint_compl_left
  have hfar : ‖B ω g‖ ≤ 2 * C_K * μ.real (ball (0 : V) 1) * √R ^ finrank ℝ V *
      ∫ u, ‖g u‖ ∂μ := by
    rw [hB.eq_integral ω g hωc hg hdisj, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (g.integrable.norm.const_mul _) (.of_forall fun u ↦ ?_)
    rw [integral_mul_const, norm_mul]
    by_cases hu : g u = 0
    · simp [hu]
    have hu' : dist u 0 < ρ := hgρ (subset_tsupport _ hu)
    gcongr
    refine norm_integral_mul_le_mul_sqrt_pow hK (fun y ↦ ?_) hR0 hωR fun y hy ↦ hω0 y ?_
    · rw [hω, norm_mul]
      exact mul_le_one₀ (hφ.norm_le_one y) (norm_nonneg _) (b.norm_one_sub_cutoffAt_le_one _ _ y)
    · rw [mem_ball] at hy ⊢
      linarith [dist_triangle y u 0]
  have h1 : 1 ≤ √R ^ finrank ℝ V := one_le_pow₀ (Real.one_le_sqrt.2 hR)
  have hW0 := hW.nonneg
  calc ‖B φ g‖ = ‖a • B θ g + B ω g‖ := by
        simp only [ω, map_sub, LinearMap.sub_apply, LinearMap.map_smul_of_tower,
          LinearMap.smul_apply, add_sub_cancel]
    _ ≤ a * (2 ^ N * S ^ N * c * (C_W * S ^ finrank ℝ V)) * √R ^ finrank ℝ V +
        2 * C_K * μ.real (ball (0 : V) 1) * √R ^ finrank ℝ V * ∫ u, ‖g u‖ ∂μ := by
        refine norm_add_le_of_le ?_ hfar
        rw [norm_smul, Real.norm_of_nonneg ha.le]
        exact (mul_le_mul_of_nonneg_left hnear ha.le).trans (le_mul_of_one_le_right (by positivity) h1)
    _ = _ := by ring

end TauCeti
