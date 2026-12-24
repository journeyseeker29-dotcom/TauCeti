/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.CalderonZygmund.T1.Basic
import TauCeti.MeasureTheory.Integral.CalderonZygmund.T1.Bump
import TauCeti.MeasureTheory.Integral.Bochner.MeanZero
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Topology.Instances.RealVectorSpace

/-!
# Almost orthogonality for standard kernels

This file bounds a standard kernel `K` tested against a function `φ` of integral zero. Let `K` have
values in a normed ring, growth exponent `n`, constant `C` and smoothness exponent `δ`, on a
pseudometric space with a measure. Let `φ` be integrable, vanish almost everywhere off
`closedBall y s`, and satisfy `∫ φ = 0`.

* `TauCeti.IsStandardKernel.norm_integral_smul_le_of_lt_dist`: if `2 * s < dist u y`, then
  `‖∫ v, K u v • φ v‖ ≤ C * s ^ δ / dist u y ^ (n + δ) * ‖φ‖₁`, where `φ` has values in a real
  normed space on which the ring acts boundedly.
* `TauCeti.IsStandardKernel.norm_integral_smul_left_le_of_lt_dist`: the same bound for
  `∫ v, K v u • φ v`.
* `TauCeti.IsStandardKernel.norm_integral_integral_mul_mul_le`: if `0 ≤ n + δ` and `2 * s < d`, if
  `K`, `φ` and `ψ` have values in a normed real algebra, and if `ψ` is integrable and vanishes
  almost everywhere on the points `u` with `dist u y < d`, then
  `‖∫ u, ∫ v, K u v * φ v * ψ u‖ ≤ C * s ^ δ / d ^ (n + δ) * ‖φ‖₁ * ‖ψ‖₁`.
* `TauCeti.IsStandardKernel.norm_integral_integral_mul_mul_left_le`: the same bound for
  `∫ u, ∫ v, K v u * φ v * ψ u`, where `φ` is integrated against the first variable of `K`.

Since `∫ φ = 0`, the kernel `K u v` may be replaced by `K u v - K u y`, and the smoothness of `K`
gives the factor `s ^ δ`. If `ψ` lives at the scale `r ≥ s`, this is the gain `(s / r) ^ δ` in the
ratio of the scales, relative to `r ^ δ`, from which the almost-orthogonality estimates in the proof
of the `T(1)` theorem start.

If the supports are not far apart, only a part of the pairing is given by the kernel. For normalized
bumps `f` of order at least `1` and scale `r` and `g` at `y` of scale `s`, on a finite-dimensional
real normed space with an additive Haar measure:

* `TauCeti.IsStandardKernel.norm_integral_integral_sub_mul_sub_mul_mul_le`: let `χ` be `1` on
  `ball y (2 * s)`, with `‖1 - χ u‖ ≤ 1` for all `u`. Then the kernel `K u v - K y v`, tested
  against `(f v - f y) * (1 - χ v)` and `g u`, is at most a constant times `s ^ n * (s / r) ^ α`,
  where `0 ≤ α ≤ 1`, `α < δ` and `n` is the dimension.
* `TauCeti.exists_norm_apply_sub_mul_pairingOne_le`: let `B` be a bilinear form on Schwartz space
  with the off-diagonal kernel `K`, weakly bounded of order `N`. If `f` has order `max N 1` and `g`
  has order `N`, `s ≤ r` and `∫ g = 0`, then, for the same `α`, `B f g` differs from
  `f y * ⟨T1, g⟩` by at most a constant times `s ^ n * (s / r) ^ α`. Near `y`, `f - f y` is `s / r`
  times a normalized bump of scale `4 * s`, up to a constant, and weak boundedness applies.
* `TauCeti.exists_norm_apply_le_of_pairingOne_eq_zero`: if moreover `⟨T1, g⟩ = 0` and `f` is a bump
  at `x`, then `‖B f g‖` is at most a constant times
  `s ^ n * (s / r) ^ α * (r / (r + dist x y)) ^ (n + α)`.

## References

* G. David, J.-L. Journé, *A boundedness criterion for generalized Calderón–Zygmund operators*,
  Ann. of Math. 120 (1984), 371–397.
-/

public section

open MeasureTheory Metric
open scoped NNReal

namespace TauCeti.IsStandardKernel

variable {X 𝕜 E : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ ν : Measure X}
  [NormedRing 𝕜] {K : X → X → 𝕜} {n δ s : ℝ} {C : ℝ≥0} {y : X}

section SMul

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
  {u : X} {φ : X → E}

/-- **Decay against a function of integral zero.** Let `K` be a standard kernel with values in a
normed ring. Let `φ` have values in a real normed space on which the ring acts boundedly, be
integrable, vanish almost everywhere off `closedBall y s`, and have integral zero. Then, for
`2 * s < dist u y`, `‖∫ v, K u v • φ v‖ ≤ C * s ^ δ / dist u y ^ (n + δ) * ∫ v, ‖φ v‖`. -/
theorem norm_integral_smul_le_of_lt_dist (h : IsStandardKernel K n C δ) (hu : 2 * s < dist u y)
    (hφ : Integrable φ μ) (hsupp : ∀ᵐ v ∂μ, v ∉ closedBall y s → φ v = 0)
    (hmean : ∫ v, φ v ∂μ = 0) :
    ‖∫ v, K u v • φ v ∂μ‖ ≤ C * s ^ δ / dist u y ^ (n + δ) * ∫ v, ‖φ v‖ ∂μ := by
  have hle : ∀ᵐ v ∂μ, ‖K u v • φ v - K u y • φ v‖ ≤
      C * s ^ δ / dist u y ^ (n + δ) * ‖φ v‖ := by
    filter_upwards [hsupp] with v hv
    by_cases hvy : v ∈ closedBall y s
    · rw [mem_closedBall] at hvy
      have hδ := h.exponent_pos.le
      have hK := (h.norm_sub_le_mul_rpow (x := u) (y := v) (y' := y) (by linarith)).1
      rw [Real.rpow_neg dist_nonneg, ← mul_assoc, ← div_eq_mul_inv] at hK
      rw [← sub_smul]
      refine (norm_smul_le _ _).trans ?_
      gcongr
      exact hK.trans (by gcongr)
    · simp [hv hvy]
  rw [← integral_const_mul]
  -- A bounded additive action on a real normed space is automatically real linear.
  have := ContinuousConstSMul.smulCommClass_real 𝕜 E
  have := SMulCommClass.symm 𝕜 ℝ E
  have hzero : ∫ v, K u y • φ v ∂μ = 0 := by rw [hφ.integral_smul, hmean, smul_zero]
  rw [← integral_sub_eq_left_of_integral_eq_zero (fun v ↦ K u v • φ v) (hφ.fun_smul (K u y)) hzero]
  exact norm_integral_le_of_norm_le (hφ.norm.const_mul _) hle

/-- First-variable counterpart of `norm_integral_smul_le_of_lt_dist`: under the same hypotheses,
`‖∫ v, K v u • φ v‖ ≤ C * s ^ δ / dist u y ^ (n + δ) * ∫ v, ‖φ v‖`. -/
theorem norm_integral_smul_left_le_of_lt_dist (h : IsStandardKernel K n C δ)
    (hu : 2 * s < dist u y) (hφ : Integrable φ μ)
    (hsupp : ∀ᵐ v ∂μ, v ∉ closedBall y s → φ v = 0) (hmean : ∫ v, φ v ∂μ = 0) :
    ‖∫ v, K v u • φ v ∂μ‖ ≤ C * s ^ δ / dist u y ^ (n + δ) * ∫ v, ‖φ v‖ ∂μ :=
  h.swap.norm_integral_smul_le_of_lt_dist hu hφ hsupp hmean

end SMul

variable [NormedAlgebra ℝ 𝕜] {φ ψ : X → 𝕜} {d : ℝ}

/-- **Almost orthogonality of far pairs.** Let `K` be a standard kernel with values in a normed real
algebra, and let `0 ≤ n + δ` and `2 * s < d`. Let `φ` and `ψ` have values in the same algebra and be
integrable, let `φ` vanish almost everywhere off `closedBall y s` and have integral zero, and let
`ψ` vanish at almost every `u` with `dist u y < d`. Then `‖∫ u, ∫ v, K u v * φ v * ψ u‖` is at most
`C * s ^ δ / d ^ (n + δ) * (∫ v, ‖φ v‖) * ∫ u, ‖ψ u‖`. -/
theorem norm_integral_integral_mul_mul_le (h : IsStandardKernel K n C δ) (hn : 0 ≤ n + δ)
    (hsd : 2 * s < d) (hφ : Integrable φ μ) (hφs : ∀ᵐ v ∂μ, v ∉ closedBall y s → φ v = 0)
    (hmean : ∫ v, φ v ∂μ = 0) (hψ : Integrable ψ ν) (hψs : ∀ᵐ u ∂ν, dist u y < d → ψ u = 0) :
    ‖∫ u, ∫ v, K u v * φ v * ψ u ∂μ ∂ν‖ ≤
      C * s ^ δ / d ^ (n + δ) * (∫ v, ‖φ v‖ ∂μ) * ∫ u, ‖ψ u‖ ∂ν := by
  obtain hs | hs := lt_or_ge s 0
  · -- The ball `closedBall y s` is empty, so `φ` vanishes almost everywhere.
    have hφ0 : ∀ᵐ v ∂μ, φ v = 0 := hφs.mono fun v hv ↦ hv (by simp [closedBall_eq_empty.2 hs])
    have hK0 (u : X) : ∫ v, K u v * φ v * ψ u ∂μ = 0 :=
      integral_eq_zero_of_ae (hφ0.mono fun v hv ↦ by simp [hv])
    simp only [hK0, integral_zero, norm_zero]
    rw [integral_eq_zero_of_ae (hφ0.mono fun v hv ↦ by simp [hv]), mul_zero, zero_mul]
  have hd : 0 < d := by linarith
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hψ.norm.const_mul _) ?_
  filter_upwards [hψs] with u hu
  obtain hud | hud := lt_or_ge (dist u y) d
  · simp [hu hud]
  -- `v ↦ φ v * ψ u` is integrable, vanishes where `φ` does, and has integral zero.
  have hmean' : ∫ v, φ v * ψ u ∂μ = 0 := by
    rw [integral_mul_const_of_integrable hφ, hmean, zero_mul]
  have hle := h.norm_integral_smul_le_of_lt_dist (hsd.trans_le hud) (hφ.mul_const (ψ u))
    (hφs.mono fun v hv hvy ↦ by rw [hv hvy, zero_mul]) hmean'
  simp only [smul_eq_mul, ← mul_assoc] at hle
  have hnorm : ∫ v, ‖φ v * ψ u‖ ∂μ ≤ (∫ v, ‖φ v‖ ∂μ) * ‖ψ u‖ := by
    rw [← integral_mul_const]
    exact integral_mono (hφ.mul_const _).norm (hφ.norm.mul_const _) fun v ↦ norm_mul_le _ _
  calc ‖∫ v, K u v * φ v * ψ u ∂μ‖
      ≤ C * s ^ δ / dist u y ^ (n + δ) * ∫ v, ‖φ v * ψ u‖ ∂μ := hle
    _ ≤ C * s ^ δ / d ^ (n + δ) * ((∫ v, ‖φ v‖ ∂μ) * ‖ψ u‖) := by gcongr
    _ = C * s ^ δ / d ^ (n + δ) * (∫ v, ‖φ v‖ ∂μ) * ‖ψ u‖ := (mul_assoc _ _ _).symm

/-- First-variable counterpart of `norm_integral_integral_mul_mul_le`: under the same hypotheses,
`‖∫ u, ∫ v, K v u * φ v * ψ u‖ ≤ C * s ^ δ / d ^ (n + δ) * (∫ v, ‖φ v‖) * ∫ u, ‖ψ u‖`. The function
`φ` of integral zero is integrated first, against the first variable of `K`. -/
theorem norm_integral_integral_mul_mul_left_le (h : IsStandardKernel K n C δ) (hn : 0 ≤ n + δ)
    (hsd : 2 * s < d) (hφ : Integrable φ μ) (hφs : ∀ᵐ v ∂μ, v ∉ closedBall y s → φ v = 0)
    (hmean : ∫ v, φ v ∂μ = 0) (hψ : Integrable ψ ν) (hψs : ∀ᵐ u ∂ν, dist u y < d → ψ u = 0) :
    ‖∫ u, ∫ v, K v u * φ v * ψ u ∂μ ∂ν‖ ≤
      C * s ^ δ / d ^ (n + δ) * (∫ v, ‖φ v‖ ∂μ) * ∫ u, ‖ψ u‖ ∂ν :=
  h.swap.norm_integral_integral_mul_mul_le hn hsd hφ hφs hmean hψ hψs

end TauCeti.IsStandardKernel

namespace TauCeti

open SchwartzMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {f g : 𝓢(V, ℂ)} {N : ℕ} {x y : V} {r s : ℝ}

section Tail

variable [MeasurableSpace V] [BorelSpace V]

/-- **The kernel part of a pairing of two normalized bumps.** Let `K` be a standard kernel on an
`n`-dimensional real normed space, with growth exponent `n` and smoothness exponent `δ`, and let
`0 ≤ α ≤ 1` and `α < δ`. Let `f` be a normalized bump of order at least `1` of scale `r`, let `g` be
one of any order at `y` of scale `s`, and let `χ` be `1` on `ball y (2 * s)` with `‖1 - χ u‖ ≤ 1`
for all `u`. Then, for an additive Haar measure, the kernel `K u v - K y v`, tested against
`(f v - f y) * (1 - χ v)` and `g u`, is at most a constant times `s ^ n * (s / r) ^ α`. -/
theorem IsStandardKernel.norm_integral_integral_sub_mul_sub_mul_mul_le {K : V → V → ℂ}
    {μ : Measure V} [μ.IsAddHaarMeasure] {C : ℝ≥0} {α δ : ℝ} {M : ℕ} {χ : V → ℂ}
    (hK : IsStandardKernel K (Module.finrank ℝ V) C δ) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hα : α < δ)
    (hf : IsNormalizedBump f M x r) (hM : 1 ≤ M) (hg : IsNormalizedBump g N y s)
    (hχ : ∀ u ∈ ball y (2 * s), χ u = 1) (hχ₁ : ∀ u, ‖1 - χ u‖ ≤ 1) :
    ‖∫ u, ∫ v, (K u v - K y v) * ((f v - f y) * (1 - χ v)) * g u ∂μ ∂μ‖ ≤
      2 * μ.real (ball (0 : V) 1) ^ 2 * (2 ^ (Module.finrank ℝ V : ℝ) / (2 ^ (δ - α) - 1)) * C *
        s ^ Module.finrank ℝ V * (s / r) ^ α := by
  have hs := hg.radius_pos
  have hr := hf.radius_pos
  have hc : (0 : ℝ) ≤ 2 ^ (δ - α) - 1 :=
    sub_nonneg.2 (Real.one_le_rpow one_le_two (sub_nonneg.2 hα.le))
  obtain ⟨A, hA⟩ : ∃ A : ℝ≥0, (A : ℝ) = 2 / r ^ α := ⟨⟨_, by positivity⟩, rfl⟩
  -- The Hölder bound for `f`.
  have hw (v : V) : ‖(f v - f y) * (1 - χ v)‖ ≤ A * dist v y ^ α := by
    refine (norm_mul_le_of_le (hf.norm_sub_le_rpow hM hα₀ hα₁ v y) (hχ₁ v)).trans_eq ?_
    rw [Real.div_rpow dist_nonneg hr.le, hA]
    ring
  refine (hK.norm_integral_integral_sub_mul_mul_le hα₀ hα
    (A := (μ (ball (0 : V) 1)).toNNReal) (fun ρ hρ ↦ ?_) (.of_forall hw)
    (.of_forall fun u hu ↦ by rw [hχ u hu, sub_self, mul_zero]) g.integrable
    (.of_forall fun u hu ↦ image_eq_zero_of_notMem_tsupport fun h ↦
      hu (hg.tsupport_subset h))).trans ?_
  · refine (μ.addHaar_closedBall_le_mul_rpow y ρ).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_pos hρ, NNReal.coe_natCast]
  · refine (mul_le_mul_of_nonneg_left (hg.integral_norm_le μ) (by positivity)).trans_eq ?_
    rw [ENNReal.coe_toNNReal_eq_toReal, ← measureReal_def, hA, Real.div_rpow hs.le hr.le]
    ring

end Tail

section NearPairs

variable {B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ} {θ : 𝓢(V, ℂ)}

/-- The local part of a near pair. Let `f` be a normalized bump of order `max N 1` at `x` of scale
`r`, let `g` be one of order `N` at `y` of scale `s ≤ r`, and let `C₀⁻¹ • χ`, `C₀ > 0`, be one of
order `N` at `y` of scale `4 * s`. For `θ = (f - f y) * χ`, weak boundedness of order `N` bounds
`B θ g` by a constant times `s ^ n * (s / r)`. -/
private theorem HasWeakBoundedness.norm_apply_le_of_eq_sub_mul {C C₀ : ℝ} {χ : 𝓢(V, ℂ)}
    (hW : HasWeakBoundedness B N C) (hf : IsNormalizedBump f (max N 1) x r)
    (hg : IsNormalizedBump g N y s) (hsr : s ≤ r) (hC₀ : 0 < C₀)
    (hχ : IsNormalizedBump (C₀⁻¹ • χ) N y (4 * s)) (hθ : ∀ u, θ u = (f u - f y) * χ u) :
    ‖B θ g‖ ≤ C₀ * 2 ^ N * 4 ^ max N 1 * 4 ^ N * 4 ^ Module.finrank ℝ V * C *
      s ^ Module.finrank ℝ V * (s / r) := by
  have hs := hg.radius_pos
  have hr := hf.radius_pos
  -- At the scale `4 * r ≥ 4 * s` the derivatives of `f` have the constant `4 ^ max N 1`.
  have hA : ∀ i ≠ 0, i ≤ max N 1 → ∀ u ∈ ball y (4 * s),
      ‖iteratedFDeriv ℝ i f u‖ ≤ 4 ^ max N 1 * (4 * r) ^ (-(i : ℤ)) := fun i _ hi u _ ↦ by
    calc _ ≤ r ^ (-(i : ℤ)) := hf.norm_iteratedFDeriv_le i hi u
      _ = 4 ^ i * (4 * r) ^ (-(i : ℤ)) := by
          simp only [zpow_neg, zpow_natCast, mul_pow]; field_simp
      _ ≤ _ := by gcongr; norm_num
  have hθ' := hχ.inv_smul_of_eq_sub_mul (θ := C₀⁻¹ • θ) (r := 4 * r) (by linarith)
    f.differentiable.differentiableOn hA fun u ↦ by
      simp only [smul_apply, hθ, Complex.real_smul]; ring
  rw [smul_smul, ← mul_inv] at hθ'
  have hg' := hg.inv_smul_of_le (R' := 4 * s) (by linarith)
  refine (hW.norm_le_of_inv_smul (by positivity) (by positivity) hθ' hg').trans_eq ?_
  rw [mul_div_mul_left _ _ (four_ne_zero' ℝ), mul_div_cancel_right₀ _ hs.ne', mul_pow]
  ring

variable [MeasurableSpace V] [BorelSpace V]

/-- **Almost orthogonality of near pairs.** Let `μ` be an additive Haar measure, `0 ≤ α ≤ 1` and
`α < δ`. Let `B` have the off-diagonal kernel `K`, a standard kernel with constant `C_K` and
exponent `δ`, and let `B` be weakly bounded of order `N` with constant `C_W`. Let `f` be a
normalized bump of order `max N 1` at `x` of scale `r`, and `g` one of order `N` at `y` of scale
`s ≤ r` with `∫ g = 0`. Then `B f g` differs from `f y * ⟨T1, g⟩` by at most
`D * (C_K + C_W) * s ^ n * (s / r) ^ α`, where `n` is the dimension and `D` depends only on `V`,
`μ`, `N`, `α` and `δ`. The pairing `⟨T1, g⟩` is `TauCeti.pairingOne` with the centre `y` and any
cutoff `η` that has compact support and is `1` on `ball y (2 * s)`. -/
theorem exists_norm_apply_sub_mul_pairingOne_le {α δ : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hα : α < δ) (μ : Measure V) [μ.IsAddHaarMeasure] (N : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ} {K : V → V → ℂ} {C_K : ℝ≥0} {C_W : ℝ}
      {f g η : 𝓢(V, ℂ)} {x y : V} {r s : ℝ}, HasOffDiagKernel B K μ →
      IsStandardKernel K (Module.finrank ℝ V) C_K δ → HasWeakBoundedness B N C_W →
      IsNormalizedBump f (max N 1) x r → IsNormalizedBump g N y s → s ≤ r → ∫ u, g u ∂μ = 0 →
      HasCompactSupport η → (∀ u ∈ ball y (2 * s), η u = 1) →
      ‖B f g - f y * pairingOne B K μ y η g‖ ≤
        D * (C_K + C_W) * s ^ Module.finrank ℝ V * (s / r) ^ α := by
  let φ : ContDiffBump (0 : V) := ⟨2, 3, by norm_num, by norm_num⟩
  obtain ⟨C₀, hC₀, hφ⟩ := φ.exists_isNormalizedBump_inv_smul_cutoffAt N (l := 4)
    (show (3 : ℝ) < 4 by norm_num)
  set n := Module.finrank ℝ V
  set D₁ : ℝ := C₀ * 2 ^ N * 4 ^ max N 1 * 4 ^ N * 4 ^ n
  set D₂ : ℝ := 2 * μ.real (ball (0 : V) 1) ^ 2 * (2 ^ (n : ℝ) / (2 ^ (δ - α) - 1))
  have hD₂ : 0 ≤ D₂ := mul_nonneg (by positivity) (div_nonneg (by positivity)
    (sub_nonneg.2 (Real.one_le_rpow one_le_two (sub_nonneg.2 hα.le))))
  refine ⟨D₁ + D₂, by positivity,
    fun {B K C_K C_W f g η x y r s} hB hK hW hf hg hsr hg0 hηc hη ↦ ?_⟩
  have hs := hg.radius_pos
  have hr := hf.radius_pos
  have hμ (z : V) (ρ : ℝ) (hρ : 0 < ρ) :
      μ (closedBall z ρ) ≤ (μ (ball (0 : V) 1)).toNNReal * ENNReal.ofReal (ρ ^ (n : ℝ)) := by
    refine (μ.addHaar_closedBall_le_mul_rpow z ρ).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_pos hρ, NNReal.coe_natCast]
  set χ : 𝓢(V, ℂ) := φ.cutoffAt y hs.ne'
  have hχ : ∀ u ∈ ball y (2 * s), χ u = 1 := fun u hu ↦
    φ.cutoffAt_eq_one_of_mem_closedBall hs (by rw [mul_comm]; exact ball_subset_closedBall hu)
  let θ : 𝓢(V, ℂ) := smulLeftCLM ℂ f χ - f y • χ
  have hθ (u : V) : θ u = (f u - f y) * χ u := by
    simp only [θ, sub_apply, smul_apply, smulLeftCLM_apply_apply f.hasTemperateGrowth, smul_eq_mul]
    ring
  have hloc := hW.norm_apply_le_of_eq_sub_mul hf hg hsr hC₀ (hφ y hs) hθ
  have htail := hK.norm_integral_integral_sub_mul_sub_mul_mul_le (μ := μ) hα₀ hα₁ hα hf
    (le_max_right _ _) hg hχ (φ.norm_one_sub_cutoffAt_le_one y hs.ne')
  rw [hB.pairingOne_eq_pairingOne hK hμ hηc hη hg.tsupport_subset
      (φ.hasCompactSupport_cutoffAt y hs.ne') hχ hg.tsupport_subset hg0,
    hB.apply_eq_add_mul_pairingOne_add_integral hK (hμ y) hf.hasCompactSupport hχ
      hg.tsupport_subset hg0 hθ, add_right_comm, add_sub_cancel_right]
  have hsα : s / r ≤ (s / r) ^ α := by
    simpa using Real.rpow_le_rpow_of_exponent_ge' (by positivity) ((div_le_one hr).2 hsr) hα₀ hα₁
  have hW0 := hW.nonneg
  calc _ ≤ D₁ * C_W * s ^ n * (s / r) ^ α + D₂ * C_K * s ^ n * (s / r) ^ α :=
        norm_add_le_of_le (hloc.trans (by gcongr)) htail
    _ = (D₁ * C_W + D₂ * C_K) * s ^ n * (s / r) ^ α := by ring
    _ ≤ _ := by
        gcongr
        have h₁ : 0 ≤ D₁ * C_K := by positivity
        have h₂ : 0 ≤ D₂ * C_W := by positivity
        linarith

/-- The far case of `exists_norm_apply_le_of_pairingOne_eq_zero`: `4 * r ≤ dist x y`. Here neither
weak boundedness nor `T1` is used. -/
private theorem HasOffDiagKernel.norm_apply_le_of_four_mul_le_dist {K : V → V → ℂ} {μ : Measure V}
    [μ.IsAddHaarMeasure] {C : ℝ≥0} {α δ : ℝ} {M : ℕ} (hα₀ : 0 ≤ α) (hα : α ≤ δ)
    (hB : HasOffDiagKernel B K μ) (hK : IsStandardKernel K (Module.finrank ℝ V) C δ)
    (hf : IsNormalizedBump f M x r) (hg : IsNormalizedBump g N y s) (hsr : s ≤ r)
    (hg0 : ∫ u, g u ∂μ = 0) (hxy : 4 * r ≤ dist x y) :
    ‖B f g‖ ≤ μ.real (ball (0 : V) 1) ^ 2 * 5 ^ (Module.finrank ℝ V + α) * C *
      s ^ Module.finrank ℝ V * (s / r) ^ α * (r / (r + dist x y)) ^ (Module.finrank ℝ V + α) := by
  have hs := hg.radius_pos
  have hr := hf.radius_pos
  set n := Module.finrank ℝ V
  set A := μ.real (ball (0 : V) 1)
  set d := dist x y - r
  have hrd : r ≤ d := by linarith
  have hd : 0 < d := hr.trans_le hrd
  -- Where `f` does not vanish, the distance to `y` is at least `d`.
  have hf0 (u : V) (hu : dist u y < d) : f u = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ by
    linarith [mem_ball.1 (hf.tsupport_subset h), dist_triangle_left x y u]
  have hg0' (u : V) (hu : u ∉ closedBall y s) : g u = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ hu (ball_subset_closedBall (hg.tsupport_subset h))
  have hdisj : Disjoint (tsupport g) (tsupport f) :=
    ((ball_disjoint_ball (by rw [dist_comm]; linarith)).mono hg.tsupport_subset hf.tsupport_subset)
  have hle := hK.norm_integral_integral_mul_mul_left_le (μ := μ) (ν := μ) (φ := g) (ψ := f)
    (by linarith [hK.exponent_pos, n.cast_nonneg (α := ℝ)]) (by linarith : 2 * s < d) g.integrable
    (.of_forall hg0') hg0 f.integrable (.of_forall hf0)
  rw [← (hB.flip hK.continuousOn_uncurry).eq_integral g f hg.hasCompactSupport hf.hasCompactSupport
    hdisj, LinearMap.flip_apply] at hle
  refine hle.trans ?_
  -- The powers of the scales.
  have hsd : (s / d) ^ δ ≤ (s / d) ^ α :=
    Real.rpow_le_rpow_of_exponent_ge (by positivity) ((div_le_one hd).2 (hsr.trans hrd)) hα
  have hrd' : r / d ≤ 5 * (r / (r + dist x y)) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hd (by positivity)]
    nlinarith
  calc C * s ^ δ / d ^ (n + δ) * (∫ v, ‖g v‖ ∂μ) * ∫ u, ‖f u‖ ∂μ
      ≤ C * s ^ δ / d ^ (n + δ) * (A * s ^ n) * (A * r ^ n) := by
        gcongr
        exacts [hg.integral_norm_le μ, hf.integral_norm_le μ]
    _ = A ^ 2 * C * s ^ n * (s / d) ^ δ * (r / d) ^ n := by
        rw [Real.rpow_add hd, Real.rpow_natCast, Real.div_rpow hs.le hd.le, div_pow]
        field_simp
    _ ≤ A ^ 2 * C * s ^ n * (s / d) ^ α * (r / d) ^ n := by gcongr
    _ = A ^ 2 * C * s ^ n * (s / r) ^ α * (r / d) ^ (n + α) := by
        have : 0 < r ^ α := by positivity
        rw [Real.rpow_add (by positivity), Real.rpow_natCast, Real.div_rpow hs.le hd.le,
          Real.div_rpow hs.le hr.le, Real.div_rpow hr.le hd.le]
        field_simp
    _ ≤ A ^ 2 * C * s ^ n * (s / r) ^ α * (5 * (r / (r + dist x y))) ^ (n + α) := by gcongr
    _ = _ := by rw [Real.mul_rpow (by norm_num) (by positivity)]; ring

/-- **Almost orthogonality of all pairs, the finer function of integral zero.** Let `μ` be an
additive Haar measure, `0 ≤ α ≤ 1` and `α < δ`. Let `B` have the off-diagonal kernel `K`, a standard
kernel with constant `C_K` and exponent `δ`, and let `B` be weakly bounded of order `N` with
constant `C_W`. Let `f` be a normalized bump of order `max N 1` at `x` of scale `r`, and `g` one of
order `N` at `y` of scale `s ≤ r` with `∫ g = 0`. Suppose that `⟨T1, g⟩ = 0`, computed with the
centre `y` and a compactly supported cutoff `η` that is `1` on `ball y (2 * s)`. Then `‖B f g‖` is
at most
`D * (C_K + C_W) * s ^ n * (s / r) ^ α * (r / (r + dist x y)) ^ (n + α)`, where `n` is the dimension
and `D` depends only on `V`, `μ`, `N`, `α` and `δ`. -/
theorem exists_norm_apply_le_of_pairingOne_eq_zero {α δ : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hα : α < δ) (μ : Measure V) [μ.IsAddHaarMeasure] (N : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ} {K : V → V → ℂ} {C_K : ℝ≥0} {C_W : ℝ}
      {f g η : 𝓢(V, ℂ)} {x y : V} {r s : ℝ}, HasOffDiagKernel B K μ →
      IsStandardKernel K (Module.finrank ℝ V) C_K δ → HasWeakBoundedness B N C_W →
      IsNormalizedBump f (max N 1) x r → IsNormalizedBump g N y s → s ≤ r → ∫ u, g u ∂μ = 0 →
      HasCompactSupport η → (∀ u ∈ ball y (2 * s), η u = 1) → pairingOne B K μ y η g = 0 →
      ‖B f g‖ ≤ D * (C_K + C_W) * s ^ Module.finrank ℝ V * (s / r) ^ α *
        (r / (r + dist x y)) ^ (Module.finrank ℝ V + α) := by
  obtain ⟨D, hD, h⟩ := exists_norm_apply_sub_mul_pairingOne_le hα₀ hα₁ hα μ N
  set n := Module.finrank ℝ V
  set A := μ.real (ball (0 : V) 1)
  refine ⟨(D + A ^ 2) * 5 ^ (n + α), by positivity,
    fun {B K C_K C_W f g η x y r s} hB hK hW hf hg hsr hg0 hηc hη hT ↦ ?_⟩
  have hs := hg.radius_pos
  have hr := hf.radius_pos
  have hW0 := hW.nonneg
  obtain hxy | hxy := le_total (4 * r) (dist x y)
  · refine (hB.norm_apply_le_of_four_mul_le_dist hα₀ hα.le hK hf hg hsr hg0 hxy).trans ?_
    gcongr ?_ * _ * _ * _
    have h₁ : 0 ≤ D * 5 ^ (n + α) * (C_K + C_W) := by positivity
    have h₂ : 0 ≤ A ^ 2 * 5 ^ (n + α) * C_W := by positivity
    linarith
  · have hle := h hB hK hW hf hg hsr hg0 hηc hη
    rw [hT, mul_zero, sub_zero] at hle
    have h5 : 1 ≤ 5 * (r / (r + dist x y)) := by
      rw [← mul_div_assoc, one_le_div (by positivity)]; linarith
    have h1 : 1 ≤ 5 ^ (n + α) * (r / (r + dist x y)) ^ (n + α) := by
      rw [← Real.mul_rpow (by norm_num) (by positivity)]
      exact Real.one_le_rpow h5 (by positivity)
    calc _ ≤ D * (C_K + C_W) * s ^ n * (s / r) ^ α * 1 := by rwa [mul_one]
      _ ≤ (D + A ^ 2) * (C_K + C_W) * s ^ n * (s / r) ^ α *
          (5 ^ (n + α) * (r / (r + dist x y)) ^ (n + α)) := by
          gcongr
          exact le_add_of_nonneg_right (by positivity)
      _ = _ := by ring

end NearPairs

end TauCeti
