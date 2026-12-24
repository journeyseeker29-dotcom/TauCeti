/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.CalderonZygmund.T1.Basic
public import Mathlib.Analysis.Fourier.Convolution
import TauCeti.Analysis.Distribution.TemperedDistribution.Regularization
import TauCeti.Analysis.Fourier.LittlewoodPaley.MeanZero
import TauCeti.MeasureTheory.Integral.CalderonZygmund.T1.AlmostOrthogonality
import TauCeti.MeasureTheory.Integral.CalderonZygmund.T1.Bump

/-!
# The truncated `T(1)` theorem

Let `B` be a separately continuous bilinear form on Schwartz functions that satisfies the hypotheses
of the `T(1)` theorem, with `T1 = 0` and `T*1 = 0`. For `θ` and `ψ` of integral zero, `θ` a
normalized bump, and `g_j x = 2 ^ (j n) g (2 ^ j x)`, `n` the dimension, this file bounds `B` on
finite sums over the scales, uniformly in the finite sets `s` and `t` of integers:

`‖B (∑ j ∈ s, θ_j ⋆ (ψ_j ⋆ f)) (∑ k ∈ t, θ_k ⋆ (ψ_k ⋆ g))‖ ≤ D (C_K + C_W) ‖f‖₂ ‖g‖₂`

(`TauCeti.exists_norm_apply_sum_sum_convolution_le`). By a reproducing formula such sums approximate
`f` and `g`.

By continuity, `B (θ_j ⋆ F) (θ_k ⋆ G)` is the integral of
`F x * G y * B (θ_j (· - x)) (θ_k (· - y))`. So the bound follows from almost orthogonality at all pairs of scales
(`TauCeti.exists_tsum_tsum_lintegral_lintegral_mul_norm_apply_mul_le`) and the square function bound
for `ψ` (`SchwartzMap.exists_tsum_eLpNorm_convolution_dilate_two_zpow_sq_le`).

## References

* G. David and J.-L. Journé, *A boundedness criterion for generalized Calderón–Zygmund
  operators*, Ann. of Math. 120 (1984), 371–397.
-/

public section

open ContinuousLinearMap MeasureTheory Metric Module SchwartzMap
open scoped ENNReal NNReal

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ}

/-- If `‖B (a j) (b k)‖ ≤ I j k` for all `j` and `k`, the value of `B` at two finite sums of the
`a j` and the `b k` is at most `∑' j, ∑' k, I j k`. -/
private theorem enorm_apply_sum_sum_le {a b : ℤ → 𝓢(V, ℂ)} {I : ℤ → ℤ → ℝ≥0∞}
    (h : ∀ j k, ‖B (a j) (b k)‖ₑ ≤ I j k) (s t : Finset ℤ) :
    ‖B (∑ j ∈ s, a j) (∑ k ∈ t, b k)‖ₑ ≤ ∑' j, ∑' k, I j k := by
  rw [map_sum, LinearMap.sum_apply]
  refine (eNorm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ ?_).trans (ENNReal.sum_le_tsum s))
  rw [map_sum]
  exact (eNorm_sum_le _ _).trans
    ((Finset.sum_le_sum fun k _ ↦ h j k).trans (ENNReal.sum_le_tsum t))

/-- If `∑ j, a j ^ 2 ≤ C * x ^ 2`, the `ℓ²` norm of `a` is at most `√C * x`. -/
private theorem eLpNorm_two_count_le {a : ℤ → ℝ≥0∞} {C : ℝ≥0} {x : ℝ≥0∞}
    (h : ∑' j, a j ^ 2 ≤ C * x ^ 2) : eLpNorm a 2 Measure.count ≤ NNReal.sqrt C * x := by
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
  rw [mul_pow, ← ENNReal.coe_pow, NNReal.sq_sqrt, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero
    ENNReal.ofNat_ne_top (measurable_of_countable a).aestronglyMeasurable, lintegral_count,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  simpa using h

/-- **The truncated `T(1)` theorem.** Let `V` be a real inner product space of dimension `n`, and
let `ψ` be a Schwartz function with `∫ ψ = 0`. There is `D`, depending on `V`, `δ`, `N` and `ψ`,
with the following property. Let the bilinear form `B` be continuous in each variable, have the off-diagonal
kernel `K`, a standard kernel with constant `C_K` and exponent `δ`, and be weakly bounded of order
`N` with constant `C_W`. Suppose that `⟨T1, g⟩ = 0` and `⟨T*1, g⟩ = 0` for all `g` of integral zero
with compact support. Let `θ` be a normalized bump of order `max N 1` at `0` of scale `1`, with
`∫ θ = 0`. Then, with `g_j x = |(2 ^ j) ^ n| g (2 ^ j x)`, the value of `B` at
`∑ j ∈ s, θ_j ⋆ (ψ_j ⋆ f)` and `∑ k ∈ t, θ_k ⋆ (ψ_k ⋆ g)` is at most `D (C_K + C_W) ‖f‖₂ ‖g‖₂`, for
all finite `s` and `t`. -/
theorem exists_norm_apply_sum_sum_convolution_le (δ : ℝ) (N : ℕ) {ψ : 𝓢(V, ℂ)}
    (hψ : ∫ x, ψ x = 0) :
    ∃ D : ℝ≥0, ∀ {B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ} {K : V → V → ℂ} {C_K : ℝ≥0} {C_W : ℝ}
      {θ : 𝓢(V, ℂ)}, (∀ g, Continuous fun f ↦ B f g) → (∀ f, Continuous (B f)) →
      HasOffDiagKernel B K volume → IsStandardKernel K (finrank ℝ V) C_K δ →
      HasWeakBoundedness B N C_W →
      (∀ {x r} {η g : 𝓢(V, ℂ)}, HasCompactSupport η → (∀ u ∈ ball x (2 * r), η u = 1) →
        tsupport g ⊆ ball x r → ∫ u, g u = 0 → pairingOne B K volume x η g = 0) →
      (∀ {x r} {η g : 𝓢(V, ℂ)}, HasCompactSupport η → (∀ u ∈ ball x (2 * r), η u = 1) →
        tsupport g ⊆ ball x r → ∫ u, g u = 0 →
          pairingOne B.flip (fun u v ↦ K v u) volume x η g = 0) →
      IsNormalizedBump θ (max N 1) 0 1 → ∫ x, θ x = 0 → ∀ (s t : Finset ℤ) (f g : 𝓢(V, ℂ)),
      letI P (j : ℤ) (h : 𝓢(V, ℂ)) : 𝓢(V, ℂ) := convolution (lsmul ℂ ℂ)
        (|((2 : ℝ) ^ j) ^ finrank ℝ V| • θ.dilate (zpow_ne_zero j two_ne_zero))
        (convolution (lsmul ℂ ℂ)
          (|((2 : ℝ) ^ j) ^ finrank ℝ V| • ψ.dilate (zpow_ne_zero j two_ne_zero)) h)
      ‖B (∑ j ∈ s, P j f) (∑ k ∈ t, P k g)‖ ≤
        D * (C_K + C_W) * (eLpNorm f 2).toReal * (eLpNorm g 2).toReal := by
  obtain ⟨D, hD, hsum⟩ :=
    exists_tsum_tsum_lintegral_lintegral_mul_norm_apply_mul_le δ (volume : Measure V) N
  obtain ⟨C, hC⟩ := ψ.exists_tsum_eLpNorm_convolution_dilate_two_zpow_sq_le (F := ℂ) hψ
  refine ⟨⟨D, hD.le⟩ * C, fun {B K C_K C_W θ} hc₁ hc₂ hB hK hW hT hT' hθ hθ0 s t f g ↦ ?_⟩
  set n := finrank ℝ V
  have h2 (j : ℤ) : (0 : ℝ) < 2 ^ j := by positivity
  -- The bumps `τ j x` of scale `2 ^ (-j)` at `x` and the cutoffs `η j x`.
  set τ : ℤ → V → 𝓢(V, ℂ) := fun j x ↦ (θ.dilate (h2 j).ne').compSubConstCLM ℂ x with hτdef
  have hτ (j : ℤ) (x : V) : IsNormalizedBump (τ j x) (max N 1) x (2 ^ (-j)) := by
    simpa [zpow_neg] using hθ.compSubConstCLM_dilate (h2 j) x
  have hτ0 (j : ℤ) (x : V) : ∫ u, τ j x u = 0 := by
    simp only [τ, compSubConstCLM_apply, dilate_apply]
    rw [integral_sub_right_eq_self (fun u ↦ θ ((2 : ℝ) ^ j • u)) x, Measure.integral_comp_smul,
      hθ0, smul_zero]
  let b : ContDiffBump (0 : V) := ⟨2, 3, two_pos, by norm_num⟩
  set η : ℤ → V → 𝓢(V, ℂ) := fun j x ↦ b.cutoffAt x (h2 (-j)).ne'
  have hηc (j : ℤ) (x : V) : HasCompactSupport (η j x) := b.hasCompactSupport_cutoffAt x _
  have hη (j : ℤ) (x : V) : ∀ u ∈ ball x (2 * 2 ^ (-j)), η j x u = 1 := fun u hu ↦
    b.cutoffAt_eq_one_of_mem_closedBall (h2 (-j))
      (by rw [mul_comm]; exact ball_subset_closedBall hu)
  set ψ' : ℤ → 𝓢(V, ℂ) → 𝓢(V, ℂ) := fun j h ↦ convolution (lsmul ℂ ℂ)
    (|((2 : ℝ) ^ j) ^ n| • ψ.dilate (zpow_ne_zero j two_ne_zero)) h
  -- The square functions of `f` and `g`.
  have hsq (h : 𝓢(V, ℂ)) : eLpNorm (fun j ↦ eLpNorm (fun x ↦ ‖ψ' j h x‖ₑ) 2 volume) 2
      Measure.count ≤ NNReal.sqrt C * eLpNorm h 2 := by
    refine eLpNorm_two_count_le (le_of_eq_of_le ?_ (hC (h.memLp 2 two_ne_zero)))
    refine tsum_congr fun j ↦ ?_
    rw [eLpNorm_eNorm _ (ψ' j h).continuous.aestronglyMeasurable, funext (convolution_apply _ _ h)]
  have hτs (j : ℤ) (x : V) : (|((2 : ℝ) ^ j) ^ n| • θ.dilate (zpow_ne_zero j two_ne_zero) :
      𝓢(V, ℂ)).compSubConstCLM ℂ x = ((2 : ℝ) ^ j) ^ n • τ j x := by
    rw [abs_of_nonneg (by positivity)]
    ext u; simp [τ]
  have key (j k : ℤ) := TemperedDistribution.enorm_apply_convolution_convolution_le hc₁ hc₂
    (|((2 : ℝ) ^ j) ^ n| • θ.dilate (zpow_ne_zero j two_ne_zero))
    (|((2 : ℝ) ^ k) ^ n| • θ.dilate (zpow_ne_zero k two_ne_zero)) (ψ' j f) (ψ' k g)
  have hval (j k : ℤ) (x y : V) : ‖B (((2 : ℝ) ^ j) ^ n • τ j x) (((2 : ℝ) ^ k) ^ n • τ k y)‖ₑ =
      ENNReal.ofReal ((2 ^ j) ^ n * (2 ^ k) ^ n * ‖B (τ j x) (τ k y)‖) := by
    rw [LinearMap.map_smul_of_tower, LinearMap.smul_apply, LinearMap.map_smul_of_tower, smul_smul,
      ← ofReal_norm, norm_smul, Real.norm_of_nonneg (by positivity)]
  simp only [hτs, hval] at key
  have hle := hsum (p := 2) (q := 2) hB hK hW hτ hτ hτ0 hτ0 hηc hη
    (fun j x ↦ hT (hηc j x) (hη j x) (hτ j x).tsupport_subset (hτ0 j x))
    (fun j x ↦ hT' (hηc j x) (hη j x) (hτ j x).tsupport_subset (hτ0 j x))
    (fun j x ↦ ‖ψ' j f x‖ₑ) fun k y ↦ ‖ψ' k g y‖ₑ
  have hfin := (enorm_apply_sum_sum_le key s t).trans
    (hle.trans (mul_le_mul' (mul_le_mul' le_rfl (hsq f)) (hsq g)))
  have hf := (f.memLp 2 two_ne_zero (μ := volume)).eLpNorm_ne_top
  have hg := (g.memLp 2 two_ne_zero (μ := volume)).eLpNorm_ne_top
  have hW0 := hW.nonneg
  have hres := ENNReal.toReal_mono (by finiteness) hfin
  rw [toReal_eNorm] at hres
  refine hres.trans_eq ?_
  simp only [ENNReal.toReal_mul, ENNReal.coe_toReal]
  rw [ENNReal.toReal_ofReal (by positivity)]
  have hC2 : (NNReal.sqrt C : ℝ) * NNReal.sqrt C = C := by exact_mod_cast NNReal.mul_self_sqrt C
  push_cast
  linear_combination D * (C_K + C_W) * (eLpNorm f 2).toReal * (eLpNorm g 2).toReal * hC2

end TauCeti
