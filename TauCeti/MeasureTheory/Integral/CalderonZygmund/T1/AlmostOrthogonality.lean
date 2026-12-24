/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.SchwartzSpace.Dilation
public import TauCeti.MeasureTheory.Integral.CalderonZygmund.StandardKernel
public import TauCeti.MeasureTheory.Integral.CalderonZygmund.T1.Basic
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.MeasureTheory.Integral.Bochner.MeanZero
import TauCeti.MeasureTheory.Integral.Dilation
import TauCeti.Topology.Instances.RealVectorSpace

/-!
# Almost orthogonality for standard kernels: far pairs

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

If `K` is the off-diagonal kernel (`TauCeti.HasOffDiagKernel`) of a complex bilinear form `B` on
Schwartz functions, and `f` and `g` are supported in balls about `y` and `x`, of which one function
has integral zero, this bounds `B f g`. Let `0 ≤ n + δ`.

* `TauCeti.HasOffDiagKernel.norm_apply_le_of_add_le_dist`: if `∫ f = 0`, for balls of radii `a` and
  `b` with `2 * a < d` and `d + b ≤ dist x y`, the constant is `C * a ^ δ / d ^ (n + δ)`.
* `TauCeti.HasOffDiagKernel.norm_apply_le_of_add_le_dist_right`: the counterpart for `∫ g = 0`.
* `TauCeti.HasOffDiagKernel.norm_apply_le_of_four_mul_two_zpow_le_norm_sub`: decay in `|j - k|` and
  `‖x - y‖` for balls of radii `2 ^ (-k)` and `2 ^ (-j)`, if `4 * 2 ^ (-min j k) ≤ ‖x - y‖` and the
  function at the finer scale has integral zero.
* `TauCeti.HasOffDiagKernel.norm_apply_dilate_le`: the same for `L¹`-normalized dilates of Schwartz
  functions supported in `closedBall 0 1`, for instance of `TauCeti.dyadicWavelet`.

Since `∫ φ = 0`, the kernel `K u v` may be replaced by `K u v - K u y`, and the smoothness of `K`
gives the factor `s ^ δ`. If `ψ` lives at the scale `r ≥ s`, this is the gain `(s / r) ^ δ` in the
ratio of the scales, relative to `r ^ δ`, from which the almost-orthogonality estimates in the proof
of the `T(1)` theorem start.

## References

* G. David, J.-L. Journé, *A boundedness criterion for generalized Calderón–Zygmund operators*,
  Ann. of Math. 120 (1984), 371–397.
-/

public section

open MeasureTheory Metric Module SchwartzMap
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

namespace TauCeti.HasOffDiagKernel

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
  {μ : Measure V} {B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ} {K : V → V → ℂ} {n δ : ℝ} {C : ℝ≥0}
  {f g : 𝓢(V, ℂ)} {x y : V}

/-- **Far decay of a singular integral form.** Let the bilinear form `B` have the off-diagonal
kernel `K`, a standard kernel, let `μ` be finite on compact sets, and let `0 ≤ n + δ`. Let `f` and
`g` be Schwartz functions with topological supports in `closedBall y a` and `closedBall x b`, and
let `∫ f = 0`. If `2 * a < d` and `d + b ≤ dist x y`, then
`‖B f g‖ ≤ C * a ^ δ / d ^ (n + δ) * (∫ u, ‖f u‖) * ∫ u, ‖g u‖`. -/
theorem norm_apply_le_of_add_le_dist [ProperSpace V] [OpensMeasurableSpace V]
    [IsFiniteMeasureOnCompacts μ] {a b d : ℝ} (hB : HasOffDiagKernel B K μ)
    (hK : IsStandardKernel K n C δ) (hn : 0 ≤ n + δ) (hf : tsupport f ⊆ closedBall y a)
    (hg : tsupport g ⊆ closedBall x b) (hf0 : ∫ u, f u ∂μ = 0) (hd : 2 * a < d)
    (hxy : d + b ≤ dist x y) :
    ‖B f g‖ ≤ C * a ^ δ / d ^ (n + δ) * (∫ u, ‖f u‖ ∂μ) * ∫ u, ‖g u‖ ∂μ := by
  have hfc : HasCompactSupport f := (isCompact_closedBall ..).of_isClosed_subset isClosed_closure hf
  have hgc : HasCompactSupport g := (isCompact_closedBall ..).of_isClosed_subset isClosed_closure hg
  have hfi := f.continuous.integrable_of_hasCompactSupport (μ := μ) hfc
  have hgi := g.continuous.integrable_of_hasCompactSupport (μ := μ) hgc
  have hdisj : Disjoint (tsupport f) (tsupport g) := Set.disjoint_left.2 fun u huf hug ↦ by
    have hfu := mem_closedBall.1 (hf huf)
    have hgu := mem_closedBall.1 (hg hug)
    linarith [dist_triangle_left x y u, dist_nonneg.trans hfu]
  rw [hB.eq_integral f g hfc hgc hdisj]
  refine hK.norm_integral_integral_mul_mul_le hn hd hfi
    (.of_forall fun v hv ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hv (hf h)) hf0 hgi
    (.of_forall fun u hu ↦ image_eq_zero_of_notMem_tsupport fun h ↦ ?_)
  linarith [mem_closedBall.1 (hg h), dist_triangle_left x y u]

/-- Second-variable counterpart of `norm_apply_le_of_add_le_dist`: let `B`, `K`, `μ`, `n + δ` and
the supports of `f` and `g` be as there, and let `∫ g = 0`. If `2 * b < d` and `d + a ≤ dist x y`,
then
`‖B f g‖ ≤ C * b ^ δ / d ^ (n + δ) * (∫ u, ‖f u‖) * ∫ u, ‖g u‖`. -/
theorem norm_apply_le_of_add_le_dist_right [ProperSpace V] [OpensMeasurableSpace V]
    [IsFiniteMeasureOnCompacts μ] {a b d : ℝ} (hB : HasOffDiagKernel B K μ)
    (hK : IsStandardKernel K n C δ) (hn : 0 ≤ n + δ) (hf : tsupport f ⊆ closedBall y a)
    (hg : tsupport g ⊆ closedBall x b) (hg0 : ∫ u, g u ∂μ = 0) (hd : 2 * b < d)
    (hxy : d + a ≤ dist x y) :
    ‖B f g‖ ≤ C * b ^ δ / d ^ (n + δ) * (∫ u, ‖f u‖ ∂μ) * ∫ u, ‖g u‖ ∂μ := by
  rw [← LinearMap.flip_apply, mul_right_comm]
  exact (hB.flip hK.continuousOn_uncurry).norm_apply_le_of_add_le_dist hK.swap hn hg hf hg0 hd
    (by rwa [dist_comm])

/-- **Far decay at two dyadic scales.** Let the bilinear form `B` have the off-diagonal kernel `K`,
a standard kernel, let `μ` be finite on compact sets, and let `0 ≤ n + δ`. Let `f` and `g` be
Schwartz functions with topological supports in `closedBall y (2 ^ (-k))` and
`closedBall x (2 ^ (-j))`, of which the one at the finer scale (either one if `j = k`) has integral
zero. If `4 * r ≤ ‖x - y‖` for `r = 2 ^ (-min j k)`, then `‖B f g‖` is at most
`(5 / 3) ^ (n + δ) * C` times
`‖f‖₁ * ‖g‖₁ * (2 ^ (-δ)) ^ |j - k| * (r ^ δ / (r + ‖x - y‖) ^ (n + δ))`. -/
theorem norm_apply_le_of_four_mul_two_zpow_le_norm_sub [ProperSpace V] [OpensMeasurableSpace V]
    [IsFiniteMeasureOnCompacts μ] (hB : HasOffDiagKernel B K μ) (hK : IsStandardKernel K n C δ)
    (hn : 0 ≤ n + δ) {j k : ℤ} (hf : tsupport f ⊆ closedBall y (2 ^ (-k)))
    (hg : tsupport g ⊆ closedBall x (2 ^ (-j)))
    (hmean : j ≤ k ∧ ∫ u, f u ∂μ = 0 ∨ k ≤ j ∧ ∫ u, g u ∂μ = 0)
    (hxy : 4 * (2 : ℝ) ^ (-min j k) ≤ ‖x - y‖) :
    ‖B f g‖ ≤ (5 / 3 : ℝ) ^ (n + δ) * C * ((∫ u, ‖f u‖ ∂μ) * ∫ u, ‖g u‖ ∂μ) *
      ((2 : ℝ) ^ (-δ)) ^ (j - k).natAbs *
        (((2 : ℝ) ^ (-min j k)) ^ δ / ((2 : ℝ) ^ (-min j k) + ‖x - y‖) ^ (n + δ)) := by
  have hr : (0 : ℝ) < 2 ^ (-min j k) := by positivity
  have hle : ‖B f g‖ ≤ C * ((2 : ℝ) ^ (-max j k)) ^ δ / (3 / 4 * ‖x - y‖) ^ (n + δ) *
      (∫ u, ‖f u‖ ∂μ) * ∫ u, ‖g u‖ ∂μ := by
    have hsr : (2 : ℝ) ^ (-max j k) ≤ 2 ^ (-min j k) :=
      zpow_right_mono₀ one_le_two (neg_le_neg min_le_max)
    have hd : 3 / 4 * ‖x - y‖ + (2 : ℝ) ^ (-min j k) ≤ dist x y := by
      rw [dist_eq_norm]
      linarith
    obtain ⟨hjk, hf0⟩ | ⟨hkj, hg0⟩ := hmean
    · rw [← max_eq_right hjk] at hf
      rw [← min_eq_left hjk] at hg
      exact hB.norm_apply_le_of_add_le_dist hK hn hf hg hf0 (by linarith) hd
    · rw [← min_eq_right hkj] at hf
      rw [← max_eq_left hkj] at hg
      exact hB.norm_apply_le_of_add_le_dist_right hK hn hf hg hg0 (by linarith) hd
  have hpow (m : ℕ) : ((2 : ℝ) ^ (-(m : ℤ))) ^ δ = ((2 : ℝ) ^ (-δ)) ^ m := by
    rw [← Real.rpow_intCast_mul two_pos.le, ← Real.rpow_mul_natCast two_pos.le]
    congr 1
    push_cast
    ring
  have hs : ((2 : ℝ) ^ (-max j k)) ^ δ =
      ((2 : ℝ) ^ (-δ)) ^ (j - k).natAbs * ((2 : ℝ) ^ (-min j k)) ^ δ := by
    rw [show -max j k = -((j - k).natAbs : ℤ) + -min j k by omega, zpow_add₀ two_ne_zero,
      Real.mul_rpow (by positivity) (by positivity), hpow]
  rw [hs] at hle
  generalize (2 : ℝ) ^ (-min j k) = r at *
  have hinv : ((3 / 4 * ‖x - y‖) ^ (n + δ))⁻¹ ≤ (5 / 3) ^ (n + δ) / (r + ‖x - y‖) ^ (n + δ) := by
    have : 0 < ‖x - y‖ := by linarith
    rw [le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity)]
    gcongr
    linarith
  calc _ ≤ _ := hle
    _ = C * ((∫ u, ‖f u‖ ∂μ) * ∫ u, ‖g u‖ ∂μ) * ((2 : ℝ) ^ (-δ)) ^ (j - k).natAbs * r ^ δ *
        ((3 / 4 * ‖x - y‖) ^ (n + δ))⁻¹ := by ring
    _ ≤ C * ((∫ u, ‖f u‖ ∂μ) * ∫ u, ‖g u‖ ∂μ) * ((2 : ℝ) ^ (-δ)) ^ (j - k).natAbs * r ^ δ *
        ((5 / 3) ^ (n + δ) / (r + ‖x - y‖) ^ (n + δ)) := by gcongr
    _ = _ := by ring

/-- The `L¹`-normalized dilate `f u = t ^ dim V • φ (t • (u - y))`, for `t > 0`, of a function `φ`
with topological support in `closedBall 0 1` has topological support in `closedBall y t⁻¹`, and `f`
and `‖f ·‖` have the same integrals as `φ` and `‖φ ·‖` for an additive Haar measure. -/
private theorem tsupport_subset_and_integral_eq_of_eq_pow_finrank_smul [FiniteDimensional ℝ V]
    [BorelSpace V] [μ.IsAddHaarMeasure] {φ f : V → ℂ} (hφ : tsupport φ ⊆ closedBall 0 1) {t : ℝ}
    (ht : 0 < t) (hf : ∀ u, f u = t ^ finrank ℝ V • φ (t • (u - y))) :
    tsupport f ⊆ closedBall y t⁻¹ ∧ ∫ u, f u ∂μ = ∫ u, φ u ∂μ ∧
      ∫ u, ‖f u‖ ∂μ = ∫ u, ‖φ u‖ ∂μ := by
  obtain rfl : f = fun u ↦ t ^ finrank ℝ V • φ (t • (u - y)) := funext hf
  refine ⟨?_, ?_, ?_⟩
  · have h := tsupport_comp_inv_smul_sub_subset_closedBall hφ (inv_pos.2 ht) y
    rw [inv_inv, mul_one] at h
    exact (tsupport_smul_subset_right (fun _ ↦ t ^ finrank ℝ V) _).trans h
  · have h := μ.integral_pow_finrank_smul_comp_add_smul_sub (fun v ↦ φ (v - y)) y ht
    simp only [add_sub_cancel_left] at h
    exact h.trans (integral_sub_right_eq_self φ y)
  · have h := μ.integral_pow_finrank_smul_comp_add_smul_sub (fun v ↦ ‖φ (v - y)‖) y ht
    simp only [add_sub_cancel_left, smul_eq_mul] at h
    simp only [norm_smul, Real.norm_of_nonneg (pow_nonneg ht.le (finrank ℝ V))]
    exact h.trans (integral_sub_right_eq_self (fun v ↦ ‖φ v‖) y)

/-- **Far decay of the wavelet entries.** Let `B` have the off-diagonal kernel `K`, a standard
kernel, with respect to an additive Haar measure `μ` on a space of finite dimension, and let
`0 ≤ n + δ`. Let `φ` and `ψ` be Schwartz functions with topological support in `closedBall 0 1`, for
instance `TauCeti.dyadicWavelet V`. Let `j ≤ k` and `∫ φ = 0`, or let `k ≤ j` and `∫ ψ = 0`. If
`4 * r ≤ ‖x - y‖` for `r = 2 ^ (-min j k)`, then `B` at the `L¹`-normalized dilates of `φ` by
`2 ^ (-k)` at `y` and of `ψ` by `2 ^ (-j)` at `x` has norm at most `(5 / 3) ^ (n + δ) * C` times
`‖φ‖₁ * ‖ψ‖₁ * (2 ^ (-δ)) ^ |j - k| * (r ^ δ / (r + ‖x - y‖) ^ (n + δ))`. -/
theorem norm_apply_dilate_le [FiniteDimensional ℝ V] [BorelSpace V] [μ.IsAddHaarMeasure]
    {φ ψ : 𝓢(V, ℂ)} (hB : HasOffDiagKernel B K μ) (hK : IsStandardKernel K n C δ) (hn : 0 ≤ n + δ)
    {j k : ℤ} (hφ : tsupport φ ⊆ closedBall 0 1) (hψ : tsupport ψ ⊆ closedBall 0 1)
    (hmean : j ≤ k ∧ ∫ u, φ u ∂μ = 0 ∨ k ≤ j ∧ ∫ u, ψ u ∂μ = 0)
    (hxy : 4 * (2 : ℝ) ^ (-min j k) ≤ ‖x - y‖) :
    ‖B (((2 : ℝ) ^ k) ^ finrank ℝ V • (φ.dilate (zpow_ne_zero k two_ne_zero)).compSubConstCLM ℝ y)
        (((2 : ℝ) ^ j) ^ finrank ℝ V • (ψ.dilate (zpow_ne_zero j two_ne_zero)).compSubConstCLM ℝ x)‖
      ≤ (5 / 3 : ℝ) ^ (n + δ) * C * ((∫ u, ‖φ u‖ ∂μ) * ∫ u, ‖ψ u‖ ∂μ) *
        ((2 : ℝ) ^ (-δ)) ^ (j - k).natAbs *
          (((2 : ℝ) ^ (-min j k)) ^ δ / ((2 : ℝ) ^ (-min j k) + ‖x - y‖) ^ (n + δ)) := by
  set f := ((2 : ℝ) ^ k) ^ finrank ℝ V •
    (φ.dilate (zpow_ne_zero k two_ne_zero)).compSubConstCLM ℝ y with hf
  set g := ((2 : ℝ) ^ j) ^ finrank ℝ V •
    (ψ.dilate (zpow_ne_zero j two_ne_zero)).compSubConstCLM ℝ x with hg
  have hfu (u : V) : f u = ((2 : ℝ) ^ k) ^ finrank ℝ V • φ ((2 : ℝ) ^ k • (u - y)) := by simp [hf]
  have hgu (u : V) : g u = ((2 : ℝ) ^ j) ^ finrank ℝ V • ψ ((2 : ℝ) ^ j • (u - x)) := by simp [hg]
  obtain ⟨hfs, hf0, hf1⟩ := tsupport_subset_and_integral_eq_of_eq_pow_finrank_smul (μ := μ) hφ
    (zpow_pos two_pos k) hfu
  obtain ⟨hgs, hg0, hg1⟩ := tsupport_subset_and_integral_eq_of_eq_pow_finrank_smul (μ := μ) hψ
    (zpow_pos two_pos j) hgu
  rw [← zpow_neg] at hfs hgs
  rw [← hf0, ← hg0] at hmean
  simpa only [hf1, hg1] using
    hB.norm_apply_le_of_four_mul_two_zpow_le_norm_sub hK hn hfs hgs hmean hxy

end TauCeti.HasOffDiagKernel
