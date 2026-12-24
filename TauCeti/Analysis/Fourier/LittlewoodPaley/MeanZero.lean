/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.SchwartzSpace.Dilation
public import TauCeti.Analysis.Fourier.L2Multiplier.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.SpecificLimits.DyadicSum

/-!
# The `L²` square function of a Schwartz kernel of mean zero

Let `ψ` be a Schwartz function on a real inner product space `E` of finite dimension `n`, with
`∫ ψ = 0`, and let `ψ_j x = |(2 ^ j) ^ n| ψ (2 ^ j x)`, `j ∈ ℤ`. Then there is a constant `C` with

`∑ j, ‖ψ_j ⋆ f‖₂² ≤ C ‖f‖₂²` for all `f ∈ L²` with values in a complex Hilbert space.

* `SchwartzMap.exists_forall_sum_norm_two_zpow_smul_sq_le`: for a Schwartz function `m` with
  `m 0 = 0`, the finite sums of `‖m (2 ^ j ξ)‖ ^ 2` over `j` are bounded uniformly in `ξ`.
* `SchwartzMap.tsum_eLpNorm_convolution_sq_le`: the square function bound for a family of Schwartz
  kernels whose Fourier transforms have uniformly bounded sums of squares.
* `SchwartzMap.exists_tsum_eLpNorm_convolution_dilate_two_zpow_sq_le`: the bound for the `ψ_j`.

## References

* E. M. Stein, *Harmonic Analysis*, Princeton University Press, 1993, Ch. I, §6.3 and Ch. VII, §3.
-/

public section

open ContinuousLinearMap MeasureTheory Module
open scoped Convolution ENNReal FourierTransform NNReal SchwartzMap

namespace SchwartzMap

section Values

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- A Schwartz function `m` with `m 0 = 0` is square summable along the dyadic dilates of a point,
uniformly in the point: there is `C` with `∑ j ∈ s, ‖m (2 ^ j ξ)‖ ^ 2 ≤ C` for all `ξ` and all
finite sets `s` of integers. -/
theorem exists_forall_sum_norm_two_zpow_smul_sq_le (m : 𝓢(E, F)) (hm : m 0 = 0) :
    ∃ C : ℝ, ∀ (ξ : E) (s : Finset ℤ), ∑ j ∈ s, ‖m ((2 : ℝ) ^ j • ξ)‖ ^ 2 ≤ C := by
  -- `‖m x‖ ≤ A ‖x‖` and `‖x‖ ‖m x‖ ≤ A`.
  set A := max (SchwartzMap.seminorm ℝ 0 1 m) (SchwartzMap.seminorm ℝ 1 0 m)
  have hA₁ (x : E) : ‖m x‖ ≤ A * ‖x‖ := by
    have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun y _ ↦ m.differentiableAt) (fun y _ ↦ m.norm_fderiv_le_seminorm ℝ y)
      (Set.mem_univ 0) (Set.mem_univ x)
    rw [hm, sub_zero, sub_zero] at h
    exact h.trans (by gcongr; exact le_max_left _ _)
  have hA₂ (x : E) : ‖x‖ * ‖m x‖ ≤ A := by
    have h := m.norm_pow_mul_le_seminorm ℝ 1 x
    rw [pow_one] at h
    exact h.trans (le_max_right _ _)
  have hle (ξ : E) (j : ℤ) : ‖m ((2 : ℝ) ^ j • ξ)‖ ^ 2 ≤
      A ^ 2 * min ((4 : ℝ) ^ j * ‖ξ‖ ^ 2) (((4 : ℝ) ^ j * ‖ξ‖ ^ 2) ^ (-1 : ℝ)) := by
    have hx : (4 : ℝ) ^ j * ‖ξ‖ ^ 2 = ‖(2 : ℝ) ^ j • ξ‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, sq ((2 : ℝ) ^ j), ← mul_zpow]
      norm_num
    rw [hx, Real.rpow_neg_one, mul_min_of_nonneg _ _ (sq_nonneg A)]
    generalize (2 : ℝ) ^ j • ξ = x
    refine le_min (by rw [← mul_pow]; gcongr; exact hA₁ x) ?_
    obtain rfl | h0 := eq_or_ne x 0
    · simp [hm]
    · rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), ← mul_pow, mul_comm]
      gcongr
      exact hA₂ x
  refine ⟨A ^ 2 * ((1 - (4 : ℝ)⁻¹)⁻¹ + (1 - (4 : ℝ) ^ (-1 : ℝ))⁻¹), fun ξ s ↦
    (Finset.sum_le_sum fun j _ ↦ hle ξ j).trans ?_⟩
  rw [← Finset.mul_sum]
  gcongr
  exact TauCeti.sum_min_zpow_mul_rpow_neg_le (by norm_num) one_pos _ s

end Values

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

/-- The `L²` norm of `k ⋆ f` is that of the Fourier multiplier with symbol `𝓕 k` applied to `f`. -/
private theorem eLpNorm_convolution_eq_enorm_fourierMultiplierCLM (k : 𝓢(E, ℂ)) {f : E → F}
    (hf : MemLp f 2) : eLpNorm (k ⋆[lsmul ℂ ℂ, volume] f) 2 volume =
      ‖Lp.fourierMultiplierCLM F ((𝓕 k).toLp ∞) (hf.toLp f)‖ₑ := by
  have h := (𝓕 k).coeFn_fourierMultiplierCLM_toLp_eq_convolution (hf.toLp f)
  rw [← fourierInv_coe, FourierTransform.fourierInv_fourier_eq,
    convolution_congr _ .rfl hf.coeFn_toLp] at h
  rw [Lp.eNorm_def, eLpNorm_congr_ae h]

/-- **The `L²` square function bound for Schwartz kernels.** If the Fourier transforms of the
Schwartz functions `k i` satisfy `∑ i ∈ s, ‖𝓕 (k i) ξ‖ ^ 2 ≤ C` for every `ξ` and every finite `s`,
then `∑ i, ‖k i ⋆ f‖₂² ≤ C ‖f‖₂²` for every `f ∈ L²` with values in a complex Hilbert space. -/
theorem tsum_eLpNorm_convolution_sq_le {ι : Type*} {k : ι → 𝓢(E, ℂ)} {C : ℝ}
    (hk : ∀ ξ (s : Finset ι), ∑ i ∈ s, ‖𝓕 (k i) ξ‖ ^ 2 ≤ C) {f : E → F} (hf : MemLp f 2) :
    ∑' i, eLpNorm (k i ⋆[lsmul ℂ ℂ, volume] f) 2 volume ^ 2 ≤
      ENNReal.ofReal C * eLpNorm f 2 volume ^ 2 := by
  simp only [eLpNorm_convolution_eq_enorm_fourierMultiplierCLM _ hf]
  obtain ⟨m, hm⟩ : ∃ m : ι → Lp ℂ ∞ (volume : Measure E), ∀ i, m i = (𝓕 (k i)).toLp ∞ :=
    ⟨_, fun _ ↦ rfl⟩
  simp only [← hm]
  have hm' (i : ι) : m i =ᵐ[volume] fun ξ ↦ 𝓕 (k i) ξ := by
    rw [hm]; exact coeFn_toLp _ ENNReal.top_ne_zero _
  -- It is enough to bound the finite sums, where Plancherel's theorem applies.
  refine CompleteLattice.summable.tsum_le_of_sum_le fun s ↦ ?_
  have h := Lp.tsum_norm_fourierMultiplierCLM_sq_le_mul_norm_sq (m := fun i : s ↦ m i)
    (fun i ↦ hm' i) (.of_forall fun ξ ↦ hasSum_fintype fun i : s ↦ ‖𝓕 (k i) ξ‖ ^ 2)
    (.of_forall fun ξ ↦ (s.sum_coe_sort fun i ↦ ‖𝓕 (k i) ξ‖ ^ 2).trans_le (hk ξ s)) (hf.toLp f)
  rw [tsum_fintype, s.sum_coe_sort fun i ↦ ‖Lp.fourierMultiplierCLM F (m i) (hf.toLp f)‖ ^ 2] at h
  have h' := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity, ENNReal.ofReal_mul' (by positivity)]
    at h'
  simpa only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, Lp.eNorm_toLp] using h'

/-- **The `L²` square function bound for a Schwartz kernel of mean zero.** If `∫ ψ = 0`, there is a
constant `C` such that the dyadic dilates `ψ_j x = |(2 ^ j) ^ dim E| ψ (2 ^ j x)`, `j ∈ ℤ`, satisfy
`∑ j, ‖ψ_j ⋆ f‖₂² ≤ C ‖f‖₂²` for every `f ∈ L²` with values in a complex Hilbert space. -/
theorem exists_tsum_eLpNorm_convolution_dilate_two_zpow_sq_le (ψ : 𝓢(E, ℂ))
    (hψ : ∫ x, ψ x = 0) :
    ∃ C : ℝ≥0, ∀ {f : E → F}, MemLp f 2 → ∑' j : ℤ, eLpNorm
      ((|((2 : ℝ) ^ j) ^ finrank ℝ E| • ψ.dilate (zpow_ne_zero j two_ne_zero) : 𝓢(E, ℂ))
        ⋆[lsmul ℂ ℂ, volume] f) 2 volume ^ 2 ≤ C * eLpNorm f 2 volume ^ 2 := by
  obtain ⟨C, hC⟩ := (𝓕 ψ).exists_forall_sum_norm_two_zpow_smul_sq_le
    (by rw [fourier_coe, Real.fourier_apply_zero, hψ])
  refine ⟨C.toNNReal, fun {f} ↦ tsum_eLpNorm_convolution_sq_le fun ξ s ↦ ?_⟩
  -- The Fourier transform of `ψ_j` is `ξ ↦ 𝓕 ψ (2 ^ (-j) ξ)`.
  have hk (j : ℤ) : 𝓕 (|((2 : ℝ) ^ j) ^ finrank ℝ E| •
      ψ.dilate (zpow_ne_zero j two_ne_zero)) ξ = 𝓕 ψ ((2 : ℝ) ^ (-j) • ξ) := by
    rw [FourierTransform.fourier_smul, smul_apply, fourier_dilate_apply, smul_inv_smul₀
      (abs_ne_zero.2 (pow_ne_zero _ (zpow_ne_zero j two_ne_zero))), zpow_neg]
  simp only [hk]
  simpa using hC ξ (s.map (Equiv.neg ℤ).toEmbedding)

end SchwartzMap
