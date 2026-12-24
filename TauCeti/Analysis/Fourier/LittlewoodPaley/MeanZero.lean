/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.SchwartzSpace.Dilation
public import TauCeti.Analysis.Fourier.L2Multiplier.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.DyadicSum
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.Continuous

/-!
# The `L²` square function of a Schwartz kernel of mean zero

Let `ψ` be a Schwartz function on a real inner product space `E` of finite dimension `n`, with
`∫ ψ = 0`, and let `ψ_j x = |(2 ^ j) ^ n| ψ (2 ^ j x)`, `j ∈ ℤ`. Then there is a constant `C` with

`∑ j, ‖ψ_j ⋆ f‖₂² ≤ C ‖f‖₂²` for all `f ∈ L²` with values in a complex Hilbert space.

This estimate is used for paraproducts and in the proof of the `T(1)` theorem, where the kernel has
compact support and its Fourier transform therefore has not.

* `TauCeti.tsum_eLpNorm_convolution_sq_le`: the square function bound for a family of Schwartz
  kernels whose Fourier transforms have uniformly bounded sums of squares.
* `SchwartzMap.exists_tsum_eLpNorm_convolution_dilate_two_zpow_sq_le`: the bound for the `ψ_j`.

## References

* E. M. Stein, *Harmonic Analysis*, Princeton University Press, 1993, Ch. I, §6.3 and Ch. VII, §3.
-/

public section

open ContinuousLinearMap MeasureTheory Module
open scoped Convolution ENNReal FourierTransform NNReal SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

namespace TauCeti

/-- **The `L²` square function bound for Schwartz kernels.** If the Fourier transforms of the
Schwartz functions `k i` satisfy `∑ i ∈ s, ‖𝓕 (k i) ξ‖ ^ 2 ≤ C` for every `ξ` and every finite `s`,
then `∑ i, ‖k i ⋆ f‖₂² ≤ C ‖f‖₂²` for every `f ∈ L²` with values in a complex Hilbert space. -/
theorem tsum_eLpNorm_convolution_sq_le {ι : Type*} {k : ι → 𝓢(E, ℂ)} {C : ℝ}
    (hk : ∀ ξ (s : Finset ι), ∑ i ∈ s, ‖𝓕 (k i) ξ‖ ^ 2 ≤ C) {f : E → F} (hf : MemLp f 2) :
    ∑' i, eLpNorm (k i ⋆[lsmul ℂ ℂ, volume] f) 2 volume ^ 2 ≤
      ENNReal.ofReal C * eLpNorm f 2 volume ^ 2 := by
  simp only [SchwartzMap.eLpNorm_convolution_eq_eNorm_fourierMultiplierCLM_toLp _ hf]
  obtain ⟨m, hm⟩ : ∃ m : ι → Lp ℂ ∞ (volume : Measure E), ∀ i, m i = (𝓕 (k i)).toLp ∞ :=
    ⟨_, fun _ ↦ rfl⟩
  simp only [← hm]
  have hm' (i : ι) : m i =ᵐ[volume] fun ξ ↦ 𝓕 (k i) ξ := by
    rw [hm]; exact SchwartzMap.coeFn_toLp _ ENNReal.top_ne_zero _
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

end TauCeti

namespace SchwartzMap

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
  refine ⟨C.toNNReal, fun {f} ↦ TauCeti.tsum_eLpNorm_convolution_sq_le fun ξ s ↦ ?_⟩
  -- The Fourier transform of `ψ_j` is `ξ ↦ 𝓕 ψ (2 ^ (-j) ξ)`.
  have hk (j : ℤ) : 𝓕 (|((2 : ℝ) ^ j) ^ finrank ℝ E| •
      ψ.dilate (zpow_ne_zero j two_ne_zero)) ξ = 𝓕 ψ ((2 : ℝ) ^ (-j) • ξ) := by
    rw [FourierTransform.fourier_smul, smul_apply, fourier_dilate_apply, smul_inv_smul₀
      (abs_ne_zero.2 (pow_ne_zero _ (zpow_ne_zero j two_ne_zero))), zpow_neg]
  simp only [hk]
  simpa using hC ξ (s.map (Equiv.neg ℤ).toEmbedding)

end SchwartzMap
