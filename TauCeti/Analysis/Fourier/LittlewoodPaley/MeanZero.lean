/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.SchwartzSpace.Dilation
public import TauCeti.Analysis.Fourier.L2Multiplier.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.SpecificLimits.BilateralGeometric

/-!
# The `L²` square function of a Schwartz kernel of mean zero

Let `ψ` be a Schwartz function on a real inner product space `E` of dimension `n`, with
`∫ ψ = 0`, and let `ψ_j x = 2 ^ (j n) ψ (2 ^ j x)`, `j ∈ ℤ`. Then

`∑ j, ‖ψ_j ⋆ f‖₂² ≤ C ‖f‖₂²` for all `f ∈ L²`

(`SchwartzMap.exists_tsum_eLpNorm_convolution_dilate_two_zpow_sq_le`). The kernel is arbitrary: it
need not come from a partition of unity in frequency, unlike the Littlewood–Paley blocks of
`TauCeti.Analysis.Fourier.LittlewoodPaley.L2SquareFunction`, and may have compact support.

By Plancherel's theorem the claim is a bound for `∑ j, ‖𝓕 ψ (2 ^ (-j) ξ)‖ ^ 2`. It holds for every
Schwartz function that vanishes at `0` in place of `𝓕 ψ`
(`SchwartzMap.exists_forall_tsum_norm_two_zpow_smul_sq_le`), since such a function is
`O(min ‖ξ‖ ‖ξ‖⁻¹)`.

## References

* E. M. Stein, *Harmonic Analysis*, Princeton University Press, 1993, Ch. I, §6.3 and Ch. VII, §3.
* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Section 6.1.
-/

public section

open ContinuousLinearMap MeasureTheory Module
open scoped Convolution ENNReal FourierTransform NNReal SchwartzMap

namespace SchwartzMap

section Values

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- A Schwartz function `m` with `m 0 = 0` is square summable along the dyadic dilates of a point,
uniformly in the point: there is `C` with `∑ j : ℤ, ‖m (2 ^ j ξ)‖ ^ 2 ≤ C` for all `ξ`. -/
theorem exists_forall_tsum_norm_two_zpow_smul_sq_le (m : 𝓢(E, F)) (hm : m 0 = 0) :
    ∃ C : ℝ, ∀ ξ : E, Summable (fun j : ℤ ↦ ‖m ((2 : ℝ) ^ j • ξ)‖ ^ 2) ∧
      ∑' j : ℤ, ‖m ((2 : ℝ) ^ j • ξ)‖ ^ 2 ≤ C := by
  -- `‖m x‖ ≤ A ‖x‖` and `‖x‖ ‖m x‖ ≤ A`.
  set A := max (SchwartzMap.seminorm ℝ 0 1 m) (SchwartzMap.seminorm ℝ 1 0 m)
  have hA0 : 0 ≤ A := (apply_nonneg _ _).trans (le_max_left _ _)
  have hA₁ (x : E) : ‖m x‖ ≤ A * ‖x‖ := by
    have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun y _ ↦ m.differentiableAt) (fun y _ ↦ m.norm_fderiv_le_seminorm ℝ y)
      (Set.mem_univ 0) (Set.mem_univ x)
    rw [hm, sub_zero, sub_zero] at h
    exact h.trans (by gcongr; exact le_max_left _ _)
  have hA₂ (x : E) : ‖x‖ * ‖m x‖ ≤ A := by
    simpa using (m.norm_pow_mul_le_seminorm ℝ 1 x).trans (le_max_right _ _)
  have hsum : Summable fun n : ℤ ↦ (2 * A) ^ 2 * (1 / 4 : ℝ) ^ n.natAbs :=
    (summable_pow_natAbs (by norm_num) (by norm_num)).mul_left _
  refine ⟨∑' n : ℤ, (2 * A) ^ 2 * (1 / 4 : ℝ) ^ n.natAbs, fun ξ ↦ ?_⟩
  obtain rfl | hξ := eq_or_ne ξ 0
  · simpa [hm, summable_zero] using tsum_nonneg fun n : ℤ ↦ by positivity
  obtain ⟨k, hk⟩ := exists_mem_Ico_zpow (norm_pos_iff.2 hξ) one_lt_two
  -- At scale `j` the point has norm between `2 ^ (j + k)` and `2 ^ (j + k + 1)`.
  have hle (j : ℤ) : ‖m ((2 : ℝ) ^ j • ξ)‖ ^ 2 ≤ (2 * A) ^ 2 * (1 / 4 : ℝ) ^ (j + k).natAbs := by
    have hn : ‖(2 : ℝ) ^ j • ξ‖ = 2 ^ j * ‖ξ‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have h₁ : (2 : ℝ) ^ (j + k) ≤ ‖(2 : ℝ) ^ j • ξ‖ := by
      rw [hn, zpow_add₀ two_ne_zero]; gcongr; exact hk.1
    have h₂ : ‖(2 : ℝ) ^ j • ξ‖ ≤ 2 * 2 ^ (j + k) := by
      calc _ ≤ (2 : ℝ) ^ j * 2 ^ (k + 1) := by rw [hn]; gcongr; exact hk.2.le
        _ = _ := by rw [zpow_add_one₀ two_ne_zero, zpow_add₀ two_ne_zero]; ring
    have h : ‖m ((2 : ℝ) ^ j • ξ)‖ ≤ 2 * A * (1 / 2) ^ (j + k).natAbs := by
      obtain h0 | h0 := le_total 0 (j + k)
      · have hp : (2 : ℝ) ^ (j + k) = 2 ^ (j + k).natAbs := by
          rw [← zpow_natCast, Int.natAbs_of_nonneg h0]
        have h₃ := (mul_le_mul_of_nonneg_right (hp ▸ h₁) (norm_nonneg _)).trans (hA₂ _)
        rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀' (by positivity)]
        linarith
      · have hp : (2 : ℝ) ^ (j + k) = (1 / 2) ^ (j + k).natAbs := by
          rw [zpow_eq_inv_pow_natAbs _ h0, one_div]
        calc _ ≤ A * ‖(2 : ℝ) ^ j • ξ‖ := hA₁ _
          _ ≤ A * (2 * (1 / 2) ^ (j + k).natAbs) := by gcongr; exact hp ▸ h₂
          _ = _ := by ring
    calc _ ≤ (2 * A * (1 / 2) ^ (j + k).natAbs) ^ 2 := by gcongr
      _ = _ := by rw [mul_pow, ← pow_mul, mul_comm _ 2, pow_mul]; norm_num
  have hshift := (Equiv.addRight k).summable_iff.2 hsum
  have hs := hshift.of_nonneg_of_le (fun _ ↦ by positivity) hle
  exact ⟨hs, (hs.tsum_le_tsum hle hshift).trans_eq ((Equiv.addRight k).tsum_eq _)⟩

end Values

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

/-- **The `L²` square function bound for a Schwartz kernel of mean zero.** If `∫ ψ = 0`, there is a
constant `C` such that the dyadic dilates `ψ_j x = |2 ^ j| ^ dim E ψ (2 ^ j x)`, `j ∈ ℤ`, satisfy
`∑ j, ‖ψ_j ⋆ f‖₂² ≤ C ‖f‖₂²` for every `f ∈ L²` with values in a complex Hilbert space. -/
theorem exists_tsum_eLpNorm_convolution_dilate_two_zpow_sq_le (ψ : 𝓢(E, ℂ))
    (hψ : ∫ x, ψ x = 0) :
    ∃ C : ℝ≥0, ∀ {f : E → F}, MemLp f 2 → ∑' j : ℤ, eLpNorm
      ((|((2 : ℝ) ^ j) ^ finrank ℝ E| • ψ.dilate (zpow_ne_zero j two_ne_zero) : 𝓢(E, ℂ))
        ⋆[lsmul ℂ ℂ, volume] f) 2 volume ^ 2 ≤ C * eLpNorm f 2 volume ^ 2 := by
  obtain ⟨C, hC⟩ := (𝓕 ψ).exists_forall_tsum_norm_two_zpow_smul_sq_le
    (by simpa [fourier_coe, Real.fourier_eq] using hψ)
  refine ⟨C.toNNReal, fun {f} hf ↦ ?_⟩
  set k : ℤ → 𝓢(E, ℂ) := fun j ↦
    |((2 : ℝ) ^ j) ^ finrank ℝ E| • ψ.dilate (zpow_ne_zero j two_ne_zero)
  have hk (j : ℤ) (ξ : E) : 𝓕 (k j) ξ = 𝓕 ψ ((2 : ℝ) ^ (-j) • ξ) := by
    rw [FourierTransform.fourier_smul, smul_apply, fourier_dilate_apply, smul_inv_smul₀
      (abs_ne_zero.2 (pow_ne_zero _ (zpow_ne_zero j two_ne_zero))), zpow_neg]
  -- The squared moduli of the symbols are summable, with sum at most `C`.
  have hS (ξ : E) : Summable (fun j ↦ ‖𝓕 (k j) ξ‖ ^ 2) ∧ ∑' j, ‖𝓕 (k j) ξ‖ ^ 2 ≤ C := by
    simp only [hk]
    exact ⟨(Equiv.neg ℤ).summable_iff.2 (hC ξ).1, ((Equiv.neg ℤ).tsum_eq fun j ↦
      ‖𝓕 ψ ((2 : ℝ) ^ j • ξ)‖ ^ 2).trans_le (hC ξ).2⟩
  have hm (j : ℤ) : (𝓕 (k j)).toLp ∞ =ᵐ[volume] 𝓕 (k j) := coeFn_toLp _ (by simp) _
  have hsum := (Lp.hasSum_norm_fourierMultiplierCLM_sq hm (.of_forall fun ξ ↦ (hS ξ).1.hasSum)
    (.of_forall fun ξ ↦ (hS ξ).2) (hf.toLp f)).summable
  have hle := Lp.tsum_norm_fourierMultiplierCLM_sq_le_mul_norm_sq hm
    (.of_forall fun ξ ↦ (hS ξ).1.hasSum) (.of_forall fun ξ ↦ (hS ξ).2) (hf.toLp f)
  have hT (j : ℤ) : eLpNorm (k j ⋆[lsmul ℂ ℂ, volume] f) 2 volume =
      ‖Lp.fourierMultiplierCLM F ((𝓕 (k j)).toLp ∞) (hf.toLp f)‖ₑ := by
    rw [Lp.eNorm_def, eLpNorm_congr_ae (coeFn_fourierMultiplierCLM_toLp_eq_convolution _ _),
      ← fourierInv_coe, FourierTransform.fourierInv_fourier_eq,
      convolution_congr _ .rfl hf.coeFn_toLp]
  calc _ = ENNReal.ofReal
        (∑' j, ‖Lp.fourierMultiplierCLM F ((𝓕 (k j)).toLp ∞) (hf.toLp f)‖ ^ 2) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum]
        simp only [k] at hT ⊢
        simp only [hT, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    _ ≤ ENNReal.ofReal (C * ‖hf.toLp f‖ ^ 2) := ENNReal.ofReal_le_ofReal hle
    _ = _ := by
        rw [ENNReal.ofReal_mul' (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
          Lp.eNorm_toLp, ENNReal.ofReal]

end SchwartzMap
