/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.Convolution
public import TauCeti.Analysis.Distribution.SchwartzSpace.Dilation
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.MeasureTheory.Integral.MaximalFunction.ApproximateIdentity

/-!
# Approximate identities of Schwartz functions

A Schwartz function `ψ` on a finite-dimensional real normed space is dominated by the radially
nonincreasing integrable profile `y ↦ K (1 + ‖y‖) ^ (-(n + 1))`, where `n` is the dimension
(`SchwartzMap.exists_antitoneOn_lintegral_ne_top_eNorm_le`). Its dilations therefore form an
approximate identity at every Lebesgue point of an `Lᵖ` function, `1 ≤ p ≤ ∞`, in the strong
form of a vanishing weighted oscillation:

`∫ ‖ψ y‖ * ‖f (x + ε • y) - v‖ dy → 0` as `ε → 0⁺`

(`SchwartzMap.tendsto_integral_norm_mul_norm_comp_add_smul_sub`). The kernel need not have
compact support. This controls Fourier packets `η ↦ ψ η • g (x + ε • η)` concentrating at a
Lebesgue point `x` of a frequency symbol `g`, uniformly in the physical variable.

On Schwartz functions the convergence holds in the topology of Schwartz space
(`SchwartzMap.tendsto_convolution_dilate`): if `φ` is a complex-valued Schwartz function with
`∫ φ = 1` on an `n`-dimensional real inner product space, then for every Schwartz function `f` with
values in a complex Banach space, the convolutions of `x ↦ |c ^ n| φ (c • x)` with `f` converge to
`f` as `|c| → ∞`.

## References

* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Chapter III,
  §2.2, Theorem 2.
-/

public section

open MeasureTheory Metric Set Filter Topology Module
open scoped ENNReal SchwartzMap

namespace SchwartzMap

section LebesguePoint

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A Schwartz function has a radially nonincreasing majorant `y ↦ ρ ‖y‖` of finite integral
against any additive Haar measure. -/
theorem exists_antitoneOn_lintegral_ne_top_eNorm_le (μ : Measure E) [μ.IsAddHaarMeasure]
    (ψ : 𝓢(E, F)) :
    ∃ ρ : ℝ → ℝ≥0∞, AntitoneOn ρ (Ici 0) ∧ ∫⁻ y, ρ ‖y‖ ∂μ ≠ ∞ ∧ ∀ y, ‖ψ y‖ₑ ≤ ρ ‖y‖ := by
  set n := finrank ℝ E
  set K := 2 ^ (n + 1) * (Finset.Iic (n + 1, 0)).sup
    (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℝ m.1 m.2) ψ
  refine ⟨fun r ↦ ENNReal.ofReal (K * (1 + r) ^ (-((n : ℝ) + 1))), ?_, ?_, fun y ↦ ?_⟩
  · intro a ha b _ hab
    have hK : 0 ≤ K := mul_nonneg (by positivity) (apply_nonneg _ _)
    have ha' : (0 : ℝ) ≤ a := ha
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)) hK)
  · have hi := ((integrable_one_add_norm (E := E) (μ := μ) (r := (n : ℝ) + 1)
      (by simp [n])).const_mul K)
    exact hi.lintegral_lt_top.ne
  · have hb := one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (n + 1, 0)) le_rfl le_rfl ψ y
    rw [norm_iteratedFDeriv_zero] at hb
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    norm_cast
    linarith

/-- **Schwartz kernels at Lebesgue points.** If `f ∈ Lᵖ`, `1 ≤ p ≤ ∞`, and the mean oscillation
`⨍_{B(x, r)} ‖f - v‖` tends to zero as `r → 0⁺`, then for every Schwartz function `ψ`

`∫ ‖ψ y‖ * ‖f (x + ε • y) - v‖ dy → 0` as `ε → 0⁺`. -/
theorem tendsto_integral_norm_mul_norm_comp_add_smul_sub (μ : Measure E) [μ.IsAddHaarMeasure]
    (ψ : 𝓢(E, F)) {G : Type*} [NormedAddCommGroup G] {p : ℝ≥0∞} (hp : 1 ≤ p) {f : E → G}
    (hf : MemLp f p μ) {x : E} {v : G}
    (hv : Tendsto (fun r ↦ ⨍ y in ball x r, ‖f y - v‖ ∂μ) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε : ℝ ↦ ∫ y, ‖ψ y‖ * ‖f (x + ε • y) - v‖ ∂μ) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨ρ, hρ, hmass, hψ⟩ := ψ.exists_antitoneOn_lintegral_ne_top_eNorm_le μ
  have hlim := TauCeti.tendsto_lintegral_mul_eNorm_comp_sub_smul_sub hρ hmass
    hf.aestronglyMeasurable
    (TauCeti.maximalFunction_lt_top_of_tendsto_setAverage_norm_sub μ hp hf hv).ne hv
  have hlim' : Tendsto (fun ε : ℝ ↦ (∫⁻ y, ρ ‖y‖ * ‖f (x - ε • y) - v‖ₑ ∂μ).toReal)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [ENNReal.toReal_zero, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
  refine squeeze_zero' (.of_forall fun _ ↦ integral_nonneg fun _ ↦ by positivity) ?_ hlim'
  filter_upwards [hlim.eventually (gt_mem_nhds zero_lt_one)] with ε hlt
  -- Reflect `y ↦ -y`, then compare the Bochner integral with the lower integral.
  rw [← integral_neg_eq_self]
  refine (Real.le_norm_self _).trans ((norm_integral_le_lintegral_norm _).trans
    (ENNReal.toReal_mono (hlt.trans ENNReal.one_lt_top).ne (lintegral_mono fun y ↦ ?_)))
  simp only [smul_neg, ← sub_eq_add_neg, norm_mul, norm_norm]
  rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
  gcongr
  simpa only [norm_neg] using hψ (-y)

end LebesguePoint

section Convolution

open FourierTransform ContinuousLinearMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **Approximate identities in Schwartz space.** Let `φ` be a complex-valued Schwartz function with
`∫ φ = 1`, and let the scales `c a ≠ 0` tend to infinity in absolute value along `l`. For every
Schwartz function `f` with values in a complex Banach space, the convolutions of
`x ↦ |c a ^ dim E| φ (c a • x)` with `f` converge to `f` along `l`, in the topology of Schwartz
space. -/
theorem tendsto_convolution_dilate [CompleteSpace F] {φ : 𝓢(E, ℂ)} (hφ : ∫ x, φ x = 1)
    (f : 𝓢(E, F)) {α : Type*} {l : Filter α} {c : α → ℝ} (hc : ∀ a, c a ≠ 0)
    (hcl : Tendsto c l (Bornology.cobounded ℝ)) :
    Tendsto (fun a ↦ convolution (lsmul ℂ ℂ)
      (|c a ^ Module.finrank ℝ E| • φ.dilate (hc a)) f) l (𝓝 f) := by
  have h0 : 𝓕 φ 0 = 1 := by simpa [fourier_coe, Real.fourier_eq] using hφ
  -- On the Fourier side this is multiplication by `𝓕 φ (c⁻¹ •)`, a cutoff equal to `1` at `0`.
  have h := ((fourierInvCLM ℂ 𝓢(E, F)).continuous.tendsto _).comp
    ((tendsto_smulLeftCLM_comp_smul (𝓕 f) h0).comp (tendsto_inv₀_cobounded.comp hcl))
  rw [fourierInvCLM_apply, fourierInv_fourier_eq] at h
  refine h.congr fun a ↦ ?_
  rw [← fourierInv_fourier_eq (F := 𝓢(E, F)) (convolution _ _ f), fourier_convolution]
  simp only [Function.comp_apply, fourierInvCLM_apply]
  congr 1
  ext ξ
  rw [smulLeftCLM_apply_apply (by fun_prop), pairing_apply_apply, lsmul_apply, fourier_smul,
    smul_apply, fourier_dilate_apply, smul_inv_smul₀ (abs_ne_zero.2 (pow_ne_zero _ (hc a)))]

end Convolution

end SchwartzMap
