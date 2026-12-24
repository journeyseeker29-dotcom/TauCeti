/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.CalderonZygmund.T1.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution.ApproximateIdentity
import TauCeti.Analysis.Distribution.SchwartzSpace.ReproducingFormula
import TauCeti.MeasureTheory.Integral.CalderonZygmund.T1.Bump
import TauCeti.MeasureTheory.Integral.CalderonZygmund.T1.LargeScale
import TauCeti.MeasureTheory.Integral.CalderonZygmund.T1.Truncation

/-!
# The `T(1)` theorem in the case `T1 = T*1 = 0`

Let `B` be a separately continuous bilinear form on Schwartz functions with the weak boundedness
property and with an off-diagonal kernel that is a standard kernel, and let `T1 = T*1 = 0`. This
file proves that `B` is bounded on `L²` (`TauCeti.exists_norm_apply_le_mul_eLpNorm_two`).

The reproducing formula `TauCeti.exists_convolution_dilate_two_mul_sub_eq` writes
`Φ_{2 ^ J} ⋆ f - Φ_{2 ^ (-J)} ⋆ f` as a finite sum over the scales, on which
`TauCeti.exists_norm_apply_sum_sum_convolution_le` bounds `B` uniformly in `J`. As `J → ∞` the first
term tends to `f` in the Schwartz space, and the contribution of the second to `B` tends to `0`.

## References

* G. David and J.-L. Journé, *A boundedness criterion for generalized Calderón–Zygmund
  operators*, Ann. of Math. 120 (1984), 371–397.
* E. M. Stein, *Harmonic Analysis*, Princeton University Press, 1993, Ch. VII, §3.
-/

public section

open ContinuousLinearMap Filter MeasureTheory Metric Module SchwartzMap
open scoped NNReal Topology

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ}

/-- The factors `a⁻¹` and `a` of the two kernels of an iterated convolution cancel. -/
private theorem convolution_inv_smul_convolution_smul {a : ℝ} (ha : a ≠ 0) (θ ψ h : 𝓢(V, ℂ)) {c : ℝ}
    (hc : c ≠ 0) (k : ℝ) : convolution (lsmul ℂ ℂ) (k • (a⁻¹ • θ).dilate hc)
      (convolution (lsmul ℂ ℂ) (k • (a • ψ).dilate hc) h) =
    convolution (lsmul ℂ ℂ) (k • θ.dilate hc) (convolution (lsmul ℂ ℂ) (k • ψ.dilate hc) h) := by
  have hs (b : ℝ) (φ g : 𝓢(V, ℂ)) : convolution (lsmul ℂ ℂ) (k • (b • φ).dilate hc) g =
      b • convolution (lsmul ℂ ℂ) (k • φ.dilate hc) g := by
    rw [show k • (b • φ).dilate hc = b • (k • φ.dilate hc) by ext x; simp [mul_left_comm],
      LinearMap.map_smul_of_tower _ b, FunLike.coe_smul, Pi.smul_apply]
  rw [hs a⁻¹, hs a, ContinuousLinearMap.map_smul_of_tower _ a, inv_smul_smul₀ ha]

/-- The reproducing formula summed over the scales, with `θ` a normalized bump of order `N`. -/
private theorem exists_sum_convolution_eq_sub (N : ℕ) :
    ∃ Φ ψ θ : 𝓢(V, ℂ), HasCompactSupport Φ ∧ ∫ x, Φ x = 1 ∧ ∫ x, ψ x = 0 ∧ ∫ x, θ x = 0 ∧
      IsNormalizedBump θ N 0 1 ∧ ∀ J : ℕ, ∃ s : Finset ℤ, ∀ h : 𝓢(V, ℂ),
        ∑ j ∈ s, convolution (lsmul ℂ ℂ)
          (|((2 : ℝ) ^ j) ^ finrank ℝ V| • θ.dilate (zpow_ne_zero j two_ne_zero))
          (convolution (lsmul ℂ ℂ)
            (|((2 : ℝ) ^ j) ^ finrank ℝ V| • ψ.dilate (zpow_ne_zero j two_ne_zero)) h) =
        convolution (lsmul ℂ ℂ) (|((2 : ℝ) ^ (J : ℤ)) ^ finrank ℝ V| •
          Φ.dilate (zpow_ne_zero (J : ℤ) two_ne_zero)) h -
        convolution (lsmul ℂ ℂ) (|((2 : ℝ) ^ (-J : ℤ)) ^ finrank ℝ V| •
          Φ.dilate (zpow_ne_zero (-J : ℤ) two_ne_zero)) h := by
  obtain ⟨Φ, ψ, θ, hΦs, -, hθs, hΦ, hψ, hθ, h⟩ :=
    exists_convolution_dilate_two_mul_sub_eq.{_, 0} (E := V) one_pos
  obtain ⟨a, ha, hθa⟩ := θ.exists_isNormalizedBump_inv_smul N one_pos hθs
  refine ⟨Φ, a • ψ, a⁻¹ • θ, (isCompact_closedBall 0 1).of_isClosed_subset (isClosed_tsupport _)
    (hΦs.trans ball_subset_closedBall), hΦ, by simp [integral_const_mul, hψ],
    by simp [integral_const_mul, hθ], hθa, fun J ↦
    ⟨(Finset.range (2 * J)).image fun i : ℕ ↦ (i : ℤ) - J, fun f ↦ ?_⟩⟩
  obtain ⟨S, hS⟩ : ∃ S : ℤ → 𝓢(V, ℂ), ∀ j, S j = convolution (lsmul ℂ ℂ)
      (|((2 : ℝ) ^ j) ^ finrank ℝ V| • Φ.dilate (zpow_ne_zero j two_ne_zero)) f := ⟨_, fun _ ↦ rfl⟩
  have hd {c d : ℝ} (hc : c ≠ 0) (hcd : c = d) : |c ^ finrank ℝ V| • Φ.dilate hc =
      |d ^ finrank ℝ V| • Φ.dilate (hcd ▸ hc) := by subst hcd; rfl
  have hstep (i : ℕ) := h (zpow_ne_zero ((i : ℤ) - J) (two_ne_zero (α := ℝ))) f
  have h2 (i : ℕ) : 2 * (2 : ℝ) ^ ((i : ℤ) - J) = 2 ^ (((i + 1 : ℕ) : ℤ) - J) := by
    rw [← zpow_one_add₀ two_ne_zero]; congr 1; push_cast; ring
  simp only [hd _ (h2 _), ← hS] at hstep
  rw [Finset.sum_image fun i _ k _ hik ↦ by simpa using hik]
  simp only [convolution_inv_smul_convolution_smul ha.ne', ← hstep, ← hS]
  rw [Finset.sum_range_sub fun i : ℕ ↦ S (i - J)]
  congr 2 <;> omega

/-- **The `T(1)` theorem for `T1 = T*1 = 0`.** Let `V` be a real inner product space of dimension
`n ≥ 1`. There is `D`, depending on `V`, `δ` and `N`, with the following property. Let the bilinear
form `B` be continuous in each variable, have the off-diagonal kernel `K`, a standard kernel with
constant `C_K` and exponent `δ`, and be weakly bounded of order `N` with constant `C_W`. Suppose
that `⟨T1, g⟩ = 0` and `⟨T*1, g⟩ = 0` for all `g` of integral zero with compact support. Then
`‖B f g‖ ≤ D (C_K + C_W) ‖f‖₂ ‖g‖₂` for all Schwartz functions `f` and `g`. -/
theorem exists_norm_apply_le_mul_eLpNorm_two [Nontrivial V] (δ : ℝ) (N : ℕ) :
    ∃ D : ℝ≥0, ∀ {B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ} {K : V → V → ℂ} {C_K : ℝ≥0} {C_W : ℝ},
      (∀ g, Continuous fun f ↦ B f g) → (∀ f, Continuous (B f)) →
      HasOffDiagKernel B K volume → IsStandardKernel K (finrank ℝ V) C_K δ →
      HasWeakBoundedness B N C_W →
      (∀ {x r} {η g : 𝓢(V, ℂ)}, HasCompactSupport η → (∀ u ∈ ball x (2 * r), η u = 1) →
        tsupport g ⊆ ball x r → ∫ u, g u = 0 → pairingOne B K volume x η g = 0) →
      (∀ {x r} {η g : 𝓢(V, ℂ)}, HasCompactSupport η → (∀ u ∈ ball x (2 * r), η u = 1) →
        tsupport g ⊆ ball x r → ∫ u, g u = 0 →
          pairingOne B.flip (fun u v ↦ K v u) volume x η g = 0) →
      ∀ f g : 𝓢(V, ℂ),
        ‖B f g‖ ≤ D * (C_K + C_W) * (eLpNorm f 2).toReal * (eLpNorm g 2).toReal := by
  obtain ⟨Φ, ψ, θ, hΦs, hΦ, hψ, hθ0, hθ, hsum⟩ := exists_sum_convolution_eq_sub (V := V) (max N 1)
  obtain ⟨D, hD⟩ := exists_norm_apply_sum_sum_convolution_le δ N hψ
  refine ⟨D, fun {B K C_K C_W} hc₁ hc₂ hB hK hW hT hT' f g ↦ ?_⟩
  obtain ⟨S, hS⟩ : ∃ S : ℤ → 𝓢(V, ℂ) → 𝓢(V, ℂ), ∀ j h, S j h = convolution (lsmul ℂ ℂ)
      (|((2 : ℝ) ^ j) ^ finrank ℝ V| • Φ.dilate (zpow_ne_zero j two_ne_zero)) h :=
    ⟨_, fun _ _ ↦ rfl⟩
  have hS₁ (h : 𝓢(V, ℂ)) : Tendsto (fun J : ℕ ↦ S J h) atTop (𝓝 h) := by
    simp only [hS]
    refine tendsto_convolution_dilate hΦ h _ (.mono_right ?_ IsOrderBornology.atTop_le_cobounded)
    simpa using tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))
  have hlow : Tendsto (fun J : ℕ ↦ (2 : ℝ) ^ (-J : ℤ)) atTop (𝓝 0) := by
    simpa [zpow_neg, Function.comp_def] using tendsto_inv_atTop_zero.comp
      (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ)))
  have hSc (j : ℤ) {h : 𝓢(V, ℂ)} (hh : HasCompactSupport h) : HasCompactSupport (S j h) := by
    rw [hS, funext (convolution_apply _ _ h), FunLike.coe_smul, coe_dilate]
    exact ((hΦs.comp_smul (zpow_ne_zero j two_ne_zero)).smul_left (f := fun _ ↦ _)).convolution _ hh
  -- For compactly supported `f` and `g` pass to the limit, first in the second variable.
  have key {f g : 𝓢(V, ℂ)} (hf : HasCompactSupport f) (hg : HasCompactSupport g) :
      ‖B f g‖ ≤ D * (C_K + C_W) * (eLpNorm f 2).toReal * (eLpNorm g 2).toReal := by
    have h₁ (J : ℕ) : ‖B (S J f - S (-J) f) g‖ ≤
        D * (C_K + C_W) * (eLpNorm f 2).toReal * (eLpNorm g 2).toReal := by
      have hc : HasCompactSupport (S J f - S (-J) f) := by
        simpa [sub_eq_add_neg] using (hSc J hf).add (hSc (-J) hf).neg
      have h0 := (hB.flip hK.continuousOn_uncurry).tendsto_apply_convolution_dilate_zero
        hK.swap.norm_le hW.flip (hc₂ _) hΦs hc g (fun J ↦ by positivity) hlow
      have h := (((hc₂ (S J f - S (-J) f)).tendsto g).comp (hS₁ g)).sub h0
      rw [sub_zero] at h
      refine le_of_tendsto' h.norm fun I ↦ ?_
      obtain ⟨s, hs⟩ := hsum J
      obtain ⟨t, ht⟩ := hsum I
      have h := hD hc₁ hc₂ hB hK hW hT hT' hθ hθ0 s t f g
      simp only [hs, ht, ← hS] at h
      simpa only [Function.comp_apply, LinearMap.flip_apply, ← hS, map_sub (B _)] using h
    have h := (((hc₁ g).tendsto f).comp (hS₁ f)).sub
      (hB.tendsto_apply_convolution_dilate_zero hK.norm_le hW (hc₁ g) hΦs hg f
        (fun J ↦ by positivity) hlow)
    rw [sub_zero] at h
    exact le_of_tendsto' h.norm fun J ↦ by
      simpa only [Function.comp_apply, ← hS, map_sub B, LinearMap.sub_apply] using h₁ J
  simp only [← norm_toLp] at key ⊢
  refine dense_hasCompactSupport.induction (fun f hf ↦ ?_) (isClosed_le (hc₁ g).norm
    ((continuous_const.mul (continuous_toLp (p := 2)).norm).mul continuous_const)) f
  exact dense_hasCompactSupport.induction (fun g hg ↦ key hf hg) (isClosed_le (hc₂ f).norm
    (continuous_const.mul (continuous_toLp (p := 2)).norm)) g

end TauCeti
