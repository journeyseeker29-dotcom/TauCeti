/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.SchwartzSpace.Dilation
public import TauCeti.MeasureTheory.Integral.CalderonZygmund.T1.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff
import TauCeti.Analysis.Distribution.SchwartzSpace.NormalizedDilation
import TauCeti.Analysis.Distribution.SchwartzSpace.Translation
import TauCeti.Analysis.Fourier.LittlewoodPaley.LocalSquareFunction
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Integral.CalderonZygmund.T1.CutoffPairing
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The dyadic symbol of `T1`

Let the bilinear form `B` have a standard kernel `K` on a real inner product space `V` of finite
dimension `n`, let `ψ` be a Schwartz function of integral zero with topological support in the open
unit ball, and let `ψ_j x = |(2 ^ j) ^ n| * ψ (2 ^ j x)`. This file studies the functions
`b j x = ⟨T1, ψ_j (· - x)⟩`, where the pairing is `TauCeti.pairingOne`, under the testing condition
`‖⟨T1, g⟩‖ ≤ A * r ^ (n / 2) * ‖g‖₂` for all `g` of integral zero supported in a ball of radius `r`.

* `TauCeti.exists_dyadic_symbol_of_norm_pairingOne_le`: the functions `b j` are continuous, bounded
  by a multiple of `A`, and satisfy the Carleson condition with a multiple of `A`.

## References

* G. David, J.-L. Journé, *A boundedness criterion for generalized Calderón–Zygmund operators*,
  Ann. of Math. 120 (1984), 371–397.
* E. M. Stein, *Harmonic Analysis*, Princeton University Press, 1993, Ch. VII, §3.
-/

public section

open ContinuousLinearMap MeasureTheory Metric Module SchwartzMap
open scoped NNReal Topology

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The function `ψ_j (· - x)` is supported in `ball x (2 ^ (-j))`. -/
private theorem tsupport_compSubConstCLM_dilate_subset {ψ : 𝓢(V, ℂ)} (hψ : tsupport ψ ⊆ ball 0 1)
    (j : ℤ) (x : V) : tsupport ((|((2 : ℝ) ^ j) ^ finrank ℝ V| •
      ψ.dilate (zpow_ne_zero j two_ne_zero)).compSubConstCLM ℂ x) ⊆ ball x (2 ^ (-j)) := by
  intro u hu
  have he : ⇑((|((2 : ℝ) ^ j) ^ finrank ℝ V| •
      ψ.dilate (zpow_ne_zero j two_ne_zero)).compSubConstCLM ℂ x) =
      fun u ↦ |((2 : ℝ) ^ j) ^ finrank ℝ V| • (ψ ∘ fun u ↦ (2 : ℝ) ^ j • (u - x)) u := by
    ext u
    simp only [compSubConstCLM_apply, smul_apply, dilate_apply, Function.comp_apply]
  rw [he] at hu
  have hc : Continuous fun u : V ↦ (2 : ℝ) ^ j • (u - x) := by fun_prop
  have h := hψ (tsupport_comp_subset_preimage ψ hc
    (tsupport_smul_subset_right (fun _ ↦ |((2 : ℝ) ^ j) ^ finrank ℝ V|)
      (ψ ∘ fun u ↦ (2 : ℝ) ^ j • (u - x)) hu))
  rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)] at h
  rwa [mem_ball_iff_norm, zpow_neg, ← one_div, lt_div_iff₀' (by positivity)]

/-- If `∫ ψ = 0`, the functions `ψ_j (· - x)` have integral zero. -/
private theorem integral_compSubConstCLM_dilate_eq_zero {ψ : 𝓢(V, ℂ)} (hψ : ∫ x, ψ x = 0)
    (j : ℤ) (x : V) : ∫ u, (|((2 : ℝ) ^ j) ^ finrank ℝ V| •
      ψ.dilate (zpow_ne_zero j two_ne_zero)).compSubConstCLM ℂ x u = 0 := by
  simp only [compSubConstCLM_apply]
  rw [integral_sub_right_eq_self (⇑(|((2 : ℝ) ^ j) ^ finrank ℝ V| •
    ψ.dilate (zpow_ne_zero j two_ne_zero))) x, integral_abs_smul_dilate, hψ]

/-- The `L²` norm of `ψ_j (· - x)` is `(2 ^ (-j)) ^ (-n / 2) * ‖ψ‖₂`. -/
private theorem sqrt_pow_mul_eLpNorm_compSubConstCLM_dilate (ψ : 𝓢(V, ℂ)) (j : ℤ) (x : V) :
    √((2 : ℝ) ^ (-j)) ^ finrank ℝ V * (eLpNorm ((|((2 : ℝ) ^ j) ^ finrank ℝ V| •
      ψ.dilate (zpow_ne_zero j two_ne_zero)).compSubConstCLM ℂ x) 2).toReal =
        (eLpNorm ψ 2).toReal := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 2 ^ (-j) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  have hri : (2 : ℝ) ^ j = r⁻¹ := by rw [hr, zpow_neg, inv_inv]
  have he : ⇑((|((2 : ℝ) ^ j) ^ finrank ℝ V| •
      ψ.dilate (zpow_ne_zero j two_ne_zero)).compSubConstCLM ℂ x) =
      fun u ↦ ((1 : ℝ) * r ^ (-(finrank ℝ V : ℝ))) • ψ (r⁻¹ • (u - x)) := by
    ext u
    simp only [compSubConstCLM_apply, smul_apply, dilate_apply]
    rw [hri, abs_of_nonneg (by positivity), one_mul, Real.rpow_neg hr0.le, Real.rpow_natCast,
      inv_pow]
  rw [he, Measure.eLpNorm_smul_comp_inv_smul_sub (μ := volume) ψ zero_le_one hr0, ← hr,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), one_mul, ← mul_assoc,
    Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hr0.le, ← Real.rpow_add hr0,
    ENNReal.toReal_ofNat]
  rw [show (1 / 2 : ℝ) * (finrank ℝ V : ℝ) + (-(finrank ℝ V : ℝ) + (finrank ℝ V : ℝ) / 2) = 0 by
    ring, Real.rpow_zero, one_mul]

/-- **The dyadic symbol of `T1`.** Let `V` be a real inner product space of dimension `n`, and let
`ψ` be a Schwartz function with topological support in the open unit ball and `∫ ψ = 0`. There is a
constant `C`, depending only on `V` and `ψ`, with the following property. Let the bilinear form `B`
be continuous in the second variable and have the off-diagonal kernel `K`, a standard kernel, and
let `‖⟨T1, g⟩‖ ≤ A * √r ^ n * ‖g‖₂` for all `g` of integral zero with topological support in a ball
of radius `r`. Then there are continuous functions `b j`, `j ∈ ℤ`, bounded by `C * A`, with
`b j x = ⟨T1, ψ_j (· - x)⟩` for `ψ_j x = |(2 ^ j) ^ n| * ψ (2 ^ j x)`, that satisfy the Carleson
condition `∑ j ∈ s, ∫_(ball x₀ r) |b j| ^ 2 ≤ (C * A) ^ 2 * r ^ n` for every ball of radius `r > 0`
and every finite set `s` of integers `j` with `2 ^ (-j) ≤ r`. -/
theorem exists_dyadic_symbol_of_norm_pairingOne_le {ψ : 𝓢(V, ℂ)} (hψs : tsupport ψ ⊆ ball 0 1)
    (hψ : ∫ x, ψ x = 0) :
    ∃ C : ℝ≥0, ∀ {B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ} {K : V → V → ℂ} {C_K A : ℝ≥0} {δ : ℝ},
      (∀ f, Continuous (B f)) → HasOffDiagKernel B K volume →
      IsStandardKernel K (finrank ℝ V) C_K δ →
      (∀ {x r} {η g : 𝓢(V, ℂ)}, HasCompactSupport η → (∀ u ∈ ball x (2 * r), η u = 1) →
        tsupport g ⊆ ball x r → ∫ u, g u = 0 →
          ‖pairingOne B K volume x η g‖ ≤ A * √r ^ finrank ℝ V * (eLpNorm g 2).toReal) →
      ∃ b : ℤ → V → ℂ, (∀ j, Continuous (b j)) ∧ (∀ j x, ‖b j x‖ ≤ (C * A : ℝ≥0)) ∧
        (∀ (x₀ : V) (r : ℝ), 0 < r → ∀ s : Finset ℤ, (∀ j ∈ s, (2 : ℝ) ^ (-j) ≤ r) →
          ∑ j ∈ s, ∫⁻ x in ball x₀ r, ‖b j x‖ₑ ^ 2 ≤
            (C * A : ℝ≥0) ^ 2 * ENNReal.ofReal (r ^ finrank ℝ V)) ∧
        ∀ {j x x₀ r} {η : 𝓢(V, ℂ)},
          letI g : 𝓢(V, ℂ) := (|((2 : ℝ) ^ j) ^ finrank ℝ V| •
            ψ.dilate (zpow_ne_zero j two_ne_zero)).compSubConstCLM ℂ x
          HasCompactSupport η → (∀ u ∈ ball x₀ (2 * r), η u = 1) → tsupport g ⊆ ball x₀ r →
            b j x = pairingOne B K volume x₀ η g := by
  obtain ⟨C, hC⟩ := ψ.exists_sum_setIntegral_norm_apply_dilate_two_zpow_sq_le
    ((subset_tsupport ψ).trans (hψs.trans ball_subset_closedBall)) hψ
  refine ⟨NNReal.sqrt (C * 3 ^ finrank ℝ V) + (eLpNorm ψ 2).toNNReal,
    fun {B K C_K A δ} hc hB hK hT ↦ ?_⟩
  have hs := tsupport_compSubConstCLM_dilate_subset hψs
  have h0 := integral_compSubConstCLM_dilate_eq_zero hψ
  have hn := sqrt_pow_mul_eLpNorm_compSubConstCLM_dilate ψ
  have hq := fun j : ℤ ↦ continuous_compSubConstCLM (𝕜 := ℂ) (|((2 : ℝ) ^ j) ^ finrank ℝ V| •
    ψ.dilate (zpow_ne_zero j two_ne_zero) : 𝓢(V, ℂ))
  obtain ⟨q, hqe⟩ : ∃ q : ℤ → V → 𝓢(V, ℂ), ∀ j x, (|((2 : ℝ) ^ j) ^ finrank ℝ V| •
    ψ.dilate (zpow_ne_zero j two_ne_zero)).compSubConstCLM ℂ x = q j x := ⟨_, fun _ _ ↦ rfl⟩
  simp only [hqe] at hC hs h0 hn hq ⊢
  have hμ (x : V) (ρ : ℝ) (hρ : 0 < ρ) : volume (closedBall x ρ) ≤
      (volume (ball (0 : V) 1)).toNNReal * ENNReal.ofReal (ρ ^ (finrank ℝ V : ℝ)) :=
    (volume.addHaar_closedBall_le_mul_rpow x ρ).trans_eq
      (by rw [ENNReal.ofReal_rpow_of_pos hρ, NNReal.coe_natCast])
  -- The cutoffs `η x r`, equal to `1` on `ball x (2 * r)`.
  obtain ⟨η, hηc, hη⟩ : ∃ η : V → ℝ → 𝓢(V, ℂ), (∀ x r, 0 < r → HasCompactSupport (η x r)) ∧
      ∀ x r, 0 < r → ∀ u ∈ ball x (2 * r), η x r u = 1 := by
    let φ : ContDiffBump (0 : V) := ⟨2, 3, two_pos, by norm_num⟩
    have h (x : V) (r : ℝ) (hr : 0 < r) :
        ∃ η : 𝓢(V, ℂ), HasCompactSupport η ∧ ∀ u ∈ ball x (2 * r), η u = 1 :=
      ⟨φ.cutoffAt x hr.ne', φ.hasCompactSupport_cutoffAt x hr.ne', fun u hu ↦
        φ.cutoffAt_eq_one_of_mem_closedBall hr
          (by rw [mul_comm]; exact ball_subset_closedBall hu)⟩
    choose! η hη using h
    exact ⟨η, fun x r hr ↦ (hη x r hr).1, fun x r hr ↦ (hη x r hr).2⟩
  have h2 (j : ℤ) : (0 : ℝ) < 2 ^ (-j) := by positivity
  obtain ⟨b, hb⟩ : ∃ b : ℤ → V → ℂ, ∀ j x,
      b j x = pairingOne B K volume x (η x (2 ^ (-j))) (q j x) := ⟨_, fun _ _ ↦ rfl⟩
  have hbη {j : ℤ} {x x₀ : V} {r : ℝ} {η' : 𝓢(V, ℂ)} (hc' : HasCompactSupport η')
      (h1 : ∀ u ∈ ball x₀ (2 * r), η' u = 1) (hs' : tsupport (q j x) ⊆ ball x₀ r) :
      b j x = pairingOne B K volume x₀ η' (q j x) :=
    (hb j x).trans (hB.pairingOne_eq_pairingOne hK hμ (hηc x _ (h2 j)) (hη x _ (h2 j)) (hs j x) hc'
      h1 hs' (h0 j x))
  -- On a ball `b j` is given by one continuous functional.
  have hloc (x₀ : V) {r : ℝ} (hr : 0 < r) : ∃ u : 𝓢(V, ℂ) →L[ℂ] ℂ,
      (∀ g : 𝓢(V, ℂ), tsupport g ⊆ ball x₀ (3 * r) →
        u g = pairingOne B K volume x₀ (η x₀ (3 * r)) g) ∧
          ∀ j, (2 : ℝ) ^ (-j) ≤ r → ∀ x ∈ ball x₀ r, b j x = u (q j x) := by
    have hr3 : 0 < 3 * r := by positivity
    obtain ⟨u, hu⟩ := hK.exists_clm_apply_eq_pairingOne_of_support_subset (hc (η x₀ (3 * r)))
      (hμ x₀) (hη x₀ _ hr3)
    refine ⟨u, fun g hg ↦ hu g ((subset_tsupport g).trans hg), fun j hj x hx ↦ ?_⟩
    have hsx : tsupport (q j x) ⊆ ball x₀ (3 * r) :=
      (hs j x).trans (ball_subset_ball' (by linarith [mem_ball.1 hx]))
    rw [hu _ ((subset_tsupport _).trans hsx)]
    exact hbη (hηc x₀ _ hr3) (hη x₀ _ hr3) hsx
  refine ⟨b, fun j ↦ continuous_iff_continuousAt.2 fun x₀ ↦ ?_, fun j x ↦ ?_,
    fun x₀ r hr s hsr ↦ ?_, hbη⟩
  · obtain ⟨u, -, hu⟩ := hloc x₀ (h2 j)
    exact (u.continuous.comp (hq j)).continuousAt.congr
      (Filter.eventually_of_mem (ball_mem_nhds x₀ (h2 j)) fun x hx ↦ (hu j le_rfl x hx).symm)
  · rw [hb]
    refine (hT (hηc x _ (h2 j)) (hη x _ (h2 j)) (hs j x) (h0 j x)).trans ?_
    rw [mul_assoc, hn, mul_comm, NNReal.coe_mul, NNReal.coe_add,
      ENNReal.coe_toNNReal_eq_toReal]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (NNReal.coe_nonneg _)) A.coe_nonneg
  obtain ⟨u, hu, hbu⟩ := hloc x₀ hr
  have hint (j : ℤ) : IntegrableOn (fun x ↦ ‖u (q j x)‖ ^ 2) (ball x₀ r) :=
    ((u.continuous.comp (hq j)).norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall x₀ r) |>.mono_set ball_subset_closedBall
  obtain ⟨w, hw⟩ : ∃ w : 𝓢'(V, ℂ), ∀ g, w g = u g :=
    ⟨toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) 𝓢(V, ℂ) ℂ u, fun _ ↦ rfl⟩
  have hsum := hC (u := w)
    (A := A * √3 ^ finrank ℝ V) hr (fun g hg hg0 ↦ by
      rw [hw, hu g hg]
      refine (hT (hηc x₀ _ (by positivity)) (hη x₀ (3 * r) (by positivity)) hg hg0).trans_eq ?_
      rw [Real.sqrt_mul (by positivity), mul_pow]
      ring) s hsr
  simp only [hw] at hsum
  calc ∑ j ∈ s, ∫⁻ x in ball x₀ r, ‖b j x‖ₑ ^ 2
    _ = ∑ j ∈ s, ENNReal.ofReal (∫ x in ball x₀ r, ‖u (q j x)‖ ^ 2) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [ofReal_integral_eq_lintegral_ofReal (hint j) (.of_forall fun _ ↦ by positivity)]
      refine setLIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_
      simp only [hbu j (hsr j hj) x hx, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    _ = ENNReal.ofReal (∑ j ∈ s, ∫ x in ball x₀ r, ‖u (q j x)‖ ^ 2) :=
      (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ by positivity).symm
    _ ≤ ENNReal.ofReal ((((NNReal.sqrt (C * 3 ^ finrank ℝ V) + (eLpNorm ψ 2).toNNReal) * A :
        ℝ≥0) : ℝ) ^ 2 * r ^ finrank ℝ V) := by
      refine ENNReal.ofReal_le_ofReal (hsum.trans ?_)
      gcongr
      calc (C : ℝ) * (A * √3 ^ finrank ℝ V) ^ 2 =
            (NNReal.sqrt (C * 3 ^ finrank ℝ V) * A : ℝ) ^ 2 := by
            rw [mul_pow, mul_pow, ← NNReal.coe_pow (NNReal.sqrt _), NNReal.sq_sqrt, ← pow_mul,
              mul_comm (finrank ℝ V), pow_mul, Real.sq_sqrt (by positivity)]
            push_cast
            ring
        _ ≤ _ := by
            push_cast
            gcongr
            exact le_add_of_nonneg_right (by positivity)
    _ = _ := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (NNReal.coe_nonneg _),
        ENNReal.ofReal_coe_nnreal]

end TauCeti
