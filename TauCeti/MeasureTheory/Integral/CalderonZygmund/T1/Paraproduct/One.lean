/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.CalderonZygmund.T1.PairingLimit
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Order.Filter.AtTopBot.Interval
import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution.ApproximateIdentity
import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution.Dilate
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff
import TauCeti.Analysis.Distribution.TemperedDistribution.Regularization
import TauCeti.MeasureTheory.Function.LpSeminorm.Support
import TauCeti.MeasureTheory.Integral.CalderonZygmund.T1.CutoffPairing
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Topology.Algebra.Support

/-!
# The paraproduct with `Π1 = T1` and `Π*1 = 0`

Write `h_j x = |2 ^ (j n)| h (2 ^ j x)` for a function `h` on a real inner product space of
dimension `n`. Let `Φ`, `ψ`, `θ` be Schwartz functions with support in the unit ball, `∫ Φ = 1`,
`∫ θ = 0` and `Φ_{j+1} ⋆ f - Φ_j ⋆ f = θ_j ⋆ (ψ_j ⋆ f)`, and let `b_j x = ⟨T1, ψ_j (· - x)⟩`. The
paraproduct of `T1` is the bilinear form `Π f g = ∑' j, ∫ b_j (Φ_j ⋆ f) (θ_j ⋆ g)`. This file proves
the two identities by which subtracting `Π` reduces the `T(1)` theorem to the case `T1 = T*1 = 0`:

* `TauCeti.HasOffDiagKernel.pairingOne_flip_eq_zero_of_hasSum`: `⟨Π*1, g⟩ = 0`.
* `TauCeti.HasOffDiagKernel.pairingOne_eq_pairingOne_of_hasSum`: `⟨Π1, g⟩ = ⟨T1, g⟩`.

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
  [MeasurableSpace V] [BorelSpace V] {B P : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ} {K L : V → V → ℂ}
  {C_K C_L : ℝ≥0} {δ δ' A A' r : ℝ} {Φ ψ θ η g : 𝓢(V, ℂ)} {b : ℤ → V → ℂ} {x₀ : V}

/-- **The adjoint of a paraproduct annihilates `1`.** Let `Φ` and `θ` have topological support in
`ball 0 1`, let `∫ θ = 0`, let `‖b j‖ ≤ A'` almost everywhere for all `j`, and write
`h_j x = |(2 ^ j) ^ dim V| h (2 ^ j x)`. Let the bilinear form `P` be
`P f g = ∑' j, ∫ b_j (Φ_j ⋆ f) (θ_j ⋆ g)`, with convergent sums, and let it have the off-diagonal
kernel `L`, a standard kernel. Let `tsupport g ⊆ ball x₀ r` and `∫ g = 0`, and let `η` have compact
support and be `1` on `ball x₀ (2 * r)`. Then the pairing of `P* 1` with `g` is zero. -/
theorem HasOffDiagKernel.pairingOne_flip_eq_zero_of_hasSum (hPL : HasOffDiagKernel P L volume)
    (hL : IsStandardKernel L (finrank ℝ V) C_L δ') (hΦs : tsupport Φ ⊆ ball 0 1)
    (hθs : tsupport θ ⊆ ball 0 1) (hθ : ∫ x, θ x = 0) (hb : ∀ j, ∀ᵐ x, ‖b j x‖ ≤ A')
    (hP : ∀ f g, HasSum (fun j : ℤ ↦ ∫ x, b j x * convolution (lsmul ℂ ℂ)
      (|((2 : ℝ) ^ j) ^ finrank ℝ V| • Φ.dilate (zpow_ne_zero j two_ne_zero)) f x *
        convolution (lsmul ℂ ℂ)
          (|((2 : ℝ) ^ j) ^ finrank ℝ V| • θ.dilate (zpow_ne_zero j two_ne_zero)) g x) (P f g))
    (hηc : HasCompactSupport η) (hη : ∀ y ∈ ball x₀ (2 * r), η y = 1)
    (hg : tsupport g ⊆ ball x₀ r) (hg0 : ∫ x, g x = 0) :
    pairingOne P.flip (fun u v ↦ L v u) volume x₀ η g = 0 := by
  have h := (hPL.flip hL.continuousOn_uncurry).hasSum_pairingOne hL.swap hθs hΦs hb
    (fun f g ↦ by simpa only [mul_right_comm, LinearMap.flip_apply] using hP g f) hηc hη hg hg0
  simp only [hθ, zero_mul] at h
  exact h.unique hasSum_zero

private theorem volume_closedBall_le (x : V) (ρ : ℝ) (hρ : 0 < ρ) :
    volume (closedBall x ρ) ≤
      (volume (ball (0 : V) 1)).toNNReal * ENNReal.ofReal (ρ ^ (finrank ℝ V : ℝ)) := by
  refine (volume.addHaar_closedBall_le_mul_rpow x ρ).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_pos hρ, NNReal.coe_natCast]

/-- The topological support of `φ_t ⋆ g` for `φ` supported in the unit ball. -/
private theorem tsupport_convolution_dilate_subset {φ : 𝓢(V, ℂ)} {ρ s t : ℝ}
    (hφ : tsupport φ ⊆ ball 0 1) (hg : tsupport g ⊆ ball 0 ρ) (ht : 0 < t) (hs : ρ + t⁻¹ < s) :
    tsupport (convolution (lsmul ℂ ℂ) (|t ^ finrank ℝ V| • φ.dilate ht.ne') g) ⊆ ball 0 s :=
  (closure_mono (support_convolution_abs_smul_dilate_subset hφ hg ht)).trans <|
    closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith))

private theorem integral_convolution_eq_zero (φ : 𝓢(V, ℂ)) (hg0 : ∫ x, g x = 0) :
    ∫ x, convolution (lsmul ℂ ℂ) φ g x = 0 := by
  simp only [convolution_apply]
  rw [MeasureTheory.integral_convolution _ φ.integrable g.integrable, hg0, map_zero]

/-- On the Schwartz functions with support in a given ball, the pairing with `T1` for one large
cutoff is a continuous functional. -/
private theorem exists_clm_apply_eq_pairingOne_zero (hBc : ∀ f, Continuous (B f))
    (hK : IsStandardKernel K (finrank ℝ V) C_K δ) {R : ℝ} (hR : 0 < R) :
    ∃ (χ : 𝓢(V, ℂ)) (u : 𝓢(V, ℂ) →L[ℂ] ℂ), HasCompactSupport χ ∧
      (∀ y ∈ ball (0 : V) (2 * R), χ y = 1) ∧
      ∀ h : 𝓢(V, ℂ), tsupport h ⊆ ball 0 R → u h = pairingOne B K volume 0 χ h := by
  let c : ContDiffBump (0 : V) := ⟨1, 2, one_pos, one_lt_two⟩
  have hR2 : 0 < 2 * R := by positivity
  have h1 (y : V) (hy : y ∈ ball (0 : V) (2 * R)) : c.cutoffAt 0 hR2.ne' y = 1 :=
    c.cutoffAt_eq_one_of_mem_closedBall hR2 (by simpa [c] using ball_subset_closedBall hy)
  obtain ⟨u, hu⟩ := hK.exists_clm_apply_eq_pairingOne_of_support_subset (B := B)
    (hBc (c.cutoffAt 0 hR2.ne')) (volume_closedBall_le 0) h1
  exact ⟨_, u, c.hasCompactSupport_cutoffAt 0 _, h1,
    fun h hh ↦ hu h ((subset_tsupport h).trans hh)⟩

/-- A continuous functional passes under the convolution. -/
private theorem integral_mul_eq_apply_convolution (u : 𝓢(V, ℂ) →L[ℂ] ℂ) {a : V → ℂ}
    {φ h : 𝓢(V, ℂ)} (ha : ∀ x ∈ Function.support h, a x = u (φ.compSubConstCLM ℂ x)) :
    ∫ x, a x * h x = u (convolution (lsmul ℂ ℂ) φ h) := by
  refine (integral_congr_ae (.of_forall fun x ↦ ?_)).trans
    (TemperedDistribution.apply_convolution_eq_integral_smul
      (toPointwiseConvergenceCLM _ _ _ _ u) φ h).symm
  by_cases hx : h x = 0
  · simp [hx]
  · simp only [ha x hx, toPointwiseConvergenceCLM_apply, smul_eq_mul]
    exact mul_comm _ _

/-- The partial sums of `⟨Π1, g⟩` telescope. -/
private theorem exists_sum_integral_mul_convolution_eq_sub (hBc : ∀ f, Continuous (B f))
    (hK : IsStandardKernel K (finrank ℝ V) C_K δ) (hΦs : tsupport Φ ⊆ ball 0 1)
    (hψs : tsupport ψ ⊆ ball 0 1) (hθs : tsupport θ ⊆ ball 0 1)
    (hrep : ∀ {c : ℝ} (hc : c ≠ 0) (f : 𝓢(V, ℂ)),
      convolution (lsmul ℂ ℂ)
          (|(2 * c) ^ finrank ℝ V| • Φ.dilate (mul_ne_zero two_ne_zero hc)) f -
        convolution (lsmul ℂ ℂ) (|c ^ finrank ℝ V| • Φ.dilate hc) f =
      convolution (lsmul ℂ ℂ) (|c ^ finrank ℝ V| • θ.dilate hc)
        (convolution (lsmul ℂ ℂ) (|c ^ finrank ℝ V| • ψ.dilate hc) f))
    (hbT : ∀ (j : ℤ) (x x₀ : V) (r : ℝ) (η : 𝓢(V, ℂ)), HasCompactSupport η →
      (∀ y ∈ ball x₀ (2 * r), η y = 1) →
      tsupport ((|((2 : ℝ) ^ j) ^ finrank ℝ V| •
        ψ.dilate (zpow_ne_zero j two_ne_zero)).compSubConstCLM ℂ x) ⊆ ball x₀ r →
      b j x = pairingOne B K volume x₀ η ((|((2 : ℝ) ^ j) ^ finrank ℝ V| •
        ψ.dilate (zpow_ne_zero j two_ne_zero)).compSubConstCLM ℂ x))
    {ρ : ℝ} (hρ : 0 < ρ) (hg : tsupport g ⊆ ball 0 ρ) (J : ℕ) :
    ∃ χ : 𝓢(V, ℂ), HasCompactSupport χ ∧
      (∀ y ∈ ball (0 : V) (2 * (ρ + 1 + 2 * 2 ^ (J : ℤ))), χ y = 1) ∧
      ∑ j ∈ Finset.Ico (-J : ℤ) J, ∫ x, b j x * convolution (lsmul ℂ ℂ)
        (|((2 : ℝ) ^ j) ^ finrank ℝ V| • θ.dilate (zpow_ne_zero j two_ne_zero)) g x =
      pairingOne B K volume 0 χ (convolution (lsmul ℂ ℂ) (|((2 : ℝ) ^ (J : ℤ)) ^ finrank ℝ V| •
        Φ.dilate (zpow_ne_zero (J : ℤ) two_ne_zero)) g) -
      pairingOne B K volume 0 χ (convolution (lsmul ℂ ℂ) (|((2 : ℝ) ^ (-J : ℤ)) ^ finrank ℝ V| •
        Φ.dilate (zpow_ne_zero (-J : ℤ) two_ne_zero)) g) := by
  have h2 (j : ℤ) : (0 : ℝ) < 2 ^ j := by positivity
  have hinv {j : ℤ} (hj : -J ≤ j) : ((2 : ℝ) ^ j)⁻¹ ≤ 2 ^ (J : ℤ) := by
    rw [← zpow_neg]
    exact zpow_le_zpow_right₀ one_le_two (by omega)
  obtain ⟨χ, u, hχc, hχ, hu⟩ := exists_clm_apply_eq_pairingOne_zero hBc hK
    (R := ρ + 1 + 2 * 2 ^ (J : ℤ)) (by positivity)
  refine ⟨χ, hχc, hχ, ?_⟩
  obtain ⟨S, hS⟩ : ∃ S : ℤ → 𝓢(V, ℂ), ∀ j, S j = convolution (lsmul ℂ ℂ)
      (|((2 : ℝ) ^ j) ^ finrank ℝ V| • Φ.dilate (zpow_ne_zero j two_ne_zero)) g :=
    ⟨_, fun _ ↦ rfl⟩
  have huS {j : ℤ} (hj : -J ≤ j) : pairingOne B K volume 0 χ (S j) = u (S j) := by
    refine (hu _ ?_).symm
    rw [hS]
    exact tsupport_convolution_dilate_subset hΦs hg (h2 j) (by linarith [hinv hj, h2 J])
  have hd {c d : ℝ} (hc : c ≠ 0) (hcd : c = d) : |c ^ finrank ℝ V| • Φ.dilate hc =
      |d ^ finrank ℝ V| • Φ.dilate (hcd ▸ hc) := by subst hcd; rfl
  have h2j (j : ℤ) : 2 * (2 : ℝ) ^ j = 2 ^ (j + 1) := by
    rw [← zpow_one_add₀ two_ne_zero, add_comm]
  have hstep (j : ℤ) := hrep (zpow_ne_zero j (two_ne_zero (α := ℝ))) g
  simp only [hd _ (h2j _), ← hS] at hstep
  have hterm {j : ℤ} (hj : -J ≤ j) : ∫ x, b j x * convolution (lsmul ℂ ℂ)
      (|((2 : ℝ) ^ j) ^ finrank ℝ V| • θ.dilate (zpow_ne_zero j two_ne_zero)) g x =
        u (S (j + 1)) - u (S j) := by
    rw [← map_sub, hstep, convolution_left_comm]
    refine integral_mul_eq_apply_convolution u fun x hx ↦ ?_
    have hx' := mem_ball_zero_iff.1 (support_convolution_abs_smul_dilate_subset hθs hg (h2 j) hx)
    have hs : tsupport ((|((2 : ℝ) ^ j) ^ finrank ℝ V| •
        ψ.dilate (zpow_ne_zero j two_ne_zero)).compSubConstCLM ℂ x) ⊆
          ball 0 (ρ + 1 + 2 * 2 ^ (J : ℤ)) := fun y hy ↦ by
      have h := mem_ball_zero_iff.1 <| tsupport_abs_smul_dilate_subset hψs (h2 j) <|
        tsupport_comp_subset_preimage _ (f := fun y : V ↦ y - x) (by fun_prop) hy
      rw [mem_ball_zero_iff]
      linarith [norm_sub_norm_le y x, hinv hj]
    rw [hu _ hs]
    exact hbT j x 0 _ χ hχc hχ hs
  rw [Finset.sum_congr rfl fun j hj ↦ hterm (Finset.mem_Ico.1 hj).1, ← hS, ← hS, huS (by omega),
    huS le_rfl]
  simpa only [neg_sub_neg] using Finset.sum_Ico_int_sub J fun j ↦ -u (S j)

/-- The `L²` seminorm of a bounded function with support in a ball. -/
private theorem toReal_eLpNorm_two_le {R M : ℝ} (hR : 0 < R) (hM0 : 0 ≤ M) {h : 𝓢(V, ℂ)}
    (hh : tsupport h ⊆ ball 0 R) (hM : ∀ x, ‖h x‖ ≤ M) :
    (eLpNorm h 2).toReal ≤ √(R ^ finrank ℝ V * volume.real (ball (0 : V) 1)) * M := by
  have h2 := eLpNorm_le_of_ae_bound_of_ae_compl_eq_zero (p := 2) (μ := volume) (s := ball 0 R)
    h.continuous.aestronglyMeasurable
    (.of_forall fun x hx ↦ image_eq_zero_of_notMem_tsupport fun h' ↦ hx (hh h')) (.of_forall hM)
  have hfin : volume (ball (0 : V) R) ^ (2 : ENNReal).toReal⁻¹ * ENNReal.ofReal M ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
      measure_ball_lt_top.ne) ENNReal.ofReal_ne_top
  refine (ENNReal.toReal_mono hfin h2).trans_eq ?_
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hM0, ← measureReal_def,
    volume.addHaar_real_ball_of_pos 0 hR, Real.sqrt_eq_rpow, ENNReal.toReal_ofNat, one_div]

/-- The two factors `√R ^ n`, from the `BMO` condition and from the `L²` seminorm, multiply to
`R ^ n`. -/
private theorem mul_sqrt_pow_mul_le {R β M x : ℝ} {n : ℕ} (hR : 0 ≤ R) (hx0 : 0 ≤ x)
    (hx : x ≤ √(R ^ n * β) * M) : A * √R ^ n * x ≤ |A| * √β * (R ^ n * M) := by
  have h1 : √R ^ n * √R ^ n = R ^ n := by rw [← mul_pow, Real.mul_self_sqrt hR]
  have h2 : √(R ^ n) = √R ^ n := by
    rw [← h1]
    exact Real.sqrt_mul_self (pow_nonneg (Real.sqrt_nonneg R) n)
  rw [Real.sqrt_mul (pow_nonneg hR n), h2] at hx
  have h3 : A * √R ^ n ≤ |A| * √R ^ n :=
    mul_le_mul_of_nonneg_right (le_abs_self A) (pow_nonneg (Real.sqrt_nonneg R) n)
  refine (mul_le_mul h3 hx hx0 (by positivity)).trans_eq ?_
  rw [← h1]
  ring

/-- The `BMO` condition on `T1` bounds its pairing with a bounded function. -/
private theorem norm_pairingOne_le_of_norm_le
    (hT : ∀ {x : V} {r : ℝ} {η g : 𝓢(V, ℂ)}, HasCompactSupport η →
      (∀ y ∈ ball x (2 * r), η y = 1) → tsupport g ⊆ ball x r → ∫ y, g y = 0 →
      ‖pairingOne B K volume x η g‖ ≤ A * √r ^ finrank ℝ V * (eLpNorm g 2).toReal)
    {R M : ℝ} (hR : 0 < R) (hM0 : 0 ≤ M) {χ h : 𝓢(V, ℂ)} (hχc : HasCompactSupport χ)
    (hχ : ∀ y ∈ ball (0 : V) (2 * R), χ y = 1) (hh : tsupport h ⊆ ball 0 R) (h0 : ∫ x, h x = 0)
    (hM : ∀ x, ‖h x‖ ≤ M) :
    ‖pairingOne B K volume 0 χ h‖ ≤
      |A| * √(volume.real (ball (0 : V) 1)) * (R ^ finrank ℝ V * M) :=
  (hT hχc hχ hh h0).trans
    (mul_sqrt_pow_mul_le hR.le ENNReal.toReal_nonneg (toReal_eLpNorm_two_le hR hM0 hh hM))

/-- The low frequencies `Φ_t ⋆ g`, `t → 0`, do not contribute to `⟨T1, g⟩`, by the `BMO` condition
on `T1`. -/
private theorem exists_norm_pairingOne_convolution_le
    (hT : ∀ {x : V} {r : ℝ} {η g : 𝓢(V, ℂ)}, HasCompactSupport η →
      (∀ y ∈ ball x (2 * r), η y = 1) → tsupport g ⊆ ball x r → ∫ y, g y = 0 →
      ‖pairingOne B K volume x η g‖ ≤ A * √r ^ finrank ℝ V * (eLpNorm g 2).toReal)
    (hΦs : tsupport Φ ⊆ ball 0 1) {ρ : ℝ} (hρ : 0 < ρ) (hg : tsupport g ⊆ ball 0 ρ)
    (hg0 : ∫ x, g x = 0) :
    ∃ D : ℝ, ∀ {t : ℝ} (ht : 0 < t), t ≤ 1 → ∀ {χ : 𝓢(V, ℂ)}, HasCompactSupport χ →
      (∀ y ∈ ball (0 : V) (2 * (ρ + 1 + 2 * t⁻¹)), χ y = 1) →
      ‖pairingOne B K volume 0 χ (convolution (lsmul ℂ ℂ)
        (|t ^ finrank ℝ V| • Φ.dilate ht.ne') g)‖ ≤ D * t := by
  obtain ⟨C, hC0, hC⟩ :=
    Φ.exists_norm_convolution_abs_smul_dilate_le_mul_pow (.of_tsupport_subset_ball hg) hg0
  refine ⟨|A| * √(volume.real (ball (0 : V) 1)) * ((ρ + 3) ^ finrank ℝ V * C),
    fun {t} ht ht1 {χ} hχc hχ ↦ ?_⟩
  have ht' : 0 < t⁻¹ := by positivity
  have hRt : (ρ + 1 + 2 * t⁻¹) * t ≤ ρ + 3 := by
    rw [add_mul, mul_assoc, inv_mul_cancel₀ ht.ne']
    linarith [mul_le_of_le_one_right (by positivity : 0 ≤ ρ + 1) ht1]
  refine (norm_pairingOne_le_of_norm_le hT (by positivity) (by positivity) hχc hχ
    (tsupport_convolution_dilate_subset hΦs hg ht (by linarith))
    (integral_convolution_eq_zero _ hg0) (hC ht)).trans ?_
  calc _ = |A| * √(volume.real (ball (0 : V) 1)) *
        (((ρ + 1 + 2 * t⁻¹) * t) ^ finrank ℝ V * C) * t := by rw [mul_pow]; ring
    _ ≤ _ := by gcongr

/-- **The paraproduct of `T1` has the same `T1`.** Write `h_j x = |(2 ^ j) ^ dim V| h (2 ^ j x)`.
Let `Φ`, `ψ`, `θ` have topological support in `ball 0 1`, let `∫ Φ = 1`, and let
`Φ_{2 c} ⋆ f - Φ_c ⋆ f = θ_c ⋆ (ψ_c ⋆ f)` for `c ≠ 0`, where `h_c x = |c ^ dim V| h (c x)`. Let the
bilinear form `B` be continuous in the second variable and have the off-diagonal kernel `K`, a
standard kernel, and let `‖⟨T1, g⟩‖ ≤ A r ^ (dim V / 2) ‖g‖₂` for all `g` of integral zero with
topological support in a ball of radius `r`. Let `b_j x`, at most `A'` in norm for almost all `x`,
be the pairing of `T1` with `ψ_j (· - x)`. Let the bilinear form `P` be
`P f g = ∑' j, ∫ b_j (Φ_j ⋆ f) (θ_j ⋆ g)`, with convergent sums, and let it have the off-diagonal
kernel `L`, a standard kernel.

Let `tsupport g ⊆ ball x₀ r` and `∫ g = 0`, and let `η` have compact support and be `1` on
`ball x₀ (2 * r)`. Then the pairings of `P 1` and of `T1` with `g` are equal. -/
theorem HasOffDiagKernel.pairingOne_eq_pairingOne_of_hasSum (hPL : HasOffDiagKernel P L volume)
    (hL : IsStandardKernel L (finrank ℝ V) C_L δ') (hBc : ∀ f, Continuous (B f))
    (hBK : HasOffDiagKernel B K volume) (hK : IsStandardKernel K (finrank ℝ V) C_K δ)
    (hT : ∀ {x : V} {r : ℝ} {η g : 𝓢(V, ℂ)}, HasCompactSupport η →
      (∀ y ∈ ball x (2 * r), η y = 1) → tsupport g ⊆ ball x r → ∫ y, g y = 0 →
      ‖pairingOne B K volume x η g‖ ≤ A * √r ^ finrank ℝ V * (eLpNorm g 2).toReal)
    (hΦs : tsupport Φ ⊆ ball 0 1) (hψs : tsupport ψ ⊆ ball 0 1) (hθs : tsupport θ ⊆ ball 0 1)
    (hΦ : ∫ x, Φ x = 1)
    (hrep : ∀ {c : ℝ} (hc : c ≠ 0) (f : 𝓢(V, ℂ)),
      convolution (lsmul ℂ ℂ)
          (|(2 * c) ^ finrank ℝ V| • Φ.dilate (mul_ne_zero two_ne_zero hc)) f -
        convolution (lsmul ℂ ℂ) (|c ^ finrank ℝ V| • Φ.dilate hc) f =
      convolution (lsmul ℂ ℂ) (|c ^ finrank ℝ V| • θ.dilate hc)
        (convolution (lsmul ℂ ℂ) (|c ^ finrank ℝ V| • ψ.dilate hc) f))
    (hb : ∀ j, ∀ᵐ x, ‖b j x‖ ≤ A')
    (hbT : ∀ (j : ℤ) (x x₀ : V) (r : ℝ) (η : 𝓢(V, ℂ)), HasCompactSupport η →
      (∀ y ∈ ball x₀ (2 * r), η y = 1) →
      tsupport ((|((2 : ℝ) ^ j) ^ finrank ℝ V| •
        ψ.dilate (zpow_ne_zero j two_ne_zero)).compSubConstCLM ℂ x) ⊆ ball x₀ r →
      b j x = pairingOne B K volume x₀ η ((|((2 : ℝ) ^ j) ^ finrank ℝ V| •
        ψ.dilate (zpow_ne_zero j two_ne_zero)).compSubConstCLM ℂ x))
    (hP : ∀ f g, HasSum (fun j : ℤ ↦ ∫ x, b j x * convolution (lsmul ℂ ℂ)
      (|((2 : ℝ) ^ j) ^ finrank ℝ V| • Φ.dilate (zpow_ne_zero j two_ne_zero)) f x *
        convolution (lsmul ℂ ℂ)
          (|((2 : ℝ) ^ j) ^ finrank ℝ V| • θ.dilate (zpow_ne_zero j two_ne_zero)) g x) (P f g))
    (hηc : HasCompactSupport η) (hη : ∀ y ∈ ball x₀ (2 * r), η y = 1)
    (hg : tsupport g ⊆ ball x₀ r) (hg0 : ∫ x, g x = 0) :
    pairingOne P L volume x₀ η g = pairingOne B K volume x₀ η g := by
  have hgc : HasCompactSupport g := .of_tsupport_subset_ball hg
  obtain ⟨ρ, hρ, hgρ⟩ := hgc.isCompact.isBounded.subset_ball_lt 0 0
  have hsum := hPL.hasSum_pairingOne hL hΦs hθs hb hP hηc hη hg hg0
  simp only [hΦ, one_mul] at hsum
  have hlim : Tendsto (fun J : ℕ ↦ ∑ j ∈ Finset.Ico (-J : ℤ) J, ∫ x, b j x *
      convolution (lsmul ℂ ℂ) (|((2 : ℝ) ^ j) ^ finrank ℝ V| •
        θ.dilate (zpow_ne_zero j two_ne_zero)) g x) atTop (𝓝 (pairingOne P L volume x₀ η g)) :=
    hsum.comp Finset.tendsto_Ico_neg
  choose χ hχc hχ hsub using
    exists_sum_integral_mul_convolution_eq_sub hBc hK hΦs hψs hθs hrep hbT hρ hgρ
  obtain ⟨D, hD⟩ := exists_norm_pairingOne_convolution_le hT hΦs hρ hgρ hg0
  obtain ⟨χ₁, u, hχ₁c, hχ₁, hu⟩ := exists_clm_apply_eq_pairingOne_zero hBc hK
    (R := ρ + 2) (by positivity)
  have hpow : Tendsto (fun J : ℕ ↦ (2 : ℝ) ^ (J : ℤ)) atTop atTop := by
    simpa using tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))
  -- The high frequencies: one functional and one cutoff serve all `J`.
  have hhigh := (u.continuous.tendsto g).comp (tendsto_convolution_dilate hΦ g
    (fun J : ℕ ↦ zpow_ne_zero (J : ℤ) two_ne_zero)
    (hpow.mono_right IsOrderBornology.atTop_le_cobounded))
  rw [hu g (hgρ.trans (ball_subset_ball (by linarith))),
    ← hBK.pairingOne_eq_pairingOne hK volume_closedBall_le hηc hη hg hχ₁c hχ₁
      (hgρ.trans (ball_subset_ball (by linarith))) hg0] at hhigh
  have hlow : Tendsto (fun J : ℕ ↦ pairingOne B K volume 0 (χ J) (convolution (lsmul ℂ ℂ)
      (|((2 : ℝ) ^ (-J : ℤ)) ^ finrank ℝ V| • Φ.dilate (zpow_ne_zero (-J : ℤ) two_ne_zero)) g))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun J ↦ hD (t := 2 ^ (-J : ℤ)) (by positivity)
      (zpow_le_one_of_nonpos₀ one_le_two (by omega)) (hχc J)
      (by simpa only [zpow_neg, inv_inv] using hχ J)) ?_
    simpa only [zpow_neg, mul_zero, Pi.inv_apply] using hpow.inv_tendsto_atTop.const_mul D
  refine tendsto_nhds_unique hlim (((hhigh.sub hlow).congr fun J ↦ ?_).trans_eq
    (by rw [sub_zero]))
  have h1 : ((2 : ℝ) ^ (J : ℤ))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_zpow₀ one_le_two (by omega))
  have h2 : (0 : ℝ) < 2 ^ (J : ℤ) := by positivity
  have hs := tsupport_convolution_dilate_subset hΦs hgρ h2 (s := ρ + 2) (by linarith)
  rw [hsub J, Function.comp_apply, hu _ hs]
  exact congrArg (· - _) (hBK.pairingOne_eq_pairingOne hK volume_closedBall_le hχ₁c hχ₁ hs
    (hχc J) (hχ J) (tsupport_convolution_dilate_subset hΦs hgρ h2 (by linarith))
    (integral_convolution_eq_zero _ hg0))

end TauCeti
