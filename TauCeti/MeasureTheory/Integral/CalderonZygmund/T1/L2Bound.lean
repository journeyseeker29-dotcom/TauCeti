/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.CalderonZygmund.T1.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff
import TauCeti.Analysis.Distribution.SchwartzSpace.ReproducingFormula
import TauCeti.Analysis.Fourier.LittlewoodPaley.Paraproduct
import TauCeti.MeasureTheory.Integral.CalderonZygmund.T1.Cancellative
import TauCeti.MeasureTheory.Integral.CalderonZygmund.T1.Paraproduct.Kernel
import TauCeti.MeasureTheory.Integral.CalderonZygmund.T1.Paraproduct.One
import TauCeti.MeasureTheory.Integral.CalderonZygmund.T1.Paraproduct.Symbol
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Topology.Algebra.Support

/-!
# The `T(1)` theorem

Let `B f g = ⟨T f, g⟩` be a separately continuous bilinear form on the Schwartz functions of a real
inner product space of finite dimension `n`, with an off-diagonal kernel that is a standard kernel.
This file proves the sufficiency part of the theorem of David and Journé: if `B` has the weak
boundedness property and `T1` and `T*1` satisfy the testing condition
`‖⟨T1, g⟩‖ ≤ A * r ^ (n / 2) * ‖g‖₂` for all `g` of integral zero supported in a ball of radius `r`,
then `B` is bounded on `L²`. The testing condition says that the functional `g ↦ ⟨T1, g⟩` is bounded
by `A`, up to a constant that depends on `n`, on the `L²` atoms of the Hardy space `H¹`.

The proof subtracts from `B` two dyadic paraproducts: one with the symbol `T1`, and the transpose of
one with the symbol `T*1`. The difference satisfies the hypotheses of the case `T1 = T*1 = 0`
(`TauCeti.exists_norm_apply_le_mul_eLpNorm_two`).

* `TauCeti.IsStandardKernel.pairingOne_sub`: the pairing with `T1` is additive in the form and its
  kernel, stated for differences.
* `TauCeti.exists_norm_apply_le_mul_eLpNorm_two_of_norm_pairingOne_le`: the `T(1)` theorem.

## References

* G. David and J.-L. Journé, *A boundedness criterion for generalized Calderón–Zygmund
  operators*, Ann. of Math. 120 (1984), 371–397.
-/

public section

open ContinuousLinearMap Filter MeasureTheory Metric Module SchwartzMap
open scoped NNReal Topology

namespace TauCeti

/-- **The pairing with `T1` of a difference.** Let `K₁` and `K₂` be standard kernels with the same
growth exponent `n`, let `μ (closedBall x₀ ρ) ≤ A ρⁿ` for all `ρ > 0`, let the cutoff `η` be `1` on
`ball x₀ (2 * r)`, and let `tsupport g ⊆ ball x₀ r`. Then the pairing `TauCeti.pairingOne`
of `B₁ - B₂` and `K₁ - K₂` is the difference of the two pairings. -/
theorem IsStandardKernel.pairingOne_sub {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [OpensMeasurableSpace V] [SecondCountableTopology V]
    {B₁ B₂ : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ} {K₁ K₂ : V → V → ℂ} {μ : Measure V}
    {n δ₁ δ₂ r : ℝ} {C₁ C₂ A : ℝ≥0} {x₀ : V} {η g : 𝓢(V, ℂ)} (h₁ : IsStandardKernel K₁ n C₁ δ₁)
    (h₂ : IsStandardKernel K₂ n C₂ δ₂)
    (hμ : ∀ ρ, 0 < ρ → μ (closedBall x₀ ρ) ≤ A * ENNReal.ofReal (ρ ^ n))
    (hη : ∀ y ∈ ball x₀ (2 * r), η y = 1) (hgs : tsupport g ⊆ ball x₀ r) :
    pairingOne (B₁ - B₂) (K₁ - K₂) μ x₀ η g =
      pairingOne B₁ K₁ μ x₀ η g - pairingOne B₂ K₂ μ x₀ η g := by
  have : IsLocallyFiniteMeasure μ := ⟨fun x ↦ ⟨closedBall x₀ (dist x x₀ + 1),
    closedBall_mem_nhds_of_mem (mem_ball.2 (lt_add_one _)),
    (hμ _ (by positivity)).trans_lt (by finiteness)⟩⟩
  have hr : μ (ball x₀ r) < ⊤ := (measure_mono (ball_subset_closedBall.trans
    (closedBall_subset_closedBall (by linarith [le_abs_self r])))).trans_lt
      ((hμ (|r| + 1) (by positivity)).trans_lt (by finiteness))
  have hg0 (x : V) (hx : x ∉ ball x₀ r) : g x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (hgs h)
  have hg : Integrable g μ := (IntegrableOn.of_bound hr g.continuous.aestronglyMeasurable _
    (.of_forall (g.norm_le_seminorm ℝ))).integrable_of_forall_notMem_eq_zero hg0
  have hi {K : V → V → ℂ} {C : ℝ≥0} {δ : ℝ} (hK : IsStandardKernel K n C δ) :
      Integrable (fun p : V × V ↦ (K p.1 p.2 - K x₀ p.2) * (1 - η p.2) * g p.1) (μ.prod μ) :=
    hK.integrable_prod_sub_mul_mul (w := fun y ↦ 1 - η y) hμ (by fun_prop)
      (.of_forall fun y ↦ (norm_sub_le _ _).trans (add_le_add_right (η.norm_le_seminorm ℝ y) _))
      (.of_forall fun y hy ↦ by simp [hη y hy]) hg
      (.of_forall hg0)
  rw [pairingOne_def, pairingOne_def, pairingOne_def, add_sub_add_comm,
    ← integral_integral_sub (hi h₁) (hi h₂), LinearMap.sub_apply, LinearMap.sub_apply]
  congr 1
  refine integral_congr_ae (.of_forall fun x ↦ integral_congr_ae (.of_forall fun y ↦ ?_))
  simp only [Pi.sub_apply]
  ring

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Balls have measure `O(ρ ^ n)`. -/
private theorem volume_closedBall_le (x : V) (ρ : ℝ) (hρ : 0 < ρ) : volume (closedBall x ρ) ≤
    (volume (ball (0 : V) 1)).toNNReal * ENNReal.ofReal (ρ ^ (finrank ℝ V : ℝ)) :=
  (volume.addHaar_closedBall_le_mul_rpow x ρ).trans_eq
    (by rw [ENNReal.ofReal_rpow_of_pos hρ, NNReal.coe_natCast])

/-- A bilinear form on Schwartz functions bounded by the `L²` norms is separately continuous. -/
private theorem continuous_of_norm_apply_le {P : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ} {c : ℝ}
    (h : ∀ f g, ‖P f g‖ ≤ c * (eLpNorm f 2).toReal * (eLpNorm g 2).toReal) :
    (∀ g, Continuous fun f ↦ P f g) ∧ ∀ f, Continuous (P f) := by
  have key {T : 𝓢(V, ℂ) →ₗ[ℂ] ℂ} {c : ℝ} (hT : ∀ f, ‖T f‖ ≤ c * (eLpNorm f 2).toReal) :
      Continuous T := by
    have h0 := (continuous_const (y := c)).mul
      (continuous_toLp (E := V) (F := ℂ) (p := 2) (μ := volume)).norm |>.tendsto 0
    simp only [norm_toLp] at h0
    refine continuous_of_continuousAt_zero T ?_
    rw [ContinuousAt, map_zero]
    exact squeeze_zero_norm hT (by simpa using h0)
  refine ⟨fun g ↦ (key (T := P.flip g) (c := c * (eLpNorm g 2).toReal) fun f ↦ ?_).congr
    fun f ↦ LinearMap.flip_apply P f g, fun f ↦ key (h f)⟩
  rw [LinearMap.flip_apply]
  exact (h f g).trans_eq (by ring)

/-- In dimension `0` every weakly bounded form is bounded on `L²`. -/
private theorem exists_norm_apply_le_of_subsingleton [Subsingleton V] :
    ∃ D : ℝ≥0, ∀ {B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ} {N : ℕ} {C_W : ℝ},
      HasWeakBoundedness B N C_W → ∀ f g : 𝓢(V, ℂ),
        ‖B f g‖ ≤ D * C_W * (eLpNorm f 2).toReal * (eLpNorm g 2).toReal := by
  obtain ⟨s, hs, hn⟩ : ∃ s : ℝ, 0 < s ∧ ∀ f : 𝓢(V, ℂ), (eLpNorm f 2).toReal = ‖f 0‖ * s := by
    refine ⟨(volume (Set.univ : Set V) ^ (1 / (2 : ENNReal).toReal)).toReal, ENNReal.toReal_pos
      (ENNReal.rpow_pos (isOpen_univ.measure_pos volume Set.univ_nonempty)
        (measure_ne_top _ _)).ne'
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _)), fun f ↦ ?_⟩
    have h : ⇑f = fun _ ↦ f 0 := funext fun x ↦ congrArg f (Subsingleton.elim x 0)
    refine (congrArg (fun u : V → ℂ ↦ (eLpNorm u 2 volume).toReal) h).trans ?_
    beta_reduce
    rw [eLpNorm_const _ two_ne_zero (NeZero.ne _), ENNReal.toReal_mul, toReal_eNorm]
  -- Every function is a multiple of the constant `1`, a normalized bump.
  obtain ⟨e, he⟩ : ∃ e : 𝓢(V, ℂ), ∀ x, e x = 1 :=
    ⟨(⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump (0 : V)).cutoffAt 0 one_ne_zero, fun x ↦ by
      rw [Subsingleton.elim x 0, ContDiffBump.cutoffAt_self]⟩
  have hbump (N : ℕ) : IsNormalizedBump e N 0 1 := by
    refine ⟨one_pos, fun x _ ↦ by simp [Subsingleton.elim x 0], fun k _ x ↦ ?_⟩
    rw [one_zpow, funext he]
    obtain rfl | hk := eq_or_ne k 0
    · simp
    · simp [iteratedFDeriv_const_of_ne hk]
  have hf (f : 𝓢(V, ℂ)) : f = f 0 • e := by
    ext x
    rw [SchwartzMap.smul_apply, he, smul_eq_mul, mul_one, Subsingleton.elim x 0]
  obtain ⟨D, hD⟩ : ∃ D : ℝ≥0, (D : ℝ) = (s * s)⁻¹ :=
    ⟨(s * s)⁻¹.toNNReal, Real.coe_toNNReal _ (by positivity)⟩
  refine ⟨D, fun {B N C_W} hW f g ↦ ?_⟩
  have h := hW.norm_le 0 1 e e (hbump N) (hbump N)
  rw [one_pow, mul_one] at h
  have hB : ‖B f g‖ = ‖f 0‖ * ‖g 0‖ * ‖B e e‖ := by
    conv_lhs => rw [hf f, hf g]
    simp only [map_smul, LinearMap.smul_apply, norm_smul]
    ring
  rw [hB, hn, hn, hD]
  calc ‖f 0‖ * ‖g 0‖ * ‖B e e‖ ≤ ‖f 0‖ * ‖g 0‖ * C_W := by gcongr
    _ = _ := by field_simp

/-- **The paraproduct with the symbol `T1`.** There is a constant `C`, depending only on `V`, with
the following property. If `B` has a standard kernel and satisfies the testing condition for `T1`
with constant `A`, there is a form `P` that is bounded on `L²` by `C * A` and has an off-diagonal
kernel `L`, standard with constant `C * A` and exponent `1`, such that `P1 = T1` and `P*1 = 0`. -/
private theorem exists_paraproduct_pairingOne_eq :
    ∃ C : ℝ≥0, ∀ {B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ} {K : V → V → ℂ} {C_K A : ℝ≥0} {δ : ℝ},
      (∀ f, Continuous (B f)) → HasOffDiagKernel B K volume →
      IsStandardKernel K (finrank ℝ V) C_K δ →
      (∀ {x r} {η g : 𝓢(V, ℂ)}, HasCompactSupport η → (∀ u ∈ ball x (2 * r), η u = 1) →
        tsupport g ⊆ ball x r → ∫ u, g u = 0 →
          ‖pairingOne B K volume x η g‖ ≤ A * √r ^ finrank ℝ V * (eLpNorm g 2).toReal) →
      ∃ (P : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ) (L : V → V → ℂ),
        (∀ f g, ‖P f g‖ ≤ C * A * (eLpNorm f 2).toReal * (eLpNorm g 2).toReal) ∧
        HasOffDiagKernel P L volume ∧ IsStandardKernel L (finrank ℝ V) (C * A) 1 ∧
        ∀ {x r} {η g : 𝓢(V, ℂ)}, HasCompactSupport η → (∀ u ∈ ball x (2 * r), η u = 1) →
          tsupport g ⊆ ball x r → ∫ u, g u = 0 →
            pairingOne P L volume x η g = pairingOne B K volume x η g ∧
              pairingOne P.flip (fun u v ↦ L v u) volume x η g = 0 := by
  obtain ⟨Φ, ψ, θ, hΦs, hψs, hθs, hΦ, hψ, hθ, hrep⟩ :=
    exists_convolution_dilate_two_mul_sub_eq (E := V) (F := ℂ) one_pos
  have hΦc : HasCompactSupport Φ := .of_tsupport_subset_ball hΦs
  have hθc : HasCompactSupport θ := .of_tsupport_subset_ball hθs
  obtain ⟨C₁, hC₁⟩ := exists_dyadic_symbol_of_norm_pairingOne_le hψs hψ
  obtain ⟨C₂, hC₂⟩ := exists_linearMap_hasSum_paraproduct_and_norm_le hΦc hθ
  obtain ⟨C₃, hC₃⟩ := hΦc.exists_isStandardKernel_tsum_integral_mul_dilate hθc volume
  refine ⟨max C₂ C₃ * C₁, fun {B K C_K A δ} hc hB hK hT ↦ ?_⟩
  obtain ⟨b, hb, hbA, hbC, hbη⟩ := hC₁ hc hB hK hT
  have hbm (j : ℤ) : AEStronglyMeasurable (b j) := (hb j).aestronglyMeasurable
  have hbA' (j : ℤ) : ∀ᵐ x, ‖b j x‖ ≤ (C₁ * A : ℝ≥0) := .of_forall (hbA j)
  obtain ⟨P, hP, hPn⟩ := hC₂ hbm hbC
  have hL := hC₃ hbm hbA'
  have hPL := hΦc.hasOffDiagKernel_of_hasSum_integral_mul_convolution hθc hbm hbA' hP
  have hle {C : ℝ≥0} (hC : C ≤ max C₂ C₃) : C * (C₁ * A) ≤ max C₂ C₃ * C₁ * A := by
    rw [mul_assoc]
    gcongr
  refine ⟨P, _, fun f g ↦ (hPn f g).trans ?_, hPL, hL.mono (hle (le_max_right _ _)),
    fun hη hη1 hg hg0 ↦ ⟨?_, ?_⟩⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hle (le_max_left _ _)) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
  · exact hPL.pairingOne_eq_pairingOne_of_hasSum hL hc hB hK hT hΦs hψs hθs hΦ hrep hbA
      (fun j x x₀ r η h₁ h₂ h₃ ↦ hbη h₁ h₂ h₃) hP hη hη1 hg hg0
  · exact hPL.pairingOne_flip_eq_zero_of_hasSum hL hΦs hθs hθ hbA hP hη hη1 hg hg0

/-- If `P1 = T1` and `Q*1 = 0`, then `S1 = 0` for the form `S = B - P - Q.flip`. -/
private theorem pairingOne_sub_sub_flip_eq_zero {B P Q : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ}
    {K L M : V → V → ℂ} {C_K C_L C_M : ℝ≥0} {δ δ₁ δ₂ r : ℝ} {x : V} {η g : 𝓢(V, ℂ)}
    (hK : IsStandardKernel K (finrank ℝ V) C_K δ) (hL : IsStandardKernel L (finrank ℝ V) C_L δ₁)
    (hM : IsStandardKernel M (finrank ℝ V) C_M δ₂) (hη : ∀ u ∈ ball x (2 * r), η u = 1)
    (hg : tsupport g ⊆ ball x r)
    (hP : pairingOne P L volume x η g = pairingOne B K volume x η g)
    (hQ : pairingOne Q.flip (fun u v ↦ M v u) volume x η g = 0) :
    pairingOne (B - P - Q.flip) (K - L - fun u v ↦ M v u) volume x η g = 0 := by
  have h0 := lt_min hK.exponent_pos hL.exponent_pos
  rw [((hK.mono_exponent h0 (min_le_left _ _)).sub
      (hL.mono_exponent h0 (min_le_right _ _))).pairingOne_sub hM.swap (volume_closedBall_le x) hη hg,
    hK.pairingOne_sub hL (volume_closedBall_le x) hη hg, hP, hQ, sub_zero,
    sub_self (pairingOne B K volume x η g)]

/-- **The `T(1)` theorem**, sufficiency. Let `V` be a real inner product space of dimension `n`.
There is `D`, depending on `V`, `δ` and `N`, with the following property. Let the bilinear form
`B f g = ⟨T f, g⟩` on Schwartz functions be continuous in each variable, have the off-diagonal
kernel `K`, a standard kernel with constant `C_K` and exponent `δ`, and be weakly bounded of order
`N` with constant `C_W`. Suppose that `‖⟨T1, g⟩‖ ≤ A * √r ^ n * ‖g‖₂` and
`‖⟨T*1, g⟩‖ ≤ A' * √r ^ n * ‖g‖₂` for all `g` of integral zero with topological support in a ball of
radius `r`. Then `‖B f g‖ ≤ D * (C_K + C_W + A + A') * ‖f‖₂ * ‖g‖₂` for all Schwartz functions `f`
and `g`. -/
theorem exists_norm_apply_le_mul_eLpNorm_two_of_norm_pairingOne_le (δ : ℝ) (N : ℕ) :
    ∃ D : ℝ≥0, ∀ {B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ} {K : V → V → ℂ} {C_K A A' : ℝ≥0} {C_W : ℝ},
      (∀ g, Continuous fun f ↦ B f g) → (∀ f, Continuous (B f)) →
      HasOffDiagKernel B K volume → IsStandardKernel K (finrank ℝ V) C_K δ →
      HasWeakBoundedness B N C_W →
      (∀ {x r} {η g : 𝓢(V, ℂ)}, HasCompactSupport η → (∀ u ∈ ball x (2 * r), η u = 1) →
        tsupport g ⊆ ball x r → ∫ u, g u = 0 →
          ‖pairingOne B K volume x η g‖ ≤ A * √r ^ finrank ℝ V * (eLpNorm g 2).toReal) →
      (∀ {x r} {η g : 𝓢(V, ℂ)}, HasCompactSupport η → (∀ u ∈ ball x (2 * r), η u = 1) →
        tsupport g ⊆ ball x r → ∫ u, g u = 0 → ‖pairingOne B.flip (fun u v ↦ K v u) volume x η g‖ ≤
          A' * √r ^ finrank ℝ V * (eLpNorm g 2).toReal) →
      ∀ f g : 𝓢(V, ℂ), ‖B f g‖ ≤
        D * (C_K + C_W + A + A') * (eLpNorm f 2).toReal * (eLpNorm g 2).toReal := by
  obtain hV | hV := subsingleton_or_nontrivial V
  · obtain ⟨D, hD⟩ := exists_norm_apply_le_of_subsingleton (V := V)
    refine ⟨D, fun {B K C_K A A' C_W} _ _ _ _ hW _ _ f g ↦ (hD hW f g).trans ?_⟩
    gcongr
    linarith [C_K.coe_nonneg, A.coe_nonneg, A'.coe_nonneg]
  obtain ⟨D, hD⟩ := exists_norm_apply_le_mul_eLpNorm_two (V := V) (min δ 1) N
  obtain ⟨C, hC⟩ := exists_paraproduct_pairingOne_eq (V := V)
  obtain ⟨ω, hω⟩ : ∃ ω : ℝ≥0, (ω : ℝ) = volume.real (ball (0 : V) 1) :=
    ⟨_, Real.coe_toNNReal _ measureReal_nonneg⟩
  refine ⟨D * (1 + C + C * ω) + C, fun {B K C_K A A' C_W} hc₁ hc₂ hB hK hW hT hT' f g ↦ ?_⟩
  obtain ⟨P, L, hP, hPL, hL, hP1⟩ := hC hc₂ hB hK hT
  obtain ⟨Q, M, hQ, hQM, hM, hQ1⟩ := hC (B := B.flip)
    (fun g ↦ (hc₁ g).congr fun f ↦ (LinearMap.flip_apply B f g).symm)
    (hB.flip hK.continuousOn_uncurry) hK.swap hT'
  have hPc := continuous_of_norm_apply_le hP
  have hQc := continuous_of_norm_apply_le hQ
  have h0 : 0 < min δ 1 := lt_min hK.exponent_pos one_pos
  have hKL := (hK.mono_exponent h0 (min_le_left _ _)).sub (hL.mono_exponent h0 (min_le_right _ _))
  -- The form `S = B - P - Q.flip` satisfies `S1 = S*1 = 0`.
  have hS := hD (B := B - P - Q.flip) (K := K - L - fun u v ↦ M v u)
    (fun g ↦ (((hc₁ g).sub (hPc.1 g)).sub (hQc.2 g)).congr fun f ↦ by
      simp only [LinearMap.sub_apply, LinearMap.flip_apply])
    (fun f ↦ (((hc₂ f).sub (hPc.2 f)).sub (hQc.1 f)).congr fun g ↦ by
      simp only [LinearMap.sub_apply, LinearMap.flip_apply])
    ((hB.sub hPL hK.continuousOn_uncurry hL.continuousOn_uncurry).sub
      (hQM.flip hM.continuousOn_uncurry) hKL.continuousOn_uncurry hM.swap.continuousOn_uncurry)
    (hKL.sub (hM.swap.mono_exponent h0 (min_le_right _ _)))
    ((hW.sub (.of_norm_le_mul_eLpNorm_two volume hP N)).sub
      (HasWeakBoundedness.of_norm_le_mul_eLpNorm_two volume hQ N).flip)
    (fun hη hη1 hg hg0 ↦ pairingOne_sub_sub_flip_eq_zero hK hL hM hη1 hg (hP1 hη hη1 hg hg0).1
      (hQ1 hη hη1 hg hg0).2)
    (fun hη hη1 hg hg0 ↦ by
      have h : (B - P - Q.flip).flip = B.flip - Q - P.flip := LinearMap.ext₂ fun f g ↦ by
        simp only [LinearMap.sub_apply, LinearMap.flip_apply, sub_right_comm]
      have h' : (fun u v ↦ (K - L - fun u v ↦ M v u) v u) =
          (fun u v ↦ K v u) - M - fun u v ↦ L v u :=
        funext₂ fun u v ↦ by simp only [Pi.sub_apply, sub_right_comm]
      rw [h, h']
      exact pairingOne_sub_sub_flip_eq_zero hK.swap hM hL hη1 hg (hQ1 hη hη1 hg hg0).1
        (hP1 hη hη1 hg hg0).2) f g
  have hsplit : B f g = (B - P - Q.flip) f g + P f g + Q g f := by
    simp only [LinearMap.sub_apply, LinearMap.flip_apply]
    ring
  have hbd := norm_add₃_le.trans (add_le_add (add_le_add hS (hP f g)) (hQ g f))
  rw [← hsplit, ← hω] at hbd
  refine hbd.trans ?_
  have hW0 := hW.nonneg
  have hpos : 0 ≤ ((D * (C + C * ω) + C) * (C_K + C_W) + D * (A + A')) *
      ((eLpNorm f 2).toReal * (eLpNorm g 2).toReal) := by positivity
  push_cast at hbd ⊢
  linarith

end TauCeti
