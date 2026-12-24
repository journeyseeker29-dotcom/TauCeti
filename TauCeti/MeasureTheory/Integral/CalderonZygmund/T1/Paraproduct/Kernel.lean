/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.Convolution
public import TauCeti.Analysis.Distribution.SchwartzSpace.Dilation
public import TauCeti.MeasureTheory.Integral.CalderonZygmund.StandardKernel
public import TauCeti.MeasureTheory.Integral.CalderonZygmund.T1.Basic
import TauCeti.Analysis.SpecificLimits.DyadicSum.TwoSided
import TauCeti.MeasureTheory.Integral.CalderonZygmund.StandardKernel.ScaleSum
import TauCeti.Topology.Algebra.Support.Prod

/-!
# The kernel of a dyadic paraproduct

Let `Φ` and `θ` be Schwartz functions on a space `V` of dimension `n`, let
`g_j x = |(2 ^ j) ^ n| * g (2 ^ j x)`, and let `b j`, `j ∈ ℤ`, be functions on `V` bounded by `A`.
The dyadic paraproduct `P f g = ∑ j, ∫ x, b j x * (Φ_j ⋆ f) x * (θ_j ⋆ g) x` has the kernel
`L z y = ∑ j, ∫ x, b j x * Φ_j (x - y) * θ_j (x - z)`.

## Main results

* `SchwartzMap.exists_isStandardKernel_tsum_integral_mul_dilate`: `L` is a standard kernel of
  growth exponent `n` and smoothness exponent `1`, with constant `C * A`.
* `SchwartzMap.hasOffDiagKernel_of_hasSum_integral_mul_convolution`: `L` is the off-diagonal
  kernel of `P`.

## References

* G. David, J.-L. Journé, *A boundedness criterion for generalized Calderón–Zygmund operators*,
  Ann. of Math. 120 (1984), 371–397.
* E. M. Stein, *Harmonic Analysis*, Princeton University Press, 1993, Ch. VII, §3.
-/

public section

open ContinuousLinearMap MeasureTheory Metric Module SchwartzMap
open scoped NNReal

namespace TauCeti

/-- Decay of order `N` in `a` gives decay in `d ≤ 2 * (a + r)`, with a factor growing in `r`. -/
private theorem le_mul_inv_one_add_pow_mul {S F a r d : ℝ} {N : ℕ} (hS : (1 + a) ^ N * F ≤ S)
    (hF : 0 ≤ F) (ha : 0 ≤ a) (hr : 0 ≤ r) (hd : 0 ≤ d) (h : d ≤ 2 * (a + r)) :
    F ≤ 2 ^ N * S * ((1 + d) ^ N)⁻¹ * (1 + r) ^ N := by
  have h₁ : 1 + d ≤ 2 * ((1 + a) * (1 + r)) := by nlinarith [mul_nonneg ha hr]
  have h₂ : (1 + d) ^ N ≤ 2 ^ N * ((1 + a) ^ N * (1 + r) ^ N) := by
    rw [← mul_pow, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h₁ N
  rw [mul_right_comm, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc F * (1 + d) ^ N ≤ F * (2 ^ N * ((1 + a) ^ N * (1 + r) ^ N)) :=
        mul_le_mul_of_nonneg_left h₂ hF
    _ = 2 ^ N * ((1 + a) ^ N * F) * (1 + r) ^ N := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS (by positivity))
        (by positivity)

/-- If `‖b‖ ≤ A` almost everywhere and `‖h‖ ≤ M w`, then `∫ b h k` is at most `A M ∫ w ‖k‖`. -/
private theorem norm_integral_mul_mul_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {b h k : X → ℂ} {w : X → ℝ} {A M : ℝ} (hb : ∀ᵐ x ∂μ, ‖b x‖ ≤ A) (hh : ∀ x, ‖h x‖ ≤ M * w x)
    (hk : Integrable (fun x ↦ w x * ‖k x‖) μ) :
    ‖∫ x, b x * h x * k x ∂μ‖ ≤ A * M * ∫ x, w x * ‖k x‖ ∂μ := by
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hk.const_mul _) (hb.mono fun x hx ↦ ?_)
  rw [norm_mul, norm_mul]
  calc ‖b x‖ * ‖h x‖ * ‖k x‖ ≤ A * (M * w x) * ‖k x‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul hx (hh x) (norm_nonneg _) ((norm_nonneg _).trans hx)) (norm_nonneg _)
    _ = _ := by ring

section Kernel

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Size and smoothness of `φ x = |c ^ dim V| * Φ (c x)`, `c > 0`, at `x - y`, as decay in the
distance of `y` to any third point `z`, with a factor growing in the distance of `x` to `z`. -/
private theorem exists_norm_dilate_sub_le (Φ : 𝓢(V, ℂ)) (N : ℕ) :
    ∃ S : ℝ≥0, ∀ {c : ℝ} (hc : 0 < c) (x y z : V),
      letI φ : 𝓢(V, ℂ) := |c ^ finrank ℝ V| • Φ.dilate hc.ne'
      ‖φ (x - y)‖ ≤
          S * c ^ finrank ℝ V * ((1 + c * dist z y) ^ N)⁻¹ * (1 + c * dist x z) ^ N ∧
        ∀ y', 2 * dist y y' < dist z y → ‖φ (x - y) - φ (x - y')‖ ≤ S * dist y y' *
          c ^ (finrank ℝ V + 1) * ((1 + c * dist z y) ^ N)⁻¹ * (1 + c * dist x z) ^ N := by
  obtain ⟨S, hS⟩ : ∃ S : ℝ≥0, ∀ i ≤ 1, ∀ u, (1 + ‖u‖) ^ N * ‖iteratedFDeriv ℝ i Φ u‖ ≤ S :=
    ⟨_, fun i hi u ↦ (one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (N, 1)) le_rfl hi Φ u).trans
      (Real.le_coe_toNNReal _)⟩
  refine ⟨2 ^ N * S, fun {c} hc x y z ↦ ?_⟩
  have hcn : 0 < c ^ finrank ℝ V := pow_pos hc _
  have hφ (u : V) : (|c ^ finrank ℝ V| • Φ.dilate hc.ne' : 𝓢(V, ℂ)) u =
      c ^ finrank ℝ V • Φ (c • u) := by
    rw [_root_.smul_apply, dilate_apply, abs_of_pos hcn]
  have hd (p q : V) : 0 ≤ c * dist p q := mul_nonneg hc.le dist_nonneg
  have hzy : c * dist z y ≤ ‖c • (x - y)‖ + c * dist x z := by
    rw [norm_smul, Real.norm_of_nonneg hc.le, ← dist_eq_norm, ← mul_add]
    exact mul_le_mul_of_nonneg_left ((dist_triangle_left z y x).trans_eq (add_comm _ _)) hc.le
  simp only [hφ]
  refine ⟨?_, fun y' hy ↦ ?_⟩
  · have h := le_mul_inv_one_add_pow_mul (r := c * dist x z) (d := c * dist z y)
      (by simpa only [norm_iteratedFDeriv_zero] using hS 0 zero_le_one (c • (x - y)))
      (norm_nonneg _) (norm_nonneg _) (hd x z) (hd z y) (by linarith [hd z y])
    rw [norm_smul, Real.norm_of_nonneg hcn.le]
    refine (mul_le_mul_of_nonneg_left h hcn.le).trans_eq ?_
    push_cast
    ring
  -- On the ball around `c (x - y)` that contains `c (x - y')`, the derivative of `Φ` decays.
  have hy' := mul_lt_mul_of_pos_left hy hc
  have hb : ∀ q ∈ closedBall (c • (x - y)) (c * dist y y'), ‖fderiv ℝ Φ q‖ ≤
      2 ^ N * S * ((1 + c * dist z y) ^ N)⁻¹ * (1 + c * dist x z) ^ N := fun q hq ↦ by
    have hq' := norm_le_norm_add_norm_sub' (c • (x - y)) q
    rw [mem_closedBall_iff_norm'] at hq
    exact le_mul_inv_one_add_pow_mul
      (by simpa only [norm_iteratedFDeriv_one] using hS 1 le_rfl q)
      (norm_nonneg _) (norm_nonneg _) (hd x z) (hd z y) (by linarith)
  have he : dist (c • (x - y)) (c • (x - y')) = c * dist y y' := by
    rw [dist_smul₀, Real.norm_of_nonneg hc.le, dist_sub_left]
  have h := (convex_closedBall _ _).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun q _ ↦ Φ.differentiableAt) hb (mem_closedBall'.2 he.le) (mem_closedBall_self (hd y y'))
  rw [← dist_eq_norm (c • (x - y)), he] at h
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg hcn.le]
  refine (mul_le_mul_of_nonneg_left h hcn.le).trans_eq ?_
  push_cast
  ring

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- For `τ x = |c ^ dim V| * θ (c x)`, `c > 0`, the integral of
`(1 + c * dist x z) ^ N * ‖τ (x - z)‖` converges and does not depend on `c` and `z`. -/
private theorem integrable_and_integral_one_add_pow_mul_norm_dilate (μ : Measure V)
    [μ.IsAddHaarMeasure] (θ : 𝓢(V, ℂ)) (N : ℕ) {c : ℝ} (hc : 0 < c) (z : V) :
    letI τ : 𝓢(V, ℂ) := |c ^ finrank ℝ V| • θ.dilate hc.ne'
    Integrable (fun x ↦ (1 + c * dist x z) ^ N * ‖τ (x - z)‖) μ ∧
      ∫ x, (1 + c * dist x z) ^ N * ‖τ (x - z)‖ ∂μ = ∫ x, (1 + ‖x‖) ^ N * ‖θ x‖ ∂μ := by
  have hcn : 0 < c ^ finrank ℝ V := pow_pos hc _
  have hi : Integrable (fun x ↦ (1 + ‖x‖) ^ N * ‖θ x‖) μ := by
    refine (((θ.integrable (μ := μ)).norm.add (θ.integrable_pow_mul μ N)).const_mul
      (2 ^ (N - 1))).mono' ((((continuous_const.add continuous_norm).pow N).mul
        θ.continuous.norm).aestronglyMeasurable) (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_right (add_pow_le zero_le_one (norm_nonneg x) N)
      (norm_nonneg (θ x))).trans_eq ?_
    simp only [Pi.add_apply, one_pow]
    ring
  have he : (fun x ↦ (1 + c * dist x z) ^ N *
      ‖(|c ^ finrank ℝ V| • θ.dilate hc.ne' : 𝓢(V, ℂ)) (x - z)‖) = fun x ↦
        (fun u ↦ c ^ finrank ℝ V * ((1 + ‖c • u‖) ^ N * ‖θ (c • u)‖)) (x - z) := by
    funext x
    beta_reduce
    rw [_root_.smul_apply, dilate_apply, abs_of_pos hcn, norm_smul, norm_smul,
      Real.norm_of_nonneg hcn.le, Real.norm_of_nonneg hc.le, dist_eq_norm]
    ring
  rw [he]
  refine ⟨((hi.comp_smul hc.ne').const_mul _).comp_sub_right z, ?_⟩
  rw [integral_sub_right_eq_self (fun u ↦ c ^ finrank ℝ V * ((1 + ‖c • u‖) ^ N * ‖θ (c • u)‖)) z,
    integral_const_mul, Measure.integral_comp_smul μ (fun x ↦ (1 + ‖x‖) ^ N * ‖θ x‖) c,
    smul_eq_mul, abs_inv, abs_of_pos hcn, mul_inv_cancel_left₀ hcn.ne']

/-- The kernel of one scale `c > 0`: size and smoothness in the variable `y`, with decay. -/
private theorem exists_norm_integral_mul_dilate_le (μ : Measure V) [μ.IsAddHaarMeasure]
    (Φ θ : 𝓢(V, ℂ)) (N : ℕ) :
    ∃ D : ℝ≥0, ∀ {b : V → ℂ} {A : ℝ≥0}, AEStronglyMeasurable b μ → (∀ᵐ x ∂μ, ‖b x‖ ≤ A) →
      ∀ {c : ℝ} (hc : 0 < c) (z y : V),
      letI k (z y : V) : ℂ := ∫ x, b x * (|c ^ finrank ℝ V| • Φ.dilate hc.ne' : 𝓢(V, ℂ)) (x - y) *
        (|c ^ finrank ℝ V| • θ.dilate hc.ne' : 𝓢(V, ℂ)) (x - z) ∂μ
      ‖k z y‖ ≤ (D * A : ℝ≥0) * c ^ finrank ℝ V * ((1 + c * dist z y) ^ N)⁻¹ ∧
        ∀ y', 2 * dist y y' < dist z y → ‖k z y - k z y'‖ ≤
          (D * A : ℝ≥0) * dist y y' * c ^ (finrank ℝ V + 1) * ((1 + c * dist z y) ^ N)⁻¹ := by
  obtain ⟨S, hS⟩ := exists_norm_dilate_sub_le Φ N
  have hI0 : 0 ≤ ∫ x, (1 + ‖x‖) ^ N * ‖θ x‖ ∂μ := integral_nonneg fun _ ↦ by positivity
  refine ⟨S * (∫ x, (1 + ‖x‖) ^ N * ‖θ x‖ ∂μ).toNNReal, fun {b A} hbm hb {c} hc z y ↦ ?_⟩
  obtain ⟨hi, hI⟩ := integrable_and_integral_one_add_pow_mul_norm_dilate μ θ N hc z
  have h := fun x ↦ hS hc x y z
  set φ : 𝓢(V, ℂ) := |c ^ finrank ℝ V| • Φ.dilate hc.ne'
  set τ : 𝓢(V, ℂ) := |c ^ finrank ℝ V| • θ.dilate hc.ne'
  refine ⟨(norm_integral_mul_mul_le hb (fun x ↦ (h x).1) hi).trans_eq ?_, fun y' hy ↦ ?_⟩
  · rw [hI]
    push_cast
    rw [Real.coe_toNNReal _ hI0]
    ring
  have hint (p : V) : Integrable (fun x ↦ b x * φ (x - p) * τ (x - z)) μ :=
    ((τ.integrable (μ := μ)).comp_sub_right z).bdd_mul (c := A * SchwartzMap.seminorm ℝ 0 0 φ)
      (hbm.mul (φ.continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable)
      (hb.mono fun x hx ↦ (norm_mul_le _ _).trans
        (mul_le_mul hx (φ.norm_le_seminorm ℝ _) (norm_nonneg _) A.coe_nonneg))
  rw [← integral_sub (hint y) (hint y')]
  simp only [← sub_mul, ← mul_sub]
  refine (norm_integral_mul_mul_le hb (fun x ↦ (h x).2 y' hy) hi).trans_eq ?_
  rw [hI]
  push_cast
  rw [Real.coe_toNNReal _ hI0]
  ring

/-- **The kernel of a dyadic paraproduct is a standard kernel.** Let `Φ` and `θ` be Schwartz
functions on a real normed space `V` of finite dimension `n`, and let `μ` be an additive Haar
measure. There is `C` such that, for all `A ≥ 0` and all a.e. strongly measurable functions `b j`,
`j ∈ ℤ`, with `‖b j x‖ ≤ A` for almost every `x`, the kernel
`∑ j, ∫ x, b j x * Φ_j (x - y) * θ_j (x - z)` of the variables `z` and `y`, where
`g_j x = |(2 ^ j) ^ n| * g (2 ^ j x)`, is standard of growth exponent `n`, with constant `C * A` and
smoothness exponent `1`. -/
theorem _root_.SchwartzMap.exists_isStandardKernel_tsum_integral_mul_dilate (Φ θ : 𝓢(V, ℂ))
    (μ : Measure V) [μ.IsAddHaarMeasure] :
    ∃ C : ℝ≥0, ∀ {b : ℤ → V → ℂ} {A : ℝ≥0}, (∀ j, AEStronglyMeasurable (b j) μ) →
      (∀ j, ∀ᵐ x ∂μ, ‖b j x‖ ≤ A) →
      letI Q (j : ℤ) (h : 𝓢(V, ℂ)) : 𝓢(V, ℂ) :=
        |((2 : ℝ) ^ j) ^ finrank ℝ V| • h.dilate (zpow_ne_zero j two_ne_zero)
      IsStandardKernel (fun z y ↦ ∑' j, ∫ x, b j x * Q j Φ (x - y) * Q j θ (x - z) ∂μ)
        (finrank ℝ V) (C * A) 1 := by
  obtain hV | hV := subsingleton_or_nontrivial V
  · refine ⟨0, fun _ _ ↦ ⟨one_pos, fun z y h ↦ (h (Subsingleton.elim z y)).elim, fun z y y' h ↦ ?_⟩⟩
    rw [Subsingleton.elim y' y, Subsingleton.elim z y, dist_self, mul_zero] at h
    exact (lt_irrefl _ h).elim
  obtain ⟨D₁, h₁⟩ := exists_norm_integral_mul_dilate_le μ Φ θ (finrank ℝ V + 2)
  obtain ⟨D₂, h₂⟩ := exists_norm_integral_mul_dilate_le μ θ Φ (finrank ℝ V + 2)
  obtain ⟨C, hC⟩ := exists_isStandardKernel_tsum_of_dyadic (X := V) (G := ℂ)
    (n := finrank ℝ V) (t := (finrank ℝ V + 2 : ℕ)) (Nat.cast_pos.2 finrank_pos) one_pos
    (by push_cast; linarith)
  refine ⟨C * max D₁ D₂, fun {b A} hbm hb ↦ ?_⟩
  have hD₁ : ((D₁ * A : ℝ≥0) : ℝ) ≤ (max D₁ D₂ * A : ℝ≥0) :=
    NNReal.coe_le_coe.2 (mul_le_mul_left (le_max_left _ _) A)
  have hD₂ : ((D₂ * A : ℝ≥0) : ℝ) ≤ (max D₁ D₂ * A : ℝ≥0) :=
    NNReal.coe_le_coe.2 (mul_le_mul_left (le_max_right _ _) A)
  have hj (j : ℤ) : (0 : ℝ) < 2 ^ j := zpow_pos two_pos j
  rw [mul_assoc C _ A]
  refine hC (A := max D₁ D₂ * A) (fun j z y ↦ ?_) (fun j z y y' hy ↦ ?_) fun j z y y' hy ↦ ?_
  · rw [Real.rpow_neg (by positivity), Real.rpow_natCast, Real.rpow_natCast]
    exact (h₁ (hbm j) (hb j) (hj j) z y).1.trans (by gcongr)
  · rw [Real.rpow_neg (by positivity), Real.rpow_one, ← Nat.cast_add_one, Real.rpow_natCast,
      Real.rpow_natCast]
    exact ((h₁ (hbm j) (hb j) (hj j) z y).2 y' hy).trans (by gcongr)
  · -- In the first variable the roles of `Φ` and `θ` are exchanged.
    rw [Real.rpow_neg (by positivity), Real.rpow_one, ← Nat.cast_add_one, Real.rpow_natCast,
      Real.rpow_natCast]
    have he (φ τ : 𝓢(V, ℂ)) (p : V) : ∫ x, b j x * φ (x - z) * τ (x - p) ∂μ =
        ∫ x, b j x * τ (x - p) * φ (x - z) ∂μ :=
      integral_congr_ae (.of_forall fun x ↦ mul_right_comm _ _ _)
    rw [he, he]
    exact ((h₂ (hbm j) (hb j) (hj j) z y).2 y' hy).trans (by gcongr)

end Kernel

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Fubini for one scale: the form `∫ x, b x * (φ ⋆ f) x * (τ ⋆ g) x` has the kernel
`(z, y) ↦ ∫ x, b x * φ (x - y) * τ (x - z)`. -/
private theorem integrable_and_integral_integral_mul_eq {φ τ f g : 𝓢(V, ℂ)} {b : V → ℂ} {A : ℝ}
    (hbm : AEStronglyMeasurable b) (hb : ∀ᵐ x, ‖b x‖ ≤ A) :
    Integrable (fun p : V × V ↦ (∫ x, b x * φ (x - p.2) * τ (x - p.1)) * f p.2 * g p.1)
        (volume.prod volume) ∧
      ∫ p, (∫ x, b x * φ (x - p.2) * τ (x - p.1)) * f p.2 * g p.1 ∂volume.prod volume =
        ∫ x, b x * SchwartzMap.convolution (lsmul ℂ ℂ) φ f x *
          SchwartzMap.convolution (lsmul ℂ ℂ) τ g x := by
  -- `g z * τ (x - z) * f y` is integrable in `(x, z, y)`, and the other factors are bounded.
  have hG : Integrable (fun p : V × V × V ↦ g p.2.1 * τ (p.1 - p.2.1) * f p.2.2)
      (volume.prod (volume.prod volume)) :=
    ((measurePreserving_prodAssoc volume volume volume).integrable_comp_emb
      MeasurableEquiv.prodAssoc.measurableEmbedding).1
      (((g.integrable (μ := volume)).convolution_integrand (ContinuousLinearMap.mul ℂ ℂ)
        (τ.integrable (μ := volume))).mul_prod (f.integrable (μ := volume)))
  have hbφ : AEStronglyMeasurable (fun p : V × V × V ↦ b p.1 * φ (p.1 - p.2.2))
      (volume.prod (volume.prod volume)) := hbm.comp_fst.mul
    (φ.continuous.comp (continuous_fst.sub continuous_snd.snd)).aestronglyMeasurable
  have hbG : Integrable (Function.uncurry fun (x : V) (p : V × V) ↦
      b x * φ (x - p.2) * τ (x - p.1) * f p.2 * g p.1) (volume.prod (volume.prod volume)) :=
    (hG.bdd_mul (c := A * SchwartzMap.seminorm ℝ 0 0 φ) hbφ
      ((Measure.quasiMeasurePreserving_fst.ae hb).mono fun p hp ↦ (norm_mul_le _ _).trans
        (mul_le_mul hp (φ.norm_le_seminorm ℝ _) (norm_nonneg _) ((norm_nonneg _).trans hp)))).congr
      (.of_forall fun p ↦ by simp only [Function.uncurry]; ring)
  have hconv (φ f : 𝓢(V, ℂ)) (x : V) :
      SchwartzMap.convolution (lsmul ℂ ℂ) φ f x = ∫ y, φ (x - y) * f y := by
    simp only [SchwartzMap.convolution_apply, convolution_eq_swap, lsmul_apply, smul_eq_mul]
  refine ⟨by simpa only [Function.uncurry, integral_mul_const] using hbG.integral_prod_right, ?_⟩
  calc _ = ∫ p, (∫ x, b x * φ (x - p.2) * τ (x - p.1) * f p.2 * g p.1) ∂volume.prod volume := by
        simp only [integral_mul_const]
    _ = ∫ x, ∫ p, b x * φ (x - p.2) * τ (x - p.1) * f p.2 * g p.1 ∂volume.prod volume :=
        (integral_integral_swap hbG).symm
    _ = _ := integral_congr_ae (.of_forall fun x ↦ ?_)
  beta_reduce
  have h := integral_prod_mul (μ := volume) (ν := volume) (fun z ↦ τ (x - z) * g z)
    (fun y ↦ φ (x - y) * f y)
  calc _ = ∫ p, b x * (τ (x - p.1) * g p.1 * (φ (x - p.2) * f p.2)) ∂volume.prod volume :=
        integral_congr_ae (.of_forall fun p ↦ by ring)
    _ = b x * ((∫ z, τ (x - z) * g z) * ∫ y, φ (x - y) * f y) := by
        rw [integral_const_mul]
        exact congrArg (b x * ·) h
    _ = _ := by
        rw [← hconv, ← hconv]
        ring

/-- **Summation over the scales.** If the kernels `k j` have the size `(2 ^ j) ^ dim V`, with decay
beyond the distance `2 ^ (-j)`, the integrals of `k j z y * f y * g z` over `V × V` sum to the
iterated integral with the kernel `∑ j, k j`, for `f` and `g` of compact, disjoint supports. -/
private theorem hasSum_integral_kernel_mul_mul [Nontrivial V] {k : ℤ → V → V → ℂ} {D : ℝ≥0}
    (hk : ∀ j z y, ‖k j z y‖ ≤
      D * ((2 : ℝ) ^ j) ^ finrank ℝ V * ((1 + 2 ^ j * dist z y) ^ (finrank ℝ V + 2))⁻¹)
    (hK : ContinuousOn (Function.uncurry fun z y ↦ ∑' j, k j z y) {p : V × V | p.1 ≠ p.2})
    {f g : 𝓢(V, ℂ)} (hf : HasCompactSupport f) (hg : HasCompactSupport g)
    (hfg : Disjoint (tsupport f) (tsupport g)) (hF : ∀ j,
      Integrable (fun p : V × V ↦ k j p.1 p.2 * f p.2 * g p.1) (volume.prod volume)) :
    HasSum (fun j ↦ ∫ p, k j p.1 p.2 * f p.2 * g p.1 ∂volume.prod volume)
      (∫ z, ∫ y, (∑' j, k j z y) * f y * g z) := by
  obtain ⟨d, hd, hd'⟩ := exists_pos_forall_lt_edist hg.isCompact (isClosed_tsupport f) hfg.symm
  -- On the product of the supports `k j` is at most `m j`, and `∑ j, m j` converges.
  obtain ⟨m, hm⟩ : ∃ m : ℤ → ℝ, ∀ j, m j =
      D * ((2 : ℝ) ^ j) ^ finrank ℝ V * ((1 + 2 ^ j * (d : ℝ)) ^ (finrank ℝ V + 2))⁻¹ :=
    ⟨_, fun _ ↦ rfl⟩
  have hms : Summable m := by
    obtain ⟨C, -, h⟩ := exists_tsum_zpow_rpow_mul_one_add_rpow_neg_le (s := finrank ℝ V)
      (t := (finrank ℝ V + 2 : ℕ)) (Nat.cast_pos.2 finrank_pos) (by push_cast; linarith)
    refine ((h d (NNReal.coe_pos.2 hd)).1.mul_left (D : ℝ)).congr fun j ↦ ?_
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, Real.rpow_natCast, ← mul_assoc, hm]
  have hle (j : ℤ) (p : V × V) : ‖k j p.1 p.2 * f p.2 * g p.1‖ ≤ m j * ‖g p.1 * f p.2‖ := by
    rw [mul_assoc, mul_comm (f p.2), norm_mul]
    by_cases hg' : p.1 ∈ tsupport g
    · by_cases hf' : p.2 ∈ tsupport f
      · refine mul_le_mul_of_nonneg_right ((hk j _ _).trans ?_) (norm_nonneg _)
        have hdp := hd' _ hg' _ hf'
        rw [edist_dist, ← ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_lt_ofReal_iff_of_nonneg d.coe_nonneg] at hdp
        have hdp' := hdp.le
        rw [hm]
        gcongr
      · simp [image_eq_zero_of_notMem_tsupport hf']
    · simp [image_eq_zero_of_notMem_tsupport hg']
  have hgf : Integrable (fun p : V × V ↦ g p.1 * f p.2) (volume.prod volume) :=
    g.integrable.mul_prod f.integrable
  have hs := hasSum_integral_of_summable_integral_norm hF
    (.of_nonneg_of_le (fun j ↦ integral_nonneg fun p ↦ norm_nonneg _)
      (fun j ↦ (integral_mono (hF j).norm (hgf.norm.const_mul _) (hle j)).trans_eq
        (integral_const_mul _ _)) (hms.mul_right _))
  have hc := hK.continuous_uncurry_smul_smul f.continuous g.continuous hfg
  have hi : Integrable (fun p : V × V ↦ (∑' j, k j p.1 p.2) * f p.2 * g p.1)
      (volume.prod volume) :=
    Continuous.integrable_of_hasCompactSupport
      (by simpa only [Function.uncurry_def, smul_eq_mul, ← mul_assoc] using hc)
      ((hasCompactSupport_fst_mul_snd hg hf).mono fun p hp h ↦ hp (by
        have h' : g p.1 * f p.2 = 0 := h
        simp only [mul_assoc, mul_comm (f p.2), h', mul_zero]))
  simp only [tsum_mul_right] at hs
  rwa [integral_prod _ hi] at hs

/-- **The kernel of a dyadic paraproduct.** Let `Φ` and `θ` be Schwartz functions on a real inner
product space `V` of finite dimension `n`, and let `g_j x = |(2 ^ j) ^ n| * g (2 ^ j x)`.
Let the functions `b j`, `j ∈ ℤ`, be a.e. strongly measurable with `‖b j x‖ ≤ A` for almost every
`x`, and let the bilinear form `P` satisfy
`P f g = ∑ j, ∫ x, b j x * (Φ_j ⋆ f) x * (θ_j ⋆ g) x` for all Schwartz functions `f` and `g`, with
a convergent sum. Then `P` has the off-diagonal kernel
`(z, y) ↦ ∑ j, ∫ x, b j x * Φ_j (x - y) * θ_j (x - z)`. -/
theorem _root_.SchwartzMap.hasOffDiagKernel_of_hasSum_integral_mul_convolution
    {Φ θ : 𝓢(V, ℂ)} {b : ℤ → V → ℂ} {A : ℝ≥0} {P : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ}
    (hbm : ∀ j, AEStronglyMeasurable (b j)) (hb : ∀ j, ∀ᵐ x, ‖b j x‖ ≤ A) :
    letI Q (j : ℤ) (h : 𝓢(V, ℂ)) : 𝓢(V, ℂ) :=
      |((2 : ℝ) ^ j) ^ finrank ℝ V| • h.dilate (zpow_ne_zero j two_ne_zero)
    (∀ f g, HasSum (fun j ↦ ∫ x, b j x * SchwartzMap.convolution (lsmul ℂ ℂ) (Q j Φ) f x *
      SchwartzMap.convolution (lsmul ℂ ℂ) (Q j θ) g x) (P f g)) →
    HasOffDiagKernel P (fun z y ↦ ∑' j, ∫ x, b j x * Q j Φ (x - y) * Q j θ (x - z)) volume := by
  intro hP
  refine ⟨fun f g hf hg hfg ↦ ?_⟩
  obtain hV | hV := subsingleton_or_nontrivial V
  · obtain rfl | hf0 := eq_or_ne f 0
    · simp
    obtain ⟨y, hy⟩ := DFunLike.ne_iff.1 hf0
    obtain rfl : g = 0 := SchwartzMap.ext fun z ↦ by_contra fun hz ↦
      Set.disjoint_left.1 hfg (subset_tsupport f (Function.mem_support.2 (by simpa using hy)))
        (subset_tsupport g (Function.mem_support.2 (by
          rw [Subsingleton.elim y z]
          simpa using hz)))
    simp
  obtain ⟨C, hC⟩ := Φ.exists_isStandardKernel_tsum_integral_mul_dilate θ volume
  obtain ⟨D, hD⟩ := exists_norm_integral_mul_dilate_le volume Φ θ (finrank ℝ V + 2)
  have hF (j : ℤ) := integrable_and_integral_integral_mul_eq
    (φ := |((2 : ℝ) ^ j) ^ finrank ℝ V| • Φ.dilate (zpow_ne_zero j two_ne_zero))
    (τ := |((2 : ℝ) ^ j) ^ finrank ℝ V| • θ.dilate (zpow_ne_zero j two_ne_zero))
    (f := f) (g := g) (hbm j) (hb j)
  have hs := hasSum_integral_kernel_mul_mul
    (fun j z y ↦ (hD (hbm j) (hb j) (zpow_pos two_pos j : (0 : ℝ) < 2 ^ j) z y).1)
    (hC hbm hb).continuousOn_uncurry hf hg hfg fun j ↦ (hF j).1
  simp only [fun j ↦ (hF j).2] at hs
  exact (hP f g).unique hs

end TauCeti
