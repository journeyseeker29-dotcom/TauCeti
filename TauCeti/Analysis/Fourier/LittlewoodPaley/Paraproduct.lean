/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.Convolution
public import TauCeti.Analysis.Distribution.SchwartzSpace.Dilation
import TauCeti.Analysis.Distribution.SchwartzSpace.MaximalFunction
import TauCeti.Analysis.Fourier.LittlewoodPaley.MeanZero
import TauCeti.Analysis.MeanInequalities
import TauCeti.MeasureTheory.Function.Lp.Duality.Series
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

/-!
# The `L²` bound of a dyadic paraproduct

Let `V` be a real inner product space of finite dimension `n`, let `Φ` and `θ` be Schwartz functions
on `V` with `∫ θ = 0`, and let `Φ_j x = |(2 ^ j) ^ n| Φ (2 ^ j x)` and
`θ_j x = |(2 ^ j) ^ n| θ (2 ^ j x)`, `j ∈ ℤ`. The **paraproduct** with coefficients `b j` is the
bilinear form

`P f g = ∑ j, ∫ b j x (Φ_j ⋆ f) x (θ_j ⋆ g) x dx`.

If the `b j` satisfy the Carleson condition `∑ (2 ^ (-j) ≤ r), ∫_(ball x₀ r) |b j| ^ 2 ≤ A² r ^ n`
for all balls, the sum converges for all Schwartz functions `f` and `g`, and
`|P f g| ≤ C A ‖f‖₂ ‖g‖₂` with `C` depending only on `V`, `Φ` and `θ`.

* `SchwartzMap.exists_linearMap_hasSum_integral_mul_convolution_and_norm_le`: the same for two
  families of Schwartz kernels, from a square function bound for each of the two factors.
* `SchwartzMap.exists_linearMap_hasSum_paraproduct_and_norm_le`: the bound of the paraproduct.

## References

* G. David and J.-L. Journé, *A boundedness criterion for generalized Calderón–Zygmund
  operators*, Ann. of Math. 120 (1984), 371–397.
* E. M. Stein, *Harmonic Analysis*, Princeton University Press, 1993, Ch. VII, §3.
-/

public section

open ContinuousLinearMap MeasureTheory Metric Module
open scoped Convolution ENNReal NNReal SchwartzMap

namespace SchwartzMap

/-- The Cauchy–Schwarz inequality for sums, with the two sums of squares bounded by `B F²` and
`D G²`. -/
private theorem tsum_mul_le_sqrt_mul {ι : Type*} {x y : ι → ℝ≥0∞} {B D : ℝ≥0} {F G : ℝ≥0∞}
    (hx : ∑' i, x i ^ 2 ≤ B * F ^ 2) (hy : ∑' i, y i ^ 2 ≤ D * G ^ 2) :
    ∑' i, x i * y i ≤ NNReal.sqrt (B * D) * F * G := by
  calc ∑' i, x i * y i
      ≤ (∑' i, x i ^ 2) ^ (1 / 2 : ℝ) * (∑' i, y i ^ 2) ^ (1 / 2 : ℝ) := by
        simpa only [ENNReal.rpow_two] using
          ENNReal.inner_le_Lp_mul_Lq_tsum x y Real.HolderConjugate.two_two
    _ ≤ (B * F ^ 2) ^ (1 / 2 : ℝ) * (D * G ^ 2) ^ (1 / 2 : ℝ) := by gcongr
    _ = ((NNReal.sqrt (B * D) * F * G) ^ 2) ^ (1 / 2 : ℝ) := by
        rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity), mul_pow, mul_pow, ← ENNReal.coe_pow,
          NNReal.sq_sqrt, ENNReal.coe_mul]
        congr 1
        ring
    _ = NNReal.sqrt (B * D) * F * G := by
        rw [one_div, ← ENNReal.rpow_two, ENNReal.rpow_rpow_inv two_ne_zero]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **A bilinear form from two square functions.** Let `k i` and `l i` be Schwartz functions and
`b i` almost everywhere strongly measurable functions on `V`. If
`∑ i, ∫ |b i| ^ 2 |k i ⋆ f| ^ 2 ≤ B ‖f‖₂²` and `∑ i, ‖l i ⋆ g‖₂² ≤ D ‖g‖₂²` for all Schwartz
functions `f` and `g`, there is a bilinear form `P` such that `∑ i, ∫ b i (k i ⋆ f) (l i ⋆ g)`
converges to `P f g` and `|P f g| ≤ √(B D) ‖f‖₂ ‖g‖₂`. -/
theorem exists_linearMap_hasSum_integral_mul_convolution_and_norm_le {ι : Type*} {b : ι → V → ℂ}
    {k l : ι → 𝓢(V, ℂ)} {B D : ℝ≥0} (hb : ∀ i, AEStronglyMeasurable (b i))
    (hk : ∀ f : 𝓢(V, ℂ), ∑' i, ∫⁻ x, ‖b i x‖ₑ ^ 2 * ‖convolution (lsmul ℂ ℂ) (k i) f x‖ₑ ^ 2 ≤
      B * eLpNorm f 2 volume ^ 2)
    (hl : ∀ g : 𝓢(V, ℂ), ∑' i, eLpNorm (convolution (lsmul ℂ ℂ) (l i) g) 2 volume ^ 2 ≤
      D * eLpNorm g 2 volume ^ 2) :
    ∃ P : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ,
      (∀ f g, HasSum (fun i ↦ ∫ x, b i x * convolution (lsmul ℂ ℂ) (k i) f x *
        convolution (lsmul ℂ ℂ) (l i) g x) (P f g)) ∧
      ∀ f g, ‖P f g‖ ≤
        NNReal.sqrt (B * D) * (eLpNorm f 2 volume).toReal * (eLpNorm g 2 volume).toReal := by
  -- The two factors, as linear maps into the functions on `V`.
  obtain ⟨u, hu⟩ : ∃ u : ι → 𝓢(V, ℂ) →ₗ[ℂ] (V → ℂ),
      ∀ i f, u i f = fun x ↦ b i x * convolution (lsmul ℂ ℂ) (k i) f x :=
    ⟨fun i ↦
      { toFun f x := b i x * convolution (lsmul ℂ ℂ) (k i) f x
        map_add' f f' := by ext x; simp [mul_add]
        map_smul' c f := by ext x; simp [mul_left_comm] }, fun _ _ ↦ rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ι → 𝓢(V, ℂ) →ₗ[ℂ] (V → ℂ),
      ∀ i g, v i g = ⇑(convolution (lsmul ℂ ℂ) (l i) g) :=
    ⟨fun i ↦
      { toFun g := ⇑(convolution (lsmul ℂ ℂ) (l i) g)
        map_add' g g' := by ext x; simp
        map_smul' c g := by ext x; simp }, fun _ _ ↦ rfl⟩
  have hu₂ (f : 𝓢(V, ℂ)) : ∑' i, eLpNorm (u i f) 2 volume ^ 2 ≤ B * eLpNorm f 2 volume ^ 2 := by
    refine (tsum_congr fun i ↦ ?_).trans_le (hk f)
    have hm : AEStronglyMeasurable (u i f) volume := by
      rw [hu]
      exact (hb i).mul (convolution (lsmul ℂ ℂ) (k i) f).continuous.aestronglyMeasurable
    rw [TauCeti.eLpNorm_two_sq_eq_lintegral hm]
    simp only [hu, eNorm_mul, mul_pow]
  have hCS (f g : 𝓢(V, ℂ)) : ∑' i, eLpNorm (u i f) 2 volume * eLpNorm (v i g) 2 volume ≤
      NNReal.sqrt (B * D) * eLpNorm f 2 volume * eLpNorm g 2 volume :=
    tsum_mul_le_sqrt_mul (hu₂ f) (by simpa only [hv] using hl g)
  have hfin (f g : 𝓢(V, ℂ)) :
      NNReal.sqrt (B * D) * eLpNorm f 2 volume * eLpNorm g 2 volume ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (f.eLpNorm_lt_top 2).ne)
      (g.eLpNorm_lt_top 2).ne
  obtain ⟨P, hP, hPle⟩ := exists_linearMap_hasSum_integral_mul_and_enorm_le (p := 2) (q := 2)
    (μ := volume) (u := u) (v := v)
    (fun f g ↦ ne_top_of_le_ne_top (hfin f g) (hCS f g))
  refine ⟨P, fun f g ↦ by simpa only [hu, hv] using hP f g, fun f g ↦ ?_⟩
  simpa only [toReal_eNorm, ENNReal.toReal_mul, ENNReal.coe_toReal] using
    ENNReal.toReal_mono (hfin f g) ((hPle f g).trans (hCS f g))

/-- The Carleson embedding theorem for the dyadic dilates `Φ_j x = |(2 ^ j) ^ n| Φ (2 ^ j x)` and
the weights `|b j| ^ 2`, with the Carleson condition in terms of the power `r ^ n` of the radius. -/
private theorem exists_tsum_lintegral_mul_eNorm_convolution_sq_le (Φ : 𝓢(V, ℂ)) :
    ∃ C : ℝ≥0, ∀ {b : ℤ → V → ℂ} {A : ℝ≥0}, (∀ j, AEStronglyMeasurable (b j)) →
      (∀ (x₀ : V) (r : ℝ), 0 < r → ∀ s : Finset ℤ, (∀ j ∈ s, (2 : ℝ) ^ (-j) ≤ r) →
        ∑ j ∈ s, ∫⁻ x in ball x₀ r, ‖b j x‖ₑ ^ 2 ≤ A ^ 2 * ENNReal.ofReal (r ^ finrank ℝ V)) →
      ∀ f : 𝓢(V, ℂ), ∑' j : ℤ, ∫⁻ x, ‖b j x‖ₑ ^ 2 * ‖convolution (lsmul ℂ ℂ)
        (|((2 : ℝ) ^ j) ^ finrank ℝ V| • Φ.dilate (zpow_ne_zero j two_ne_zero)) f x‖ₑ ^ 2 ≤
          C * A ^ 2 * eLpNorm f 2 volume ^ 2 := by
  obtain ⟨C, hC⟩ :=
    Φ.exists_tsum_lintegral_mul_eNorm_convolution_dilate_rpow_le (F := ℂ) volume one_lt_two
  have hv0 : volume (ball (0 : V) 1) ≠ 0 := (measure_ball_pos _ _ one_pos).ne'
  refine ⟨C * (volume (ball (0 : V) 1))⁻¹.toNNReal, fun {b A} hb hA f ↦ ?_⟩
  have h := hC (a := fun j x ↦ ‖b j x‖ₑ ^ 2) (A := (A : ℝ≥0∞) ^ 2 * (volume (ball (0 : V) 1))⁻¹)
    (fun j ↦ (hb j).eNorm.pow_const 2) (fun x r s hs ↦ ?_)
    f.continuous.aestronglyMeasurable.eNorm
  · simp only [ENNReal.rpow_two, ← convolution_apply] at h
    rw [← TauCeti.eLpNorm_two_sq_eq_lintegral f.continuous.aestronglyMeasurable] at h
    refine h.trans_eq ?_
    rw [ENNReal.coe_mul, ENNReal.coe_toNNReal (ENNReal.inv_ne_top.2 hv0)]
    ring
  · obtain rfl | ⟨j, hj⟩ := s.eq_empty_or_nonempty
    · simp
    -- `r ^ n` is the quotient of the volumes of the balls of radius `r` and `1`.
    have hr : 0 < r := (zpow_pos two_pos _).trans (hs j hj)
    refine (hA x r hr s fun j hj ↦ (hs j hj).le).trans_eq ?_
    rw [Measure.addHaar_ball_of_pos volume x hr, mul_assoc, mul_left_comm _ (ENNReal.ofReal _),
      ENNReal.inv_mul_cancel hv0 measure_ball_lt_top.ne, mul_one]

/-- **The `L²` bound of a dyadic paraproduct.** Let `Φ` and `θ` be Schwartz functions with
`∫ θ = 0` on a real inner product space `V` of finite dimension `n`. There is a constant `C` with
the following property. Let the almost everywhere strongly measurable functions `b j`, `j ∈ ℤ`,
satisfy the Carleson condition
`∑ j ∈ s, ∫_(ball x₀ r) |b j| ^ 2 ≤ A² r ^ n` for every ball of radius `r > 0` and every finite set
`s` of integers `j` with `2 ^ (-j) ≤ r`. Then there is a bilinear form `P` on the Schwartz functions
such that `∑ j, ∫ b j (Φ_j ⋆ f) (θ_j ⋆ g)` converges to `P f g` and `|P f g| ≤ C A ‖f‖₂ ‖g‖₂`, where
`φ_j x = |(2 ^ j) ^ n| φ (2 ^ j x)`. -/
theorem exists_linearMap_hasSum_paraproduct_and_norm_le (Φ : 𝓢(V, ℂ)) {θ : 𝓢(V, ℂ)}
    (hθ : ∫ x, θ x = 0) :
    ∃ C : ℝ≥0, ∀ {b : ℤ → V → ℂ} {A : ℝ≥0}, (∀ j, AEStronglyMeasurable (b j)) →
      (∀ (x₀ : V) (r : ℝ), 0 < r → ∀ s : Finset ℤ, (∀ j ∈ s, (2 : ℝ) ^ (-j) ≤ r) →
        ∑ j ∈ s, ∫⁻ x in ball x₀ r, ‖b j x‖ₑ ^ 2 ≤ A ^ 2 * ENNReal.ofReal (r ^ finrank ℝ V)) →
      ∃ P : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ,
        (∀ f g, HasSum (fun j : ℤ ↦ ∫ x, b j x *
          convolution (lsmul ℂ ℂ)
            (|((2 : ℝ) ^ j) ^ finrank ℝ V| • Φ.dilate (zpow_ne_zero j two_ne_zero)) f x *
          convolution (lsmul ℂ ℂ)
            (|((2 : ℝ) ^ j) ^ finrank ℝ V| • θ.dilate (zpow_ne_zero j two_ne_zero)) g x)
          (P f g)) ∧
        ∀ f g, ‖P f g‖ ≤ C * A * (eLpNorm f 2 volume).toReal * (eLpNorm g 2 volume).toReal := by
  obtain ⟨C₁, hC₁⟩ := exists_tsum_lintegral_mul_eNorm_convolution_sq_le Φ
  obtain ⟨C₂, hC₂⟩ := θ.exists_tsum_eLpNorm_convolution_dilate_two_zpow_sq_le (F := ℂ) hθ
  refine ⟨NNReal.sqrt (C₁ * C₂), fun {b A} hb hbA ↦ ?_⟩
  have hconv (k g : 𝓢(V, ℂ)) :
      ⇑(convolution (lsmul ℂ ℂ) k g) = (k ⋆[lsmul ℂ ℂ, volume] g : V → ℂ) :=
    funext (convolution_apply _ k g)
  obtain ⟨P, hP, hPle⟩ := exists_linearMap_hasSum_integral_mul_convolution_and_norm_le
    (k := fun j : ℤ ↦ |((2 : ℝ) ^ j) ^ finrank ℝ V| • Φ.dilate (zpow_ne_zero j two_ne_zero))
    (l := fun j : ℤ ↦ |((2 : ℝ) ^ j) ^ finrank ℝ V| • θ.dilate (zpow_ne_zero j two_ne_zero))
    (B := C₁ * A ^ 2) (D := C₂) hb
    (fun f ↦ by simpa only [ENNReal.coe_mul, ENNReal.coe_pow] using hC₁ hb hbA f)
    (fun g ↦ by simpa only [hconv] using hC₂ (g.memLp 2 two_ne_zero))
  refine ⟨P, hP, fun f g ↦ ?_⟩
  have h := hPle f g
  rwa [mul_right_comm C₁, NNReal.sqrt_mul, NNReal.sqrt_sq, NNReal.coe_mul] at h

end SchwartzMap
