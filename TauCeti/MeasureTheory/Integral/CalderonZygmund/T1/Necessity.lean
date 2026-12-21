/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.CalderonZygmund.T1.Basic
public import TauCeti.MeasureTheory.Integral.CalderonZygmund.EssentiallyBounded
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Necessity of the `T(1)` conditions and model operators

This file proves the necessity half of the David–Journé `T(1)` theorem together with model
multiplication operators:

* `TauCeti.toSchwartzBilinear`: the Schwartz bilinear form `(f, g) ↦ ∫ T (f.toLp 2) * g`
  induced by a bounded linear operator `T : Lp ℂ 2 volume →L[ℂ] Lp ℂ 2 volume`.
* `TauCeti.hasWeakBoundedness_toSchwartzBilinear`: every bounded operator on `L²(V)` satisfies
  the weak boundedness property of order `0` with constant `‖T‖ * |B(0, 1)|`.
* `TauCeti.HasStandardKernel.hasOffDiagKernel_toSchwartzBilinear` and
  `TauCeti.HasStandardKernel.exists_hasOneInBMO_toSchwartzBilinear`: every `L²`-bounded
  Calderón–Zygmund operator has off-diagonal kernel `K` and satisfies `T1 ∈ BMO` with the
  explicit BMO seminorm bound `2 (2^{n/2} ‖T‖ + B)`.
* **Model operators:**
  * `TauCeti.mulSchwartzBilinear`: multiplication by `b ∈ L^∞` has kernel `0`, satisfies
    the weak boundedness property with constant `‖b‖_∞ |B(0, 1)|`, and has `T1 = b ∈ BMO`.
  * `TauCeti.mulCoordSchwartzBilinear`: multiplication by the coordinate on `ℝ` has kernel
    `0` and fails the weak boundedness property for every order `N` and constant `C`.

## References

* G. David and J.-L. Journé, *A boundedness criterion for generalized Calderón–Zygmund operators*,
  Ann. of Math. **120** (1984), 371–397.
-/

public section

open MeasureTheory Metric Set SchwartzMap
open scoped ENNReal NNReal InnerProductSpace

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-! ### Helper lemmas for `L²`–Schwartz pairings -/

/-- The complex conjugate of a Schwartz function belongs to `L²(V)` with the same `L²` norm. -/
private theorem memLp_conj_schwartz (g : 𝓢(V, ℂ)) :
    MemLp (fun x ↦ starRingEnd ℂ (g x)) 2 (volume : Measure V) :=
  (g.memLp 2 two_ne_zero (volume : Measure V)).mono
    (Complex.continuous_conj.comp g.continuous).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by simp)

/-- The product of `u ∈ L²(V, ℂ)` and `g ∈ 𝓢(V, ℂ)` is integrable. -/
private theorem integrable_lp_mul_schwartz (u : Lp ℂ 2 (volume : Measure V)) (g : 𝓢(V, ℂ)) :
    Integrable (fun x ↦ u x * g x) volume := by
  let gbar : Lp ℂ 2 (volume : Measure V) := (memLp_conj_schwartz g).toLp _
  refine (L2.integrable_inner gbar u).congr ?_
  filter_upwards [(memLp_conj_schwartz g).coeFn_toLp] with x hx
  dsimp only [gbar]
  rw [RCLike.inner_apply, hx, starRingEnd_self_apply]

/-- `L²` Cauchy–Schwarz bound for the pairing `∫ u * ψ` with `u ∈ L²` and `ψ ∈ 𝓢(V, ℂ)`. -/
private theorem norm_integral_mul_schwartz_le (u : Lp ℂ 2 (volume : Measure V)) (ψ : 𝓢(V, ℂ)) :
    ‖∫ x, u x * ψ x‖ ≤ ‖u‖ * ‖ψ.toLp 2 volume‖ := by
  let ψbar : Lp ℂ 2 (volume : Measure V) := (memLp_conj_schwartz ψ).toLp _
  have hinner : ∫ x, u x * ψ x = ⟪ψbar, u⟫_ℂ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_conj_schwartz ψ).coeFn_toLp] with x hx
    dsimp only [ψbar]
    rw [RCLike.inner_apply, hx, starRingEnd_self_apply]
  have hnorm_eq : ‖ψbar‖ = ‖ψ.toLp 2 volume‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    rw [eLpNorm_congr_ae (memLp_conj_schwartz ψ).coeFn_toLp,
      eLpNorm_congr_ae (ψ.coeFn_toLp two_ne_zero volume)]
    exact eLpNorm_congr_norm_ae (Complex.continuous_conj.comp ψ.continuous).aestronglyMeasurable
      ψ.continuous.aestronglyMeasurable (ae_of_all _ fun x ↦ by simp)
  rw [hinner, ← hnorm_eq, mul_comm]
  exact norm_inner_le_norm ψbar u

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Uniform bound on a Schwartz function. -/
private theorem exists_norm_le_of_schwartz (f : 𝓢(V, ℂ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖f x‖ ≤ M := by
  obtain ⟨M, hM⟩ := f.decay' 0 0
  refine ⟨max M 0, le_max_right _ _, fun x ↦ ?_⟩
  have hx := hM x
  simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at hx
  exact hx.trans (le_max_left _ _)

/-! ### Necessity: `L²`-bounded Calderón–Zygmund operators -/

/-- The bilinear form on `𝓢(V, ℂ) × 𝓢(V, ℂ)` induced by a bounded linear operator
`T : Lp ℂ 2 volume →L[ℂ] Lp ℂ 2 volume`, given by
`toSchwartzBilinear T f g = ∫ x, T (f.toLp 2 volume) x * g x`. -/
noncomputable def toSchwartzBilinear
    (T : Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V)) :
    𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ where
  toFun f :=
    { toFun := fun g ↦ ∫ x, T (f.toLp 2 volume) x * g x
      map_add' := fun g₁ g₂ ↦ by
        simpa [mul_add] using integral_add
          (integrable_lp_mul_schwartz (T (f.toLp 2 volume)) g₁)
          (integrable_lp_mul_schwartz (T (f.toLp 2 volume)) g₂)
      map_smul' := fun c g ↦ by
        simpa [mul_left_comm] using
          integral_const_mul c (fun x ↦ T (f.toLp 2 volume) x * g x) }
  map_add' f₁ f₂ := by
    ext g
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    have htoLp : (f₁ + f₂).toLp 2 (volume : Measure V) =
        f₁.toLp 2 volume + f₂.toLp 2 volume := by
      refine Lp.ext ?_
      filter_upwards [(f₁ + f₂).coeFn_toLp two_ne_zero volume,
        Lp.coeFn_add (f₁.toLp 2 volume) (f₂.toLp 2 volume),
        f₁.coeFn_toLp two_ne_zero volume, f₂.coeFn_toLp two_ne_zero volume] with x h0 h1 h2 h3
      rw [h0, h1, Pi.add_apply, h2, h3]; rfl
    rw [htoLp, map_add, ← integral_add
      (integrable_lp_mul_schwartz (T (f₁.toLp 2 volume)) g)
      (integrable_lp_mul_schwartz (T (f₂.toLp 2 volume)) g)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add (T (f₁.toLp 2 volume)) (T (f₂.toLp 2 volume))] with x hx
    rw [hx, Pi.add_apply, add_mul]
  map_smul' c f := by
    ext g
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    have htoLp : (c • f).toLp 2 (volume : Measure V) = c • f.toLp 2 volume := by
      refine Lp.ext ?_
      filter_upwards [(c • f).coeFn_toLp two_ne_zero volume, Lp.coeFn_smul c (f.toLp 2 volume),
        f.coeFn_toLp two_ne_zero volume] with x h0 h1 h2
      simp [h0, h1, h2]
    rw [htoLp, map_smul, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c (T (f.toLp 2 volume))] with x hx
    simp [hx, mul_assoc]

/-- Evaluating `toSchwartzBilinear T f g`. -/
@[simp]
theorem toSchwartzBilinear_apply
    (T : Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V)) (f g : 𝓢(V, ℂ)) :
    toSchwartzBilinear T f g = ∫ x, T (f.toLp 2 volume) x * g x :=
  (rfl)

/-- Real `L²` norm bound for a normalized bump at scale `R`. -/
private theorem norm_toLp_le_of_isNormalizedBump {φ : 𝓢(V, ℂ)} {x₀ : V} {R : ℝ}
    (hφ : IsNormalizedBump φ 0 x₀ R) :
    ‖φ.toLp 2 volume‖ ≤
      ((volume (ball (0 : V) 1)).toReal * R ^ Module.finrank ℝ V) ^ (2⁻¹ : ℝ) := by
  rw [Lp.norm_def]
  have hfin : volume (ball (0 : V) 1) * ENNReal.ofReal (R ^ Module.finrank ℝ V) ≠ ∞ :=
    ENNReal.mul_ne_top measure_ball_lt_top.ne ENNReal.ofReal_ne_top
  have hle : eLpNorm (φ.toLp 2 volume) 2 volume ≤
      (volume (ball (0 : V) 1) * ENNReal.ofReal (R ^ Module.finrank ℝ V)) ^ (2⁻¹ : ℝ) := by
    rw [eLpNorm_congr_ae (φ.coeFn_toLp two_ne_zero volume)]
    exact hφ.eLpNorm_two_le
  refine (ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfin) hle).trans_eq ?_
  rw [← ENNReal.toReal_rpow, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hφ.radius_pos.le _)]

/-- Every bounded operator on `L²(V)` satisfies the weak boundedness property of order `0`
with constant `‖T‖ * |B(0, 1)|`. -/
theorem hasWeakBoundedness_toSchwartzBilinear
    (T : Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V)) :
    HasWeakBoundedness (toSchwartzBilinear T) 0
      (‖T‖ * (volume (ball (0 : V) 1)).toReal) := by
  refine ⟨by positivity, fun x₀ R φ ψ hφ hψ ↦ ?_⟩
  rw [toSchwartzBilinear_apply]
  have hR : 0 ≤ R := hφ.radius_pos.le
  have hprod : ((volume (ball (0 : V) 1)).toReal * R ^ Module.finrank ℝ V) ^ (2⁻¹ : ℝ) *
      ((volume (ball (0 : V) 1)).toReal * R ^ Module.finrank ℝ V) ^ (2⁻¹ : ℝ) =
      (volume (ball (0 : V) 1)).toReal * R ^ Module.finrank ℝ V := by
    rw [← Real.rpow_add' (by positivity) (by norm_num)]; norm_num
  calc ‖∫ x, T (φ.toLp 2 volume) x * ψ x‖
      ≤ ‖T (φ.toLp 2 volume)‖ * ‖ψ.toLp 2 volume‖ :=
        norm_integral_mul_schwartz_le _ ψ
    _ ≤ (‖T‖ * ‖φ.toLp 2 volume‖) * ‖ψ.toLp 2 volume‖ :=
        mul_le_mul_of_nonneg_right (T.le_opNorm _) (norm_nonneg _)
    _ = ‖T‖ * (‖φ.toLp 2 volume‖ * ‖ψ.toLp 2 volume‖) := by ring
    _ ≤ ‖T‖ * (((volume (ball (0 : V) 1)).toReal * R ^ Module.finrank ℝ V) ^ (2⁻¹ : ℝ) *
          ((volume (ball (0 : V) 1)).toReal * R ^ Module.finrank ℝ V) ^ (2⁻¹ : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (norm_toLp_le_of_isNormalizedBump hφ)
            (norm_toLp_le_of_isNormalizedBump hψ) (norm_nonneg _) (by positivity))
          (norm_nonneg T)
    _ = ‖T‖ * (volume (ball (0 : V) 1)).toReal * R ^ Module.finrank ℝ V := by
        rw [hprod]; ring

/-- If `T` has standard kernel `K` in the sense of `TauCeti.HasStandardKernel`, then its
induced Schwartz bilinear form `toSchwartzBilinear T` has off-diagonal kernel `K`. -/
theorem HasStandardKernel.hasOffDiagKernel_toSchwartzBilinear
    {T : Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V)}
    {K : V → V → ℂ} {C : ℝ≥0} {δ : ℝ} (h : HasStandardKernel T K C δ) :
    HasOffDiagKernel (toSchwartzBilinear T) K := by
  intro f g hf _ hdisj
  rw [toSchwartzBilinear_apply]
  have hvan : ∀ᵐ y ∂(volume : Measure V), y ∉ tsupport f → f.toLp 2 volume y = 0 := by
    filter_upwards [f.coeFn_toLp two_ne_zero volume] with y hy hynot
    rw [hy]
    exact (notMem_tsupport_iff_eventuallyEq.1 hynot).self_of_nhds
  refine integral_congr_ae ?_
  filter_upwards [h.ae_apply_eq_integral (f.toLp 2 volume) (tsupport f) hf hvan] with x hx
  by_cases hxg : x ∈ tsupport g
  · have hxf : x ∉ tsupport f := fun hmem ↦ hdisj.le_bot ⟨hmem, hxg⟩
    rw [hx hxf]
    simp_rw [smul_eq_mul, ← integral_mul_const]
    exact integral_congr_ae ((f.coeFn_toLp two_ne_zero volume).mono fun y hy ↦ by
      dsimp only; rw [hy])
  · have hgx : g x = 0 := (notMem_tsupport_iff_eventuallyEq.1 hxg).self_of_nhds
    simp [hgx]

/-- Integrability of `y ↦ K x₀ y * η y` outside `ball x₀ (2 * r)` for compactly supported
`η : 𝓢(V, ℂ)`. -/
private theorem integrableOn_kernel_center_mul_compl
    {K : V → V → ℂ} {C : ℝ≥0} {δ : ℝ} (hK : IsStandardKernel K C δ)
    {x₀ : V} {r : ℝ} (hr : 0 < r) {η : 𝓢(V, ℂ)} (hηc : HasCompactSupport η) :
    IntegrableOn (fun y ↦ K x₀ y * η y) (ball x₀ (2 * r))ᶜ volume := by
  have hcont : ContinuousOn (fun y ↦ K x₀ y * η y) ((ball x₀ (2 * r))ᶜ ∩ tsupport η) := by
    refine ContinuousOn.mul ?_ η.continuous.continuousOn
    refine hK.continuousOn_uncurry.comp (continuousOn_const.prodMk continuousOn_id) ?_
    intro y ⟨hy, _⟩ hxy; dsimp only [id_eq] at hxy
    exact hy (mem_ball.2 (by rw [← hxy, dist_self]; linarith))
  have hcomp : IsCompact ((ball x₀ (2 * r))ᶜ ∩ tsupport η) :=
    hηc.inter_left isOpen_ball.isClosed_compl
  have hind : Integrable (((ball x₀ (2 * r))ᶜ ∩ tsupport η).indicator
      fun y ↦ K x₀ y * η y) volume :=
    (integrable_indicator_iff hcomp.isClosed.measurableSet).2 (hcont.integrableOn_compact hcomp)
  rw [← integrable_indicator_iff measurableSet_ball.compl]
  refine hind.congr (ae_of_all _ fun y ↦ ?_)
  by_cases hyb : y ∈ ball x₀ (2 * r)
  · simp [hyb]
  · by_cases hyn : y ∈ tsupport η
    · simp [hyb, hyn]
    · have h0 : η y = 0 := (notMem_tsupport_iff_eventuallyEq.1 hyn).self_of_nhds
      simp [hyb, hyn, h0]

/-- Tail integral decomposition on `(ball x₀ (2 * r))ᶜ` for `x ∈ ball x₀ r`. -/
private theorem kernel_tail_combine
    {K : V → V → ℂ} {C : ℝ≥0} {δ : ℝ} (hK : IsStandardKernel K C δ)
    {x₀ x : V} {r : ℝ} (hx : x ∈ ball x₀ r) {η : 𝓢(V, ℂ)}
    (hη : ∀ y ∈ ball x₀ (2 * r), η y = 1)
    (hint_diff : IntegrableOn (fun y ↦ K x y * η y) (ball x₀ (2 * r))ᶜ volume)
    (hint_K0 : IntegrableOn (fun y ↦ K x₀ y * η y) (ball x₀ (2 * r))ᶜ volume) :
    (∫ y in (ball x₀ (2 * r))ᶜ, K x y * η y) - (∫ y in (ball x₀ (2 * r))ᶜ, K x₀ y * η y) +
      (∫ y, (K x y - K x₀ y) * (1 - η y)) =
      ∫ y in (ball x₀ (2 * r))ᶜ, (K x y - K x₀ y) • (1 : ℂ) := by
  obtain ⟨Mη, _, hMη⟩ := exists_norm_le_of_schwartz η
  have hint_tail : IntegrableOn (fun y ↦ (K x y - K x₀ y) * (1 - η y))
      (ball x₀ (2 * r))ᶜ volume := by
    rw [← integrable_indicator_iff measurableSet_ball.compl]
    have hi := hK.integrable_sub_mul_of_eqOn_zero hx
      ((continuous_const : Continuous fun _ : V ↦ (1 : ℂ)).sub η.continuous).aestronglyMeasurable
      (M := 1 + Mη)
      (fun y ↦ (norm_sub_le (1 : ℂ) (η y)).trans
        (by rw [norm_one]; exact add_le_add le_rfl (hMη y)))
      (fun y hy ↦ by dsimp only [Pi.sub_apply]; simp [hη y hy])
    refine hi.congr (ae_of_all _ fun y ↦ ?_)
    by_cases hy : y ∈ ball x₀ (2 * r) <;> simp [hy, hη]
  have htail_eq : ∫ y, (K x y - K x₀ y) * (1 - η y) =
      ∫ y in (ball x₀ (2 * r))ᶜ, (K x y - K x₀ y) * (1 - η y) := by
    rw [← integral_indicator measurableSet_ball.compl]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    by_cases hy : y ∈ ball x₀ (2 * r) <;> simp [hy, hη]
  have hsub : IntegrableOn (fun y ↦ K x y * η y - K x₀ y * η y) (ball x₀ (2 * r))ᶜ volume :=
    hint_diff.sub hint_K0
  rw [htail_eq, ← integral_sub hint_diff hint_K0, ← integral_add hsub hint_tail]
  refine setIntegral_congr_fun measurableSet_ball.compl fun y _ ↦ ?_
  simp only [smul_eq_mul, mul_one]; ring

/-- Pointwise a.e. identity on `ball x₀ r` relating `T (η.toLp 2) + tail(η)` to a
representative `b` of `T 1` modulo constants. -/
private theorem ae_add_tail_eq_of_isApplyModConst
    {T : Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V)}
    {K : V → V → ℂ} {C : ℝ≥0} {δ : ℝ} (h : HasStandardKernel T K C δ)
    {b : V → ℂ} (hb : IsApplyModConst T K (fun _ ↦ (1 : ℂ)) b)
    {x₀ : V} {r : ℝ} (hr : 0 < r) {η : 𝓢(V, ℂ)} (hηc : HasCompactSupport η)
    (hη : ∀ y ∈ ball x₀ (2 * r), η y = 1) :
    ∃ c : ℂ, ∀ᵐ x ∂(volume : Measure V), x ∈ ball x₀ r →
      T (η.toLp 2 volume) x + ∫ y, (K x y - K x₀ y) * (1 - η y) = b x + c := by
  -- Step 1: apply `IsApplyModConst` on `ball x₀ (2 * r)` with the indicator cutoff `f'`.
  have hf'_mem : MemLp ((ball x₀ (2 * r)).indicator (fun _ : V ↦ (1 : ℂ))) 2 volume :=
    memLp_indicator_const 2 (measurableSet_ball : MeasurableSet (ball x₀ (2 * r))).nullMeasurableSet
      (1 : ℂ) (Or.inr measure_ball_lt_top.ne)
  set f' : Lp ℂ 2 (volume : Measure V) := hf'_mem.toLp _
  have hf' : f' =ᵐ[volume] (ball x₀ (2 * r)).indicator (fun _ ↦ (1 : ℂ)) := hf'_mem.coeFn_toLp
  obtain ⟨a, ha⟩ := (isApplyModConst_iff.1 hb) x₀ (2 * r) f' hf'
  rw [mul_div_cancel_left₀ r two_ne_zero] at ha
  -- Step 2: since `η = 1` on `ball x₀ (2 * r)`, `η - f'` vanishes there, so `T(η - f')` is
  -- given by the off-diagonal kernel integral on `(ball x₀ (2 * r))ᶜ`.
  have hdiff_van : ∀ᵐ y ∂(volume : Measure V), y ∈ ball x₀ (2 * r) →
      (η.toLp 2 volume - f') y = 0 := by
    filter_upwards [Lp.coeFn_sub (η.toLp 2 volume) f', η.coeFn_toLp two_ne_zero volume, hf']
      with y hsub hηy hf'y hy
    rw [hsub, Pi.sub_apply, hηy, hf'y, Set.indicator_of_mem hy, hη y hy, sub_self]
  have hdiff_ker := h.ae_apply_eq_integral_of_isOpen (η.toLp 2 volume - f') isOpen_ball hdiff_van
  have hint_K0 := integrableOn_kernel_center_mul_compl h.isStandardKernel (x₀ := x₀) hr hηc
  set c₀ : ℂ := ∫ y in (ball x₀ (2 * r))ᶜ, K x₀ y * η y
  refine ⟨c₀ - a, ?_⟩
  have hTsub : ∀ᵐ x ∂(volume : Measure V),
      T (η.toLp 2 volume - f') x = T (η.toLp 2 volume) x - T f' x := by
    rw [map_sub]; exact Lp.coeFn_sub (T (η.toLp 2 volume)) (T f')
  -- Step 3: combine the kernel integral of `η - f'` with the `1 - η` tail on `ball x₀ r`.
  filter_upwards [(ae_restrict_iff' measurableSet_ball).1 ha, hdiff_ker, hTsub]
    with x hbx hkerx hsubx hx
  have hx2 : x ∈ ball x₀ (2 * r) := mem_ball.2 ((mem_ball.1 hx).trans (by linarith))
  have hkerx' := hkerx hx2; rw [hsubx] at hkerx'
  have hη_ae : (fun y ↦ K x y • (η.toLp 2 volume - f') y) =ᵐ[volume]
      (ball x₀ (2 * r))ᶜ.indicator (fun y ↦ K x y * η y) := by
    filter_upwards [Lp.coeFn_sub (η.toLp 2 volume) f', η.coeFn_toLp two_ne_zero volume, hf']
      with y h0 h1' h2'
    rw [h0, Pi.sub_apply, h1', h2']
    by_cases hy : y ∈ ball x₀ (2 * r) <;> simp [hy, hη, smul_eq_mul]
  have hint_diff : IntegrableOn (fun y ↦ K x y * η y) (ball x₀ (2 * r))ᶜ volume :=
    (integrable_indicator_iff measurableSet_ball.compl).1
      ((h.integrable_smul_of_isOpen isOpen_ball hdiff_van hx2).congr hη_ae)
  have hcomb := kernel_tail_combine h.isStandardKernel hx hη hint_diff hint_K0
  have hη_eq : ∫ y, K x y • (η.toLp 2 volume - f') y = ∫ y in (ball x₀ (2 * r))ᶜ, K x y * η y := by
    rw [integral_congr_ae hη_ae, integral_indicator measurableSet_ball.compl]
  rw [hη_eq] at hkerx'
  have h1' : T (η.toLp 2 volume) x = T f' x + ∫ y in (ball x₀ (2 * r))ᶜ, K x y * η y :=
    eq_add_of_sub_eq' hkerx'
  rw [hbx hx, h1', ← hcomb]; ring

/-- If `T` has standard kernel `K` and `b : V → ℂ` represents `T 1` modulo constants
(`TauCeti.IsApplyModConst`), then `toSchwartzBilinear T` satisfies `HasOneInBMO` with
representative `b`. -/
theorem HasStandardKernel.hasOneInBMO_toSchwartzBilinear_of_isApplyModConst
    {T : Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V)}
    {K : V → V → ℂ} {C : ℝ≥0} {δ : ℝ} (h : HasStandardKernel T K C δ)
    {b : V → ℂ} (hb : IsApplyModConst T K (fun _ ↦ (1 : ℂ)) b) :
    HasOneInBMO (toSchwartzBilinear T) K b := by
  have h1 : MemLp (fun _ : V ↦ (1 : ℂ)) ∞ volume := memLp_top_const (1 : ℂ)
  refine ⟨hb.memBMO h h1, fun x₀ r η g hηc hη hgc hgs hg0 ↦ ?_⟩
  rcases le_or_gt r 0 with hr | hr
  · have hgzero : g = 0 := by
      ext x; by_contra hne
      have hx : x ∈ ball x₀ r := hgs (subset_tsupport _ hne)
      rw [mem_ball] at hx; linarith [dist_nonneg (x := x) (y := x₀)]
    simp [pairingOne, hgzero]
  obtain ⟨c, hc⟩ := ae_add_tail_eq_of_isApplyModConst h hb hr hηc hη
  have hbg := integrable_mul_schwartz_of_locallyIntegrable (hb.memBMO h h1).locallyIntegrable hgc
  have htail_int : Integrable (fun x ↦ (∫ y, (K x y - K x₀ y) * (1 - η y)) * g x) volume := by
    simpa only [← integral_mul_const] using
      (h.isStandardKernel.integrable_uncurry_sub_mul_one_sub hr hη hgs).integral_prod_left
  have hTηg := integrable_lp_mul_schwartz (T (η.toLp 2 volume)) g
  rw [pairingOne, toSchwartzBilinear_apply, ← integral_add hTηg htail_int]
  have hconst_int : (∫ x, c * g x) = 0 := by rw [integral_const_mul, hg0, mul_zero]
  rw [← add_zero (∫ x, b x * g x), ← hconst_int, ← integral_add hbg (g.integrable.const_mul c)]
  refine integral_congr_ae (hc.mono fun x hcx ↦ ?_)
  by_cases hx : x ∈ ball x₀ r
  · calc T (η.toLp 2 volume) x * g x + (∫ y, (K x y - K x₀ y) * (1 - η y)) * g x
        = (T (η.toLp 2 volume) x + ∫ y, (K x y - K x₀ y) * (1 - η y)) * g x := by ring
      _ = (b x + c) * g x := by rw [hcx hx]
      _ = b x * g x + c * g x := by ring
  · have hgx : g x = 0 := by
      by_contra hne
      exact hx (hgs (subset_tsupport _ hne))
    simp [hgx]

/-- **Necessity of `T1 ∈ BMO`.** Every `L²`-bounded Calderón–Zygmund operator `T` has
`T1 ∈ BMO` with explicit BMO seminorm bound `2 (2^{n/2} ‖T‖ + B)` where
`B = C |B(0, 1)| 2ⁿ / (2^δ - 1)`. -/
theorem HasStandardKernel.exists_hasOneInBMO_toSchwartzBilinear
    {T : Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V)}
    {K : V → V → ℂ} {C : ℝ≥0} {δ : ℝ} (h : HasStandardKernel T K C δ) :
    ∃ b : V → ℂ, HasOneInBMO (toSchwartzBilinear T) K b ∧
      bmoSeminorm b volume ≤
        2 * ((2 ^ Module.finrank ℝ V : ℝ≥0∞) ^ (2⁻¹ : ℝ) * ‖T‖ₑ +
          C * volume (ball (0 : V) 1) *
            ENNReal.ofReal (2 ^ (Module.finrank ℝ V : ℝ) / (2 ^ δ - 1))) := by
  have h1 : MemLp (fun _ : V ↦ (1 : ℂ)) ∞ volume := memLp_top_const (1 : ℂ)
  obtain ⟨b, hb⟩ := h.exists_isApplyModConst h1
  refine ⟨b, h.hasOneInBMO_toSchwartzBilinear_of_isApplyModConst hb, ?_⟩
  refine (hb.bmoSeminorm_le h h1).trans ?_
  have he1 : eLpNorm (fun _ : V ↦ (1 : ℂ)) ∞ (volume : Measure V) ≤ 1 := by
    rw [eLpNorm_exponent_top aestronglyMeasurable_const, ← ENNReal.ofReal_one]
    exact eLpNormEssSup_le_of_ae_bound (C := 1) (ae_of_all _ fun _ ↦ by simp)
  exact (mul_le_mul_right he1 _).trans_eq (mul_one _)

/-! ### Checks (§8.1): multiplication by `b ∈ L^∞` and by the coordinate on `ℝ` -/

/-- Integrability of `x ↦ b x * f x * g x` for `b ∈ L^∞` and `f, g ∈ 𝓢(V, ℂ)`. -/
private theorem integrable_mul_schwartz_mul {b : V → ℂ} (hb : MemLp b ∞ volume)
    (f g : 𝓢(V, ℂ)) : Integrable (fun x ↦ b x * f x * g x) volume := by
  obtain ⟨Mg, _, hMg⟩ := exists_norm_le_of_schwartz g
  have hm : AEStronglyMeasurable (fun x ↦ b x * f x * g x) volume :=
    (hb.aestronglyMeasurable.mul f.continuous.aestronglyMeasurable).mul
      g.continuous.aestronglyMeasurable
  refine (f.integrable.norm.const_mul ((eLpNorm b ∞ volume).toReal * Mg)).mono' hm ?_
  filter_upwards [ae_le_eLpNormEssSup (f := b) (μ := volume)] with x hx
  have hbx : ‖b x‖ ≤ (eLpNorm b ∞ volume).toReal := by
    rw [eLpNorm_exponent_top hb.aestronglyMeasurable]
    have hne : eLpNormEssSup b (volume : Measure V) ≠ ∞ := by
      have := hb.eLpNorm_ne_top; rwa [eLpNorm_exponent_top hb.aestronglyMeasurable] at this
    have hle := ENNReal.toReal_mono hne hx
    rwa [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at hle
  calc ‖b x * f x * g x‖
      = ‖b x‖ * ‖f x‖ * ‖g x‖ := by rw [norm_mul, norm_mul]
    _ ≤ (eLpNorm b ∞ volume).toReal * ‖f x‖ * Mg := by
        gcongr; exact hMg x
    _ = (eLpNorm b ∞ volume).toReal * Mg * ‖f x‖ := by ring

/-- Bilinear form `(f, g) ↦ ∫ x, b x * f x * g x` induced by a multiplier `b : V → ℂ`
whose product with any pair of Schwartz functions is integrable. -/
private noncomputable def schwartzMulBilinear (b : V → ℂ)
    (hint : ∀ f g : 𝓢(V, ℂ), Integrable (fun x ↦ b x * f x * g x) volume) :
    𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ where
  toFun f :=
    { toFun := fun g ↦ ∫ x, b x * f x * g x
      map_add' := fun g₁ g₂ ↦ by
        simpa [mul_add] using integral_add (hint f g₁) (hint f g₂)
      map_smul' := fun c g ↦ by
        simpa [mul_left_comm] using integral_const_mul c (fun x ↦ b x * f x * g x) }
  map_add' f₁ f₂ := by
    ext g
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, add_apply]
    simpa [mul_add, add_mul] using integral_add (hint f₁ g) (hint f₂ g)
  map_smul' c f := by
    ext g
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_apply,
      smul_eq_mul, RingHom.id_apply]
    have hmul : (fun x ↦ b x * (c * f x) * g x) = fun x ↦ c * (b x * f x * g x) := by
      ext x; ring
    rw [hmul, integral_const_mul]

/-- The bilinear form of multiplication by an essentially bounded function `b : V → ℂ`,
given by `(f, g) ↦ ∫ x, b x * f x * g x`. -/
noncomputable def mulSchwartzBilinear (b : V → ℂ) (hb : MemLp b ∞ volume) :
    𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ :=
  schwartzMulBilinear b (integrable_mul_schwartz_mul hb)

/-- Evaluating `mulSchwartzBilinear`. -/
@[simp]
theorem mulSchwartzBilinear_apply {b : V → ℂ} (hb : MemLp b ∞ volume) (f g : 𝓢(V, ℂ)) :
    mulSchwartzBilinear b hb f g = ∫ x, b x * f x * g x :=
  (rfl)

/-- Multiplication by `b ∈ L^∞` has the zero kernel off the diagonal. -/
theorem hasOffDiagKernel_mulSchwartzBilinear_zero {b : V → ℂ} (hb : MemLp b ∞ volume) :
    HasOffDiagKernel (mulSchwartzBilinear b hb) 0 := by
  intro f g _ _ hdisj
  simp only [mulSchwartzBilinear_apply, Pi.zero_apply, zero_mul, integral_zero]
  refine integral_eq_zero_of_ae (ae_of_all _ fun x ↦ ?_)
  by_cases hxf : x ∈ tsupport f
  · have hxg : x ∉ tsupport g := fun hmem ↦ hdisj.le_bot ⟨hxf, hmem⟩
    simp [(notMem_tsupport_iff_eventuallyEq.1 hxg).self_of_nhds]
  · simp [(notMem_tsupport_iff_eventuallyEq.1 hxf).self_of_nhds]

/-- Multiplication by `b ∈ L^∞` satisfies the weak boundedness property of order `0` with
constant `‖b‖_∞ |B(0, 1)|`. -/
theorem hasWeakBoundedness_mulSchwartzBilinear {b : V → ℂ} (hb : MemLp b ∞ volume) :
    HasWeakBoundedness (mulSchwartzBilinear b hb) 0
      ((eLpNorm b ∞ volume).toReal * (volume (ball (0 : V) 1)).toReal) := by
  refine ⟨by positivity, fun x₀ R φ ψ hφ hψ ↦ ?_⟩
  rw [mulSchwartzBilinear_apply]
  -- Bound the integrand pointwise a.e. by `‖b‖_∞` on `ball x₀ R` and integrate.
  have hle : ∀ᵐ x ∂(volume : Measure V), ‖b x * φ x * ψ x‖ ≤
      (eLpNorm b ∞ volume).toReal * (ball x₀ R).indicator (1 : V → ℝ) x := by
    filter_upwards [ae_le_eLpNormEssSup (f := b) (μ := volume)] with x hx
    have hbx : ‖b x‖ ≤ (eLpNorm b ∞ volume).toReal := by
      rw [eLpNorm_exponent_top hb.aestronglyMeasurable]
      have hne : eLpNormEssSup b (volume : Measure V) ≠ ∞ := by
        have := hb.eLpNorm_ne_top; rwa [eLpNorm_exponent_top hb.aestronglyMeasurable] at this
      have hle := ENNReal.toReal_mono hne hx
      rwa [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at hle
    by_cases hxB : x ∈ ball x₀ R
    · rw [Set.indicator_of_mem hxB, Pi.one_apply, mul_one, norm_mul, norm_mul]
      calc ‖b x‖ * ‖φ x‖ * ‖ψ x‖
          ≤ (eLpNorm b ∞ volume).toReal * 1 * 1 := by
            gcongr
            · exact hφ.norm_le_one x
            · exact hψ.norm_le_one x
        _ = (eLpNorm b ∞ volume).toReal := by ring
    · have h0 : φ x = 0 := by
        by_contra hne
        exact hxB (hφ.tsupport_subset (subset_tsupport _ hne))
      simp [hxB, h0]
  have hint : Integrable (fun x ↦ (eLpNorm b ∞ volume).toReal *
      (ball x₀ R).indicator (1 : V → ℝ) x) volume :=
    ((integrable_indicator_iff measurableSet_ball).2
      (integrableOn_const (hs := measure_ball_lt_top.ne))).const_mul _
  calc ‖∫ x, b x * φ x * ψ x‖
      ≤ ∫ x, ‖b x * φ x * ψ x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, (eLpNorm b ∞ volume).toReal * (ball x₀ R).indicator (1 : V → ℝ) x :=
        integral_mono_ae (integrable_mul_schwartz_mul hb φ ψ).norm hint hle
    _ = (eLpNorm b ∞ volume).toReal * (volume (ball x₀ R)).toReal := by
        rw [integral_const_mul, integral_indicator measurableSet_ball]
        simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
    _ = (eLpNorm b ∞ volume).toReal * (volume (ball (0 : V) 1)).toReal *
          R ^ Module.finrank ℝ V := by
        rw [Measure.addHaar_ball_of_pos volume x₀ hφ.radius_pos, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (pow_nonneg hφ.radius_pos.le _)]; ring

/-- Multiplication by `b ∈ L^∞` satisfies `T1 = b ∈ BMO`. -/
theorem hasOneInBMO_mulSchwartzBilinear {b : V → ℂ} (hb : MemLp b ∞ volume) :
    HasOneInBMO (mulSchwartzBilinear b hb) 0 b := by
  refine ⟨hb.memBMO, fun x₀ r η g _ hη _ hgs _ ↦ ?_⟩
  simp only [pairingOne, mulSchwartzBilinear_apply, Pi.zero_apply, sub_zero, zero_mul,
    integral_zero, add_zero]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  by_cases hx : x ∈ ball x₀ r
  · have hr : 0 < r := lt_of_le_of_lt dist_nonneg (mem_ball.1 hx)
    rw [hη x (mem_ball.2 ((mem_ball.1 hx).trans (by linarith))), mul_one]
  · have hgx : g x = 0 := by
      by_contra hne
      exact hx (hgs (subset_tsupport _ hne))
    simp [hgx]

/-- Integrability of `x ↦ (x : ℂ) * f x * g x` for Schwartz functions `f, g : 𝓢(ℝ, ℂ)`. -/
private theorem integrable_coord_mul_schwartz (f g : 𝓢(ℝ, ℂ)) :
    Integrable (fun x : ℝ ↦ (x : ℂ) * f x * g x) volume := by
  obtain ⟨M, _, hbdd⟩ := exists_norm_le_of_schwartz g
  have hm : AEStronglyMeasurable (fun x : ℝ ↦ (x : ℂ) * f x * g x) volume :=
    ((Complex.continuous_ofReal.mul f.continuous).mul g.continuous).aestronglyMeasurable
  refine ((f.integrable_pow_mul volume 1).const_mul M).mono' hm (ae_of_all _ fun x ↦ ?_)
  calc ‖(x : ℂ) * f x * g x‖
      = ‖x‖ * ‖f x‖ * ‖g x‖ := by rw [norm_mul, norm_mul, Complex.norm_real]
    _ ≤ ‖x‖ * ‖f x‖ * M := mul_le_mul_of_nonneg_left (hbdd x) (by positivity)
    _ = M * (‖x‖ ^ 1 * ‖f x‖) := by ring

/-- Multiplication by the coordinate `x ↦ (x : ℂ)` on `ℝ`, as a bilinear form on
`𝓢(ℝ, ℂ) × 𝓢(ℝ, ℂ)`. -/
noncomputable def mulCoordSchwartzBilinear :
    𝓢(ℝ, ℂ) →ₗ[ℂ] 𝓢(ℝ, ℂ) →ₗ[ℂ] ℂ :=
  schwartzMulBilinear (fun x : ℝ ↦ (x : ℂ)) integrable_coord_mul_schwartz

/-- Evaluating `mulCoordSchwartzBilinear`. -/
@[simp]
theorem mulCoordSchwartzBilinear_apply (f g : 𝓢(ℝ, ℂ)) :
    mulCoordSchwartzBilinear f g = ∫ x : ℝ, (x : ℂ) * f x * g x :=
  (rfl)

/-- Multiplication by the coordinate on `ℝ` has the zero kernel off the diagonal. -/
theorem hasOffDiagKernel_mulCoordSchwartzBilinear_zero :
    HasOffDiagKernel mulCoordSchwartzBilinear 0 := by
  intro f g _ _ hdisj
  simp only [mulCoordSchwartzBilinear_apply, Pi.zero_apply, zero_mul, integral_zero]
  refine integral_eq_zero_of_ae (ae_of_all _ fun x ↦ ?_)
  by_cases hxf : x ∈ tsupport f
  · have hxg : x ∉ tsupport g := fun hmem ↦ hdisj.le_bot ⟨hxf, hmem⟩
    simp [(notMem_tsupport_iff_eventuallyEq.1 hxg).self_of_nhds]
  · simp [(notMem_tsupport_iff_eventuallyEq.1 hxf).self_of_nhds]

/-- A fixed real-valued smooth bump on `ℝ` supported in `closedBall 0 (1 / 2)` has positive
`L²` mass. -/
private theorem integral_sq_contDiffBump_pos :
    0 < ∫ y : ℝ, ((⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump (0 : ℝ)) y) ^ 2 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hint : Integrable (fun y : ℝ ↦ (b y) ^ 2) volume :=
    (b.continuous.pow 2).integrable_of_hasCompactSupport
      (b.hasCompactSupport.comp_left (zero_pow two_ne_zero))
  have hlt : 0 < (volume (ball (0 : ℝ) (1 / 4))).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 (by norm_num)).ne' measure_ball_lt_top.ne
  calc 0 < (volume (ball (0 : ℝ) (1 / 4))).toReal := hlt
    _ = ∫ _ in ball (0 : ℝ) (1 / 4), (1 : ℝ) := by
        rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
    _ ≤ ∫ y in ball (0 : ℝ) (1 / 4), (b y) ^ 2 :=
        setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
          hint.integrableOn measurableSet_ball fun y hy ↦ by
            rw [b.one_of_mem_closedBall (ball_subset_closedBall hy)]; norm_num
    _ ≤ ∫ y : ℝ, (b y) ^ 2 := setIntegral_le_integral hint (ae_of_all _ fun _ ↦ sq_nonneg _)

/-- Helper constructing a real-valued normalized bump on `ℝ` at `x₀` of scale `1` with
uniformly positive `L²` mass `c > 0` independent of `x₀`. -/
private theorem exists_real_normalizedBump_pos_sq (N : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ x₀ : ℝ, ∃ φ : 𝓢(ℝ, ℂ),
      IsNormalizedBump φ N x₀ 1 ∧
      (∀ x, (φ x).im = 0) ∧
      c ≤ ∫ x : ℝ, ((φ x).re) ^ 2 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  -- Build the base bump at the origin and bound its derivatives up to order `N`.
  let φ₀ : 𝓢(ℝ, ℂ) := (b.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp b.contDiff)
  have hderiv_bdd (k : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, ‖iteratedFDeriv ℝ k φ₀ x‖ ≤ M := by
    obtain ⟨M, hM⟩ := φ₀.decay' 0 k
    exact ⟨max M 0, le_max_right _ _, fun x ↦ by
      have hx := hM x; simp only [pow_zero, one_mul] at hx; exact hx.trans (le_max_left _ _)⟩
  choose M hM0 hM using hderiv_bdd
  let Mmax : ℝ := 1 + ∑ k ∈ Finset.range (N + 1), M k
  have hMmax_pos : 0 < Mmax := by
    have : 0 ≤ ∑ k ∈ Finset.range (N + 1), M k := Finset.sum_nonneg fun k _ ↦ hM0 k
    linarith
  have hI_pos := integral_sq_contDiffBump_pos
  refine ⟨Mmax⁻¹ ^ 2 * ∫ y : ℝ, (b y) ^ 2, by positivity, fun x₀ ↦ ?_⟩
  let φ : 𝓢(ℝ, ℂ) :=
    (((b.hasCompactSupport.comp_homeomorph (Homeomorph.subRight x₀)).comp_left
      Complex.ofReal_zero).mul_left (f := fun _ : ℝ ↦ ((Mmax⁻¹ : ℝ) : ℂ))).toSchwartzMap
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
        (b.contDiff.comp (contDiff_id.sub contDiff_const))))
  -- Verify support, derivative normalization, reality, and `L²` mass.
  refine ⟨φ, ⟨one_pos, ?_, fun k hk x ↦ ?_⟩, fun x ↦ by simp [φ], ?_⟩
  · intro x hx
    have hsub : tsupport (fun y : ℝ ↦ ((Mmax⁻¹ : ℝ) : ℂ) * (b (y - x₀) : ℂ)) ⊆
        closedBall x₀ (1 / 2) := by
      refine closure_minimal (fun y hy ↦ ?_) isClosed_closedBall
      simp only [Function.mem_support, ne_eq, mul_eq_zero, Complex.ofReal_eq_zero] at hy
      push Not at hy
      have hmem : y - x₀ ∈ closedBall (0 : ℝ) (1 / 2) := by
        have := subset_tsupport b hy.2; rwa [b.tsupport_eq] at this
      simpa [mem_closedBall, dist_eq_norm] using hmem
    exact mem_ball.2 ((mem_closedBall.1 (hsub hx)).trans_lt (by norm_num : (1 / 2 : ℝ) < 1))
  · have hfn : (⇑φ : ℝ → ℂ) = Mmax⁻¹ • fun y ↦ φ₀ (y - x₀) := by
      ext y
      -- Unfold the Schwartz map coercion on `φ` and `φ₀`.
      change ((Mmax⁻¹ : ℝ) : ℂ) * (b (y - x₀) : ℂ) = (Mmax⁻¹ : ℝ) • ((b (y - x₀) : ℂ))
      rw [Complex.real_smul]
    have hcd0 : ContDiff ℝ k (fun y : ℝ ↦ φ₀ (y - x₀)) :=
      ((φ₀.smooth ⊤).of_le (by exact_mod_cast le_top)).comp (contDiff_id.sub contDiff_const)
    have htr : iteratedFDeriv ℝ k (fun y : ℝ ↦ φ₀ (y - x₀)) x = iteratedFDeriv ℝ k φ₀ (x - x₀) := by
      simpa only [sub_eq_add_neg] using iteratedFDeriv_comp_add_right (f := ⇑φ₀) k (-x₀) x
    have hMle : M k ≤ Mmax := by
      linarith [Finset.single_le_sum (fun j _ ↦ hM0 j) (Finset.mem_range.2 (Nat.lt_succ_of_le hk))]
    rw [one_zpow, hfn, iteratedFDeriv_const_smul_apply hcd0.contDiffAt, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hMmax_pos.le), htr]
    exact (mul_le_mul_of_nonneg_left ((hM k _).trans hMle) (inv_nonneg.2 hMmax_pos.le)).trans_eq
      (inv_mul_cancel₀ hMmax_pos.ne')
  · have hre : ∀ x, ((φ x).re) ^ 2 = Mmax⁻¹ ^ 2 * (b (x - x₀)) ^ 2 := fun x ↦ by
      -- Unfold `φ x` to its explicit real-multiple bump formula.
      change (((Mmax⁻¹ : ℝ) : ℂ) * (b (x - x₀) : ℂ)).re ^ 2 = _; simp [mul_pow]
    simp_rw [hre]; rw [integral_const_mul, integral_sub_right_eq_self (fun y : ℝ ↦ (b y) ^ 2) x₀]

/-- Multiplication by the coordinate on `ℝ` fails the weak boundedness property for every
order `N` and every constant `C`. -/
theorem not_hasWeakBoundedness_mulCoordSchwartzBilinear (N : ℕ) (C : ℝ) :
    ¬ HasWeakBoundedness mulCoordSchwartzBilinear N C := by
  intro hW
  obtain ⟨c, hc, hbump⟩ := exists_real_normalizedBump_pos_sq N
  set x₀ : ℝ := max 2 ((C + 1) / c + 1)
  have hx₀_ge : 2 ≤ x₀ := le_max_left _ _
  obtain ⟨φ, hφ_bump, hφ_im, hφ_sq⟩ := hbump x₀
  have hbound := hW.2 x₀ 1 φ φ hφ_bump hφ_bump
  simp only [Module.finrank_self, pow_one, mul_one, mulCoordSchwartzBilinear_apply] at hbound
  have hcs_sq : HasCompactSupport (fun x : ℝ ↦ ((φ x).re) ^ 2) :=
    (hφ_bump.hasCompactSupport.comp_left Complex.zero_re).comp_left (zero_pow two_ne_zero)
  have hint_sq : Integrable (fun x : ℝ ↦ ((φ x).re) ^ 2) volume :=
    ((Complex.continuous_re.comp φ.continuous).pow 2).integrable_of_hasCompactSupport hcs_sq
  have hint_x : Integrable (fun x : ℝ ↦ x * ((φ x).re) ^ 2) volume :=
    (continuous_id.mul
      ((Complex.continuous_re.comp φ.continuous).pow 2)).integrable_of_hasCompactSupport
      hcs_sq.mul_left
  -- Since `φ` is real-valued, `∫ x * φ(x)^2` is real and `≥ (x₀ - 1) * c > C`.
  have hreal : (∫ x : ℝ, (x : ℂ) * φ x * φ x) = ((∫ x : ℝ, x * ((φ x).re) ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofRealCLM_apply, ← Complex.ofRealCLM.integral_comp_comm hint_x]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hre : φ x = ((φ x).re : ℂ) := Complex.ext rfl (by simp [hφ_im x])
    dsimp only; rw [Complex.ofRealCLM_apply]; conv_lhs => rw [hre]
    push_cast; ring
  rw [hreal, Complex.norm_real] at hbound
  have hge : (x₀ - 1) * c ≤ ∫ x : ℝ, x * ((φ x).re) ^ 2 := by
    calc (x₀ - 1) * c
        ≤ (x₀ - 1) * ∫ x : ℝ, ((φ x).re) ^ 2 :=
          mul_le_mul_of_nonneg_left hφ_sq (by linarith)
      _ = ∫ x : ℝ, (x₀ - 1) * ((φ x).re) ^ 2 := (integral_const_mul _ _).symm
      _ ≤ ∫ x : ℝ, x * ((φ x).re) ^ 2 := by
          refine integral_mono (hint_sq.const_mul _) hint_x fun x ↦ ?_
          by_cases hx : x ∈ ball x₀ 1
          · rw [mem_ball, Real.dist_eq, abs_lt] at hx
            exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
          · have h0 : φ x = 0 := by
              by_contra hne
              exact hx (hφ_bump.tsupport_subset (subset_tsupport _ hne))
            simp [h0]
  have hbig : C < (x₀ - 1) * c := by
    have h1 : (C + 1) / c ≤ x₀ - 1 := by linarith [le_max_right (2 : ℝ) ((C + 1) / c + 1)]
    calc C < C + 1 := by linarith
      _ = ((C + 1) / c) * c := (div_mul_cancel₀ _ hc.ne').symm
      _ ≤ (x₀ - 1) * c := mul_le_mul_of_nonneg_right h1 hc.le
  have hnonneg : 0 ≤ ∫ x : ℝ, x * ((φ x).re) ^ 2 :=
    (mul_nonneg (by linarith) hc.le).trans hge
  rw [Real.norm_of_nonneg hnonneg] at hbound
  linarith

end TauCeti
