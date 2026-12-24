module

public import TauCeti.MeasureTheory.Integral.CalderonZygmund.HardySpace
public import TauCeti.MeasureTheory.Integral.Bochner.MeanZero
public import TauCeti.MeasureTheory.Function.Lp.Operator.LocalBound
public import TauCeti.Analysis.Fourier.RieszTransform.Kernel

/-! Throwaway use test. -/

public section

open MeasureTheory Metric Set TauCeti
open scoped ENNReal NNReal

#check @ContinuousLinearMap.eLpNorm_one_le_of_isHardyAtom_of_hormander
#check @ContinuousLinearMap.eLpNorm_one_le_of_isHardyAtom_of_hormander_two
#check @ContinuousLinearMap.setLIntegral_enorm_apply_le_of_enorm_le_of_measure_le
#check @TauCeti.IsDoubling.one_le
#check @ContinuousLinearMap.setLIntegral_enorm_apply_le
#check @MeasureTheory.Integrable.lintegral_enorm_integral_le_of_integral_eq_zero
#check @TauCeti.IsDoubling.sigmaFinite_of_measure_ball_ne_top

namespace WipUse

section General

variable {X 𝕜 F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X} [RCLike 𝕜]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

-- The zero operator.
theorem zero_op {D : ℝ≥0} (hD : IsDoubling μ D) {f : Lp 𝕜 2 μ} {q : ℝ≥0∞} (hq : 2 ≤ q)
    (hf : IsHardyAtom f q μ) : eLpNorm ((0 : Lp 𝕜 2 μ →L[ℝ] Lp F 2 μ) f) 1 μ ≤ 0 := by
  refine ((0 : Lp 𝕜 2 μ →L[ℝ] Lp F 2 μ).eLpNorm_one_le_of_isHardyAtom_of_hormander_two hD
    (K := 0) (B := 0) stronglyMeasurable_zero
    (fun y y' ↦ by simp [← ofReal_norm])
    (fun b y r _ ↦ (Lp.coeFn_zero F 2 μ).mono fun x hx _ ↦ by
      refine hx.trans ?_; simp) hq hf).trans ?_
  simpa [← ofReal_norm] using .inr ContinuousLinearMap.opNorm_zero.le

-- The identity, with the kernel `0`.
theorem id_op {D : ℝ≥0} (hD : IsDoubling μ D) {f : Lp 𝕜 2 μ} {q : ℝ≥0∞} (hq : 2 ≤ q)
    (hf : IsHardyAtom f q μ) :
    eLpNorm f 1 μ ≤ (D : ℝ≥0∞) ^ (1 / 2 : ℝ) * ‖ContinuousLinearMap.id ℝ (Lp 𝕜 2 μ)‖ₑ := by
  simpa using (ContinuousLinearMap.id ℝ (Lp 𝕜 2 μ)).eLpNorm_one_le_of_isHardyAtom_of_hormander_two hD
    (K := 0) (B := 0) stronglyMeasurable_zero
    (fun y y' ↦ by simp [← ofReal_norm])
    (fun b y r hb ↦ hb.mono fun x hx h ↦ by simp [hx h]) hq hf

-- An atom given as a function, the form in which the atomic decomposition supplies it.
theorem atom_fun (T : Lp 𝕜 2 μ →L[ℝ] Lp F 2 μ) {D : ℝ≥0} (hD : IsDoubling μ D)
    {K : X → X → 𝕜 →L[ℝ] F} (hK : StronglyMeasurable (Function.uncurry K)) {B : ℝ≥0∞}
    (hB : ∀ y y', ∫⁻ x in {x | 2 * dist y y' < dist x y'}, ‖K x y - K x y'‖ₑ ∂μ ≤ B)
    (hrep : ∀ (b : Lp 𝕜 2 μ) (y : X) (r : ℝ), (∀ᵐ x ∂μ, x ∉ closedBall y r → b x = 0) →
      ∀ᵐ x ∂μ, x ∉ closedBall y r → T b x = ∫ z, K x z (b z) ∂μ)
    {a : X → 𝕜} {q : ℝ≥0∞} (hq : 2 ≤ q) (ha : IsHardyAtom a q μ) :
    eLpNorm (T ((ha.mono_exponent one_le_two hq).memLp.toLp a)) 1 μ ≤
      (D : ℝ≥0∞) ^ (1 / 2 : ℝ) * ‖T‖ₑ + B :=
  T.eLpNorm_one_le_of_isHardyAtom_of_hormander_two hD hK hB hrep hq
    (ha.congr_ae (MemLp.coeFn_toLp _).symm)

-- The identity on `Lᵖ`, every `1 ≤ p ≤ ∞`.
theorem id_op_p {p : ℝ≥0∞} [Fact (1 ≤ p)] {D : ℝ≥0} (hD : IsDoubling μ D) {f : Lp 𝕜 p μ}
    {q : ℝ≥0∞} (hq : p ≤ q) (hf : IsHardyAtom f q μ) : eLpNorm f 1 μ ≤
      (D : ℝ≥0∞) ^ (1 - p.toReal⁻¹) * ‖ContinuousLinearMap.id ℝ (Lp 𝕜 p μ)‖ₑ := by
  simpa using (ContinuousLinearMap.id ℝ (Lp 𝕜 p μ)).eLpNorm_one_le_of_isHardyAtom_of_hormander hD
    (K := 0) (B := 0) stronglyMeasurable_zero
    (fun y y' ↦ by simp [← ofReal_norm])
    (fun b y r hb ↦ hb.mono fun x hx h ↦ by simp [hx h]) hq hf

end General

section Euclidean

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem isDoubling_volume : IsDoubling (volume : Measure V) (2 ^ Module.finrank ℝ V) := by
  refine isDoubling_iff.2 fun x r ↦ ?_
  rcases le_or_gt r 0 with hr | _
  · simp [ball_eq_empty.2 (by linarith : 2 * r ≤ 0)]
  · rw [Measure.addHaar_ball_mul_of_pos _ x two_pos, Measure.addHaar_ball_center _ x r,
      ENNReal.ofReal_pow zero_le_two]
    simp

-- Every Calderón–Zygmund operator on scalar functions.
theorem standardKernel {T : Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V)}
    {K : V → V → ℂ} {C : ℝ≥0} {δ : ℝ} (h : HasStandardKernel T K C δ)
    {f : Lp ℂ 2 (volume : Measure V)} {q : ℝ≥0∞} (hq : 2 ≤ q) (hf : IsHardyAtom f q volume) :
    eLpNorm (T f) 1 volume ≤
      ((2 ^ Module.finrank ℝ V : ℝ≥0) : ℝ≥0∞) ^ (1 / 2 : ℝ) * ‖T.restrictScalars ℝ‖ₑ +
      C * volume (ball (0 : V) 1) *
        ENNReal.ofReal (2 ^ (Module.finrank ℝ V : ℝ) / (2 ^ δ - 1)) := by
  classical
  set K' : V → V → ℂ := fun x y ↦ if x = y then 0 else K x y
  have hne {x y : V} (hxy : x ≠ y) : K' x y = K x y := ite_eq_right hxy
  have hK' : StronglyMeasurable (Function.uncurry K') := by
    have : Function.uncurry K' = {p : V × V | p.1 ≠ p.2}.piecewise (Function.uncurry K) 0 := by
      ext ⟨x, y⟩
      by_cases hxy : x = y <;> simp [K', hxy, Set.piecewise]
    rw [this]
    exact (h.continuousOn_uncurry.measurable_piecewise continuousOn_const
      (isOpen_ne_fun continuous_fst continuous_snd).measurableSet).stronglyMeasurable
  refine (T.restrictScalars ℝ).eLpNorm_one_le_of_isHardyAtom_of_hormander_two isDoubling_volume
    (K := fun x y ↦ ContinuousLinearMap.lsmul ℝ ℂ (K' x y))
    ((ContinuousLinearMap.lsmul ℝ ℂ).continuous.comp_stronglyMeasurable hK') (fun y y' ↦ ?_)
    (fun b y r hb ↦ ?_) hq hf
  · refine (setLIntegral_mono' (measurableSet_lt measurable_const (by fun_prop)) fun x hx ↦ ?_).trans
      (h.setLIntegral_enorm_sub_le y y')
    have hx' : 2 * dist y y' < dist x y' := hx
    have hxy' : x ≠ y' := dist_pos.1 ((mul_nonneg zero_le_two dist_nonneg).trans_lt hx')
    have hxy : x ≠ y := by
      rintro rfl
      linarith [dist_nonneg (x := x) (y := y')]
    rw [← map_sub, hne hxy, hne hxy']
    exact eNorm_le_iff_norm_le.2 (ContinuousLinearMap.opNorm_lsmul_apply_le _)
  · filter_upwards [h.ae_apply_eq_integral b _ (isCompact_closedBall y r) hb] with x hx hxs
    rw [ContinuousLinearMap.coe_restrictScalars', hx hxs]
    refine integral_congr_ae ?_
    filter_upwards [hb] with z hz
    by_cases hxz : x = z
    · subst hxz
      simp [hz hxs]
    · simp [hne hxz]

-- A concrete operator with a non-zero kernel: the Riesz transform in the direction `v`.
theorem riesz (v : V) : ∃ A : ℝ≥0∞, ∀ (f : Lp ℂ 2 (volume : Measure V)) (q : ℝ≥0∞), 2 ≤ q →
    IsHardyAtom f q volume → eLpNorm (rieszTransform ℂ v f) 1 volume ≤ A :=
  ⟨_, fun _ _ hq hf ↦ standardKernel (hasStandardKernel_rieszTransform v) hq hf⟩

end Euclidean

end WipUse
