/-
<<<<<<< a31b7cbf0fdf6b09aec33aa02e503d4375e3b711
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
=======
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
>>>>>>> ed5f660a450d1948e1b04660a5fde8bb9daa2d2a
-/
module

public import TauCeti.Probability.PointProcess.Poisson.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
<<<<<<< a31b7cbf0fdf6b09aec33aa02e503d4375e3b711
public import Mathlib.Analysis.SpecialFunctions.Exp
import TauCeti.Probability.PointProcess.Poisson.ComplexMGF
import TauCeti.Probability.PointProcess.Poisson.Dichotomy
import TauCeti.MeasureTheory.Integral.Exp.TruncatedIntegrand
import TauCeti.MeasureTheory.Function.StronglyMeasurable.TruncatedIntegral
import TauCeti.MeasureTheory.Function.StronglyMeasurable.DominatedApproximation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
=======
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Probability.Moments.ComplexMGF
import TauCeti.Analysis.SpecialFunctions.Exp.ImaginaryTaylor
import TauCeti.MeasureTheory.Function.L1Space.TruncatedNorm
import TauCeti.Probability.PointProcess.Poisson.ComplexMGF
import TauCeti.Probability.PointProcess.Poisson.Dichotomy
import TauCeti.Probability.PointProcess.Poisson.Intensity
>>>>>>> ed5f660a450d1948e1b04660a5fde8bb9daa2d2a

/-!
# The characteristic functional of a Poisson random measure

Let `N` be a Poisson random measure with intensity `Λ` on a measurable space `X`, and let
<<<<<<< a31b7cbf0fdf6b09aec33aa02e503d4375e3b711
`f : X → ℝ` satisfy `∫ min (|f|, 1) dΛ < ∞`, the condition under which `f` is almost surely
integrable against `N`. Then

`𝔼 exp (i ∫ f dN) = exp (∫ (exp (i f) - 1) dΛ)`,

where the integrand on the right is integrable because `|exp (i y) - 1| ≤ 2 min (|y|, 1)`. No
σ-finiteness of `Λ` is assumed. Applied to `u f` for real `u`, this is the characteristic
function of `∫ f dN`. When `f` is also `Λ`-integrable, multiplying by `exp (-i ∫ f dΛ)` gives the
characteristic function of the compensated integral `∫ f dN - ∫ f dΛ`. For the jumps of a Lévy
process this covers jumps of size in `(ε, 1]` for each `ε > 0`; the full compensated sum of the
small jumps needs a further limit `ε → 0`.

## Main results

* `TauCeti.Probability.IsPoissonRandomMeasure.integral_cexp_integral`: the characteristic
  functional `𝔼 exp (i ∫ f dN) = exp (∫ (exp (i f) - 1) dΛ)`.

## Implementation notes

A strongly measurable `f` with `∫ min (|f|, 1) dΛ < ∞` is finitely strongly measurable for `Λ`
(`MeasureTheory.StronglyMeasurable.finStronglyMeasurable_of_lintegral_min_eNorm_one_lt_top`), so
it has simple approximants `sₖ` with support of finite intensity, converging pointwise to `f` with
`|sₖ| ≤ |f|` (`MeasureTheory.FinStronglyMeasurable.exists_simpleFunc_norm_le`). Being simple,
they are bounded, so the finite-window formula `IsPoissonRandomMeasure.complexMGF_integral`
applies to them. Since `f` is almost surely integrable against `N`
(`IsPoissonRandomMeasure.integrable_dichotomy`), the left sides converge by dominated convergence
twice, and the exponents on the right converge with the integrable bound `2 min (|f|, 1)`.
=======
`f : X → ℝ` satisfy `∫ min (|f|, 1) dΛ < ∞`, which is exactly the condition for `f` to be almost
surely integrable against `N`. Then

`𝔼 exp (i ∫ f dN) = exp (∫ (exp (i f) - 1) dΛ)`.

No σ-finiteness of `Λ` is assumed, and `f` need only be almost everywhere strongly measurable for
`Λ`. The condition cannot be weakened to integrability of `exp (i f) - 1`. Let `f = 2 π` on a set
of infinite intensity, `f = 1` on a disjoint set `B` with `0 < Λ B < ∞`, and `f = 0` elsewhere. The
right-hand side is `exp (Λ B (exp i - 1))`, of modulus less than `1`. But `f` is almost surely not
integrable against `N`, so the Bochner integral `∫ f dN` is `0` and the left-hand side is `1`.

For `f` integrable against `Λ` the mean `∫ f dΛ` of `∫ f dN` can be subtracted, which gives the
compensated form

`𝔼 exp (i (∫ f dN - ∫ f dΛ)) = exp (∫ (exp (i f) - 1 - i f) dΛ)`.

## Main results

* `TauCeti.Probability.integrable_cexp_I_mul_sub_one`: `exp (i f) - 1` is integrable when
  `∫ min (|f|, 1) dΛ < ∞`.
* `TauCeti.Probability.IsPoissonRandomMeasure.integral_cexp_integral`: the characteristic
  functional.
* `TauCeti.Probability.IsPoissonRandomMeasure.charFun_map_integral`: the characteristic function of
  the law of `∫ f dN`.
* `TauCeti.Probability.IsPoissonRandomMeasure.integral_cexp_integral_sub_integral`: the
  compensated form, for `f` integrable against `Λ`.
>>>>>>> ed5f660a450d1948e1b04660a5fde8bb9daa2d2a

## References

* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press, 2018,
<<<<<<< a31b7cbf0fdf6b09aec33aa02e503d4375e3b711
  Theorem 3.9 (the nonnegative analogue, the Laplace functional) and Proposition 12.1 (the
  integrability condition).
=======
  Theorem 3.9 (the nonnegative analogue, the Laplace functional) and Chapter 12.
* For a measurable `f`, the characteristic functional is formalized as `charFun_integral_eq` in
  PaperLib, file `PaperLib/Probability/PointProcess/KingmanCharacteristic.lean` of
  `google-deepmind/formal-papers`, released under the Apache 2.0 license.
>>>>>>> ed5f660a450d1948e1b04660a5fde8bb9daa2d2a
-/

public section

<<<<<<< a31b7cbf0fdf6b09aec33aa02e503d4375e3b711
open Function MeasureTheory ProbabilityTheory Filter Complex
=======
open Filter Function MeasureTheory ProbabilityTheory Complex
>>>>>>> ed5f660a450d1948e1b04660a5fde8bb9daa2d2a
open scoped ENNReal Topology

namespace TauCeti.Probability

<<<<<<< a31b7cbf0fdf6b09aec33aa02e503d4375e3b711
variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} {N : Ω → Measure X}
  {Λ : Measure X} {f : X → ℝ}

/-- The characteristic functional for a strongly measurable integrand. -/
private theorem IsPoissonRandomMeasure.integral_cexp_integral_of_stronglyMeasurable
    (h : IsPoissonRandomMeasure P N Λ) (hf : StronglyMeasurable f)
    (hfin : ∫⁻ x, min ‖f x‖ₑ 1 ∂Λ < ∞) :
    ∫ ω, cexp (I * ∫ x, f x ∂N ω) ∂P = cexp (∫ x, (cexp (I * f x) - 1) ∂Λ) := by
  have := h.isProbabilityMeasure
  -- Simple approximants of `f` with support of finite intensity, dominated by `|f|`.
  obtain ⟨s, hsupp, hnorm, hlim⟩ :=
    (hf.finStronglyMeasurable_of_lintegral_min_eNorm_one_lt_top hfin).exists_simpleFunc_norm_le
  -- The finite-window formula holds for each approximant.
  have hk (k : ℕ) : ∫ ω, cexp (I * ∫ x, s k x ∂N ω) ∂P =
      cexp (∫ x, (cexp (I * s k x) - 1) ∂Λ) := by
    obtain ⟨C, hC⟩ := (s k).exists_forall_norm_le
    have := h.complexMGF_integral (s k).measurable hC (hsupp k) I
    rwa [complexMGF] at this
  -- The left sides converge: almost surely `f` is integrable against `N ω`, and then
  -- `∫ sₖ dN → ∫ f dN` by dominated convergence against `N ω`.
  have hleft : Tendsto (fun k ↦ ∫ ω, cexp (I * ∫ x, s k x ∂N ω) ∂P) atTop
      (𝓝 (∫ ω, cexp (I * ∫ x, f x ∂N ω) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1)
      (fun k ↦ h.aestronglyMeasurable_cexp_mul_integral (s k).measurable I)
      (integrable_const 1) (fun k ↦ .of_forall fun ω ↦ (norm_exp_I_mul_ofReal _).le) ?_
    filter_upwards [(h.integrable_dichotomy hf.aestronglyMeasurable).1 hfin] with ω hω
    exact ((continuous_ofReal.tendsto _).const_mul I).cexp.comp
      (tendsto_integral_of_dominated_convergence (fun x ↦ ‖f x‖)
        (fun k ↦ (s k).aestronglyMeasurable) hω.norm
        (fun k ↦ .of_forall (hnorm k)) (.of_forall hlim))
  refine tendsto_nhds_unique hleft ?_
  simp_rw [hk]
  exact (continuous_exp.tendsto _).comp
    (MeasureTheory.tendsto_integral_cexp_I_mul_sub_one (fun k ↦ (s k).aestronglyMeasurable)
      hfin (fun k ↦ .of_forall (hnorm k)) (.of_forall hlim))

/-- **The characteristic functional of a Poisson random measure.** For a Poisson random measure
`N` with intensity `Λ` and an almost everywhere strongly measurable `f : X → ℝ` with
`∫ min (‖f‖, 1) dΛ < ∞`, `𝔼 exp (i ∫ f dN) = exp (∫ (exp (i f) - 1) dΛ)`. The integrand on the
right is integrable (`MeasureTheory.AEStronglyMeasurable.integrable_cexp_I_mul_sub_one`). No
σ-finiteness of `Λ` is needed. -/
=======
variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X} {f : X → ℝ}

/-- If `∫ min (|f|, 1) dΛ` is finite, then `exp (i f) - 1` is integrable against `Λ`. -/
theorem integrable_cexp_I_mul_sub_one (hf : AEStronglyMeasurable f Λ)
    (hfin : ∫⁻ x, min ‖f x‖ₑ 1 ∂Λ < ∞) : Integrable (fun x ↦ cexp (I * f x) - 1) Λ :=
  ((hf.integrable_min_norm_one_iff.2 hfin).const_mul 2).mono'
    ((by fun_prop : Continuous fun y : ℝ ↦ cexp (I * y) - 1).comp_aestronglyMeasurable hf)
    (.of_forall fun x ↦ by
      simpa only [mul_comm I, Real.norm_eq_abs] using
        norm_exp_ofReal_mul_I_sub_one_le_two_mul_min (f x))

/-- The function `f` where `1 / (k + 1) ≤ |f| ≤ k + 1`, and zero elsewhere. -/
private noncomputable def window (f : X → ℝ) (k : ℕ) : X → ℝ :=
  {x | ((k : ℝ) + 1)⁻¹ ≤ |f x| ∧ |f x| ≤ k + 1}.indicator f

private theorem measurable_window (hf : Measurable f) (k : ℕ) : Measurable (window f k) :=
  hf.indicator ((measurableSet_le measurable_const hf.abs).inter
    (measurableSet_le hf.abs measurable_const))

omit [MeasurableSpace X] in
private theorem norm_window_le (f : X → ℝ) (k : ℕ) (x : X) : ‖window f k x‖ ≤ ‖f x‖ :=
  norm_indicator_le_norm_self _ _

omit [MeasurableSpace X] in
private theorem abs_window_le (f : X → ℝ) (k : ℕ) (x : X) : |window f k x| ≤ k + 1 := by
  rw [window, Set.indicator_apply]
  split_ifs with hx
  · exact hx.2
  · rw [abs_zero]
    positivity

private theorem measure_support_window_lt_top (hf : Measurable f)
    (hfin : ∫⁻ x, min ‖f x‖ₑ 1 ∂Λ < ∞) (k : ℕ) : Λ (support (window f k)) < ∞ := by
  set ε : ℝ≥0∞ := ((k : ℝ≥0∞) + 1)⁻¹
  have hε : ε ≠ 0 := ENNReal.inv_ne_zero.mpr (by finiteness)
  have hsub : support (window f k) ⊆ {x | ε ≤ min ‖f x‖ₑ 1} := by
    intro x hx
    have hx' := (Set.mem_of_indicator_ne_zero hx).1
    refine le_min ?_ (ENNReal.inv_le_one.mpr le_add_self)
    have h := ENNReal.ofReal_le_ofReal hx'
    rwa [← Real.norm_eq_abs, ofReal_norm, ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast,
      ENNReal.ofReal_one] at h
  refine (measure_mono hsub).trans_lt ((meas_ge_le_lintegral_div
    (hf.eNorm.min measurable_const).aemeasurable hε (by simp [ε])).trans_lt ?_)
  exact ENNReal.div_lt_top hfin.ne hε

omit [MeasurableSpace X] in
private theorem tendsto_window (f : X → ℝ) (x : X) :
    Tendsto (fun k ↦ window f k x) atTop (𝓝 (f x)) := by
  rcases eq_or_ne (f x) 0 with hx | hx
  · have h (k : ℕ) : window f k x = 0 := by simp [window, Set.indicator_apply, hx]
    simp [h, hx]
  · refine tendsto_const_nhds.congr' ?_
    have h₁ : ∀ᶠ k : ℕ in atTop, ((k : ℝ) + 1)⁻¹ < |f x| := by
      simpa only [one_div] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const (abs_pos.mpr hx)
    filter_upwards [h₁, tendsto_natCast_atTop_atTop.eventually_ge_atTop |f x|] with k hk₁ hk₂
    exact (Set.indicator_of_mem (⟨hk₁.le, hk₂.trans (by linarith)⟩ : x ∈ {x | _ ∧ _}) f).symm

/-- The characteristic functional for a measurable integrand. -/
private theorem IsPoissonRandomMeasure.integral_cexp_integral_of_measurable
    (h : IsPoissonRandomMeasure P N Λ) (hf : Measurable f)
    (hfin : ∫⁻ x, min ‖f x‖ₑ 1 ∂Λ < ∞) :
    ∫ ω, cexp (I * ∫ x, f x ∂N ω) ∂P = cexp (∫ x, (cexp (I * f x) - 1) ∂Λ) := by
  have := h.isProbabilityMeasure
  have hcont : Continuous fun y : ℝ ↦ cexp (I * y) := by fun_prop
  have hformula (k : ℕ) : ∫ ω, cexp (I * ∫ x, window f k x ∂N ω) ∂P =
      cexp (∫ x, (cexp (I * window f k x) - 1) ∂Λ) := by
    rw [← h.complexMGF_integral (measurable_window hf k) (abs_window_le f k)
      (measure_support_window_lt_top hf hfin k) I, complexMGF]
  -- The sample side converges because `f` is almost surely integrable against `N`.
  have hleft : Tendsto (fun k ↦ ∫ ω, cexp (I * ∫ x, window f k x ∂N ω) ∂P) atTop
      (𝓝 (∫ ω, cexp (I * ∫ x, f x ∂N ω) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1) (fun k ↦ ?_)
      (integrable_const 1) (fun k ↦ .of_forall fun ω ↦ ?_) ?_
    · exact hcont.comp_aestronglyMeasurable ((measurable_window hf k).stronglyMeasurable
        |>.integral_kernel (κ := ⟨N, h.measurable⟩)).aestronglyMeasurable
    · rw [norm_exp_I_mul_ofReal]
    · filter_upwards [(h.integrable_dichotomy hf.aestronglyMeasurable).1 hfin] with ω hω
      exact (hcont.tendsto _).comp (tendsto_integral_of_dominated_convergence (fun x ↦ ‖f x‖)
        (fun k ↦ (measurable_window hf k).aestronglyMeasurable) hω.norm
        (fun k ↦ .of_forall (norm_window_le f k)) (.of_forall (tendsto_window f)))
  -- The intensity side converges with the bound `2 min (|f|, 1)`.
  have hright : Tendsto (fun k ↦ ∫ x, (cexp (I * window f k x) - 1) ∂Λ) atTop
      (𝓝 (∫ x, (cexp (I * f x) - 1) ∂Λ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ 2 * min ‖f x‖ 1) (fun k ↦ ?_)
      ((hf.aestronglyMeasurable.integrable_min_norm_one_iff.2 hfin).const_mul 2)
      (fun k ↦ .of_forall fun x ↦ ?_)
      (.of_forall fun x ↦ ((hcont.sub continuous_const).tendsto _).comp (tendsto_window f x))
    · exact (hcont.sub continuous_const).comp_aestronglyMeasurable
        (measurable_window hf k).aestronglyMeasurable
    · rw [mul_comm I]
      refine (norm_exp_ofReal_mul_I_sub_one_le_two_mul_min _).trans ?_
      gcongr
      simpa only [Real.norm_eq_abs] using norm_window_le f k x
  exact tendsto_nhds_unique (hleft.congr hformula) ((continuous_exp.tendsto _).comp hright)

/-- **The characteristic functional.** For a Poisson random measure `N` with intensity `Λ` and
`f` with `∫ min (|f|, 1) dΛ < ∞`, `𝔼 exp (i ∫ f dN) = exp (∫ (exp (i f) - 1) dΛ)`. No σ-finiteness
of `Λ` is needed. -/
>>>>>>> ed5f660a450d1948e1b04660a5fde8bb9daa2d2a
theorem IsPoissonRandomMeasure.integral_cexp_integral (h : IsPoissonRandomMeasure P N Λ)
    (hf : AEStronglyMeasurable f Λ) (hfin : ∫⁻ x, min ‖f x‖ₑ 1 ∂Λ < ∞) :
    ∫ ω, cexp (I * ∫ x, f x ∂N ω) ∂P = cexp (∫ x, (cexp (I * f x) - 1) ∂Λ) := by
  obtain ⟨g, hg, hfg⟩ := hf
<<<<<<< a31b7cbf0fdf6b09aec33aa02e503d4375e3b711
  have hfin' : ∫⁻ x, min ‖g x‖ₑ 1 ∂Λ < ∞ :=
    (lintegral_congr_ae (hfg.mono fun x (hx : f x = g x) ↦ by simp only [hx])).symm.trans_lt hfin
  -- Almost surely `f` and its strongly measurable modification `g` agree `N ω`-almost
  -- everywhere, as `Λ` is the intensity of `N`.
  have hN : ∀ᵐ ω ∂P, ∫ x, f x ∂N ω = ∫ x, g x ∂N ω :=
    (h.ae_eq_zero (ae_iff.mp hfg)).mono fun ω hω ↦ integral_congr_ae (ae_iff.mpr hω)
  calc ∫ ω, cexp (I * ∫ x, f x ∂N ω) ∂P = ∫ ω, cexp (I * ∫ x, g x ∂N ω) ∂P :=
        integral_congr_ae (hN.mono fun ω hω ↦ by simp only [hω])
    _ = cexp (∫ x, (cexp (I * g x) - 1) ∂Λ) :=
        h.integral_cexp_integral_of_stronglyMeasurable hg hfin'
    _ = cexp (∫ x, (cexp (I * f x) - 1) ∂Λ) := by
        congr 1
        exact integral_congr_ae (hfg.mono fun x (hx : f x = g x) ↦ by simp only [hx])
=======
  have hgfin : ∫⁻ x, min ‖g x‖ₑ 1 ∂Λ < ∞ :=
    (lintegral_congr_ae (hfg.mono fun x hx ↦ by simp only [hx])).symm.trans_lt hfin
  rw [integral_congr_ae (hfg.mono fun x hx ↦ by simp only [hx] :
      (fun x ↦ cexp (I * f x) - 1) =ᵐ[Λ] fun x ↦ cexp (I * g x) - 1),
    ← h.integral_cexp_integral_of_measurable hg.measurable hgfin]
  exact integral_congr_ae ((h.ae_integral_eq_of_ae_eq hfg).mono fun ω hω ↦ by simp only [hω])

/-- The characteristic function of the law of `∫ f dN`, for a Poisson random measure `N` with
intensity `Λ` and `f` with `∫ min (|f|, 1) dΛ < ∞`, is `t ↦ exp (∫ (exp (i t f) - 1) dΛ)`. -/
theorem IsPoissonRandomMeasure.charFun_map_integral (h : IsPoissonRandomMeasure P N Λ)
    (hf : AEStronglyMeasurable f Λ) (hfin : ∫⁻ x, min ‖f x‖ₑ 1 ∂Λ < ∞) (t : ℝ) :
    charFun (P.map fun ω ↦ ∫ x, f x ∂N ω) t = cexp (∫ x, (cexp (t * f x * I) - 1) ∂Λ) := by
  obtain ⟨g, hg, hfg⟩ := id hf
  have hm : AEMeasurable (fun ω ↦ ∫ x, f x ∂N ω) P :=
    ((hg.integral_kernel (κ := ⟨N, h.measurable⟩)).aestronglyMeasurable.congr
      (h.ae_integral_eq_of_ae_eq hfg).symm).aemeasurable
  have key := h.integral_cexp_integral (hf.const_mul t)
    (by simpa only [smul_eq_mul] using lintegral_min_eNorm_const_smul_lt_top hfin t)
  simp only [integral_const_mul, ofReal_mul] at key
  rw [← complexMGF_mul_I hm, complexMGF]
  simpa only [mul_comm _ I, mul_assoc] using key

/-- **The compensated characteristic functional.** For a Poisson random measure `N` with
intensity `Λ` and `f` integrable against `Λ`,
`𝔼 exp (i (∫ f dN - ∫ f dΛ)) = exp (∫ (exp (i f) - 1 - i f) dΛ)`. -/
theorem IsPoissonRandomMeasure.integral_cexp_integral_sub_integral
    (h : IsPoissonRandomMeasure P N Λ) (hf : Integrable f Λ) :
    ∫ ω, cexp (I * ((∫ x, f x ∂N ω) - ∫ x, f x ∂Λ : ℝ)) ∂P =
      cexp (∫ x, (cexp (I * f x) - 1 - I * f x) ∂Λ) := by
  have hfin : ∫⁻ x, min ‖f x‖ₑ 1 ∂Λ < ∞ :=
    (lintegral_mono fun x ↦ min_le_left _ _).trans_lt hf.hasFiniteIntegral
  have hint : Integrable (fun x ↦ I * (f x : ℂ)) Λ := hf.ofReal.const_mul I
  rw [integral_sub (integrable_cexp_I_mul_sub_one hf.1 hfin) hint,
    integral_const_mul, integral_complex_ofReal, Complex.exp_sub,
    ← h.integral_cexp_integral hf.1 hfin, ← integral_div]
  simp only [ofReal_sub, mul_sub, Complex.exp_sub]
>>>>>>> ed5f660a450d1948e1b04660a5fde8bb9daa2d2a

end TauCeti.Probability
