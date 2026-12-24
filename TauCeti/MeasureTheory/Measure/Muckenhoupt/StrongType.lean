/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Doubling
public import TauCeti.MeasureTheory.Measure.Muckenhoupt.Basic
import TauCeti.MeasureTheory.Integral.Marcinkiewicz.InfiniteEndpoint
import TauCeti.MeasureTheory.Measure.Muckenhoupt.WeakType

/-!
# Strong-type maximal inequalities for Muckenhoupt weights

Let `μ` be a doubling measure with constant `D` on a pseudometric space with measurable open sets,
and let `M_u` be the uncentred Hardy–Littlewood maximal operator of `μ`. If `w ∈ A_q` and `q < p`,
then `M_u` is bounded on `Lᵖ(w dμ)`.

## Main results

* `MeasureTheory.Measure.IsMuckenhouptAp.lintegral_rpow_uncenteredMaximalFunction_le_of_lt`: for
  `w ∈ A_q` and `q < p`, the bound
  `∫ (M_u f)^p w dμ ≤ 2^p * p / (p - q) * D^(2q) * [w]_{A_q} * ∫ ‖f‖^p w dμ` for every `f`.

## Proof

The weak type `(q, q)` inequality for `w dμ`
(`MeasureTheory.Measure.IsMuckenhouptAp.rpow_mul_meas_lt_uncenteredMaximalFunction_le`) and the
bound `M_u f ≤ ‖f‖_∞` are interpolated by the Marcinkiewicz theorem
`TauCeti.lintegral_rpow_le_of_rpow_mul_meas_lt_le_rpow_of_le_eLpNormEssSup`. A function `f` that is
not measurable is first replaced by a measurable minorant of `‖f‖` with the same integral over
every set.

## References

* B. Muckenhoupt, *Weighted norm inequalities for the Hardy maximal function*, Trans. Amer.
  Math. Soc. **165** (1972), 207–226.
* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Springer GTM 249, 2014, §7.1.
-/

public section

namespace MeasureTheory.Measure

open MeasureTheory Metric Set TauCeti
open scoped ENNReal NNReal

variable {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X} {D : ℝ≥0}
  {p q : ℝ} {w : X → ℝ≥0∞}

/-- The bound of `IsMuckenhouptAp.lintegral_rpow_uncenteredMaximalFunction_le_of_lt` for a
measurable function `g : X → ℝ≥0∞`. -/
private theorem IsMuckenhouptAp.lintegral_rpow_uncenteredMaximalFunction_le_of_measurable
    [OpensMeasurableSpace X] (hw : μ.IsMuckenhouptAp q w) (hD : IsDoubling μ D) (hqp : q < p)
    {g : X → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, uncenteredMaximalFunction μ g x ^ p * w x ∂μ ≤
      ENNReal.ofReal (2 ^ p * (p / (p - q))) * ((D : ℝ≥0∞) ^ (2 * q) * μ.muckenhouptApConst q w) *
        ∫⁻ x, g x ^ p * w x ∂μ := by
  have hq : 0 < q := one_pos.trans hw.one_lt
  have hp : 0 < p := hq.trans hqp
  have hac : μ ≪ μ.withDensity w :=
    withDensity_absolutelyContinuous' hw.aemeasurable (hw.ae_pos.mono fun _ hx ↦ hx.ne')
  have hν {f : X → ℝ≥0∞} (hf : AEMeasurable f μ) (s : ℝ) :
      ∫⁻ x, f x ^ s ∂(μ.withDensity w) = ∫⁻ x, f x ^ s * w x ∂μ := by
    rw [lintegral_withDensity_eq_lintegral_mul₀ hw.aemeasurable (hf.pow_const s)]
    exact lintegral_congr fun x ↦ mul_comm _ _
  have hM := measurable_uncenteredMaximalFunction μ g
  have hexp : p⁻¹ = (1 - (1 - q / p)) / q := by field_simp; ring
  have key := lintegral_rpow_le_of_rpow_mul_meas_lt_le_rpow_of_le_eLpNormEssSup
    (T := fun f : X → ℝ≥0∞ ↦ uncenteredMaximalFunction μ f) (b := 1) (d := 1 / 2) (e := 1 / 2)
    (A₀ := (D : ℝ≥0∞) ^ (2 * q) * μ.muckenhouptApConst q w) (hg.aemeasurable (μ := μ.withDensity w))
    (hM.aemeasurable (μ := μ.withDensity w)) hq le_rfl (sub_pos.2 ((div_lt_one hp).2 hqp))
    (sub_lt_self _ (div_pos hq hp)) hexp hexp (by norm_num) (by norm_num) (by norm_num)
    (fun f h hf _ ↦ .of_forall fun x ↦
      uncenteredMaximalFunction_add_le (hf.mono_ac hac).eNorm x)
    (fun f hf t ↦ by
      simpa only [div_self hq.ne', ENNReal.rpow_one, eNorm_eq_self, hν (hf.mono_ac hac)] using
        hw.rpow_mul_meas_lt_uncenteredMaximalFunction_le hD f t)
    (fun f _ ↦ .of_forall fun x ↦ by
      simpa only [ENNReal.ofReal_one, one_mul] using
        (uncenteredMaximalFunction_le_eLpNormEssSup μ f x).trans
          (eLpNormEssSup_mono_measure f hac))
  simp only [div_self hp.ne', ENNReal.rpow_one, eNorm_eq_self, hν hM.aemeasurable,
    hν hg.aemeasurable] at key
  refine key.trans_eq ?_
  have hpow : (1 / 2 : ℝ) ^ (-q) * (1 / (1 / 2)) ^ (p - q) = 2 ^ p := calc
    (1 / 2 : ℝ) ^ (-q) * (1 / (1 / 2)) ^ (p - q) = (2 : ℝ) ^ q * (2 : ℝ) ^ (p - q) := by
      simp only [one_div, inv_inv, Real.rpow_neg_eq_inv_rpow]
    _ = (2 : ℝ) ^ (q + (p - q)) := (Real.rpow_add two_pos q (p - q)).symm
    _ = (2 : ℝ) ^ p := by congr 1; ring
  have hc : (2 : ℝ) ^ p * (p / (p - q)) =
      p / (p - q) * (1 / 2) ^ (-q) * (1 / (1 / 2)) ^ (p - q) := by
    rw [mul_assoc, hpow, mul_comm]
  have hpq : 0 ≤ p / (p - q) := (div_pos hp (sub_pos.2 hqp)).le
  rw [hc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hpq]
  ring

/-- **Strong type above the exponent of an `A_q` weight.** Let `μ` be doubling with constant `D`
on a pseudometric space with measurable open sets, let `w ∈ A_q` and let `q < p`. Then for every
`f`, measurable or not,
`∫ (M_u f)^p w dμ ≤ 2^p * p / (p - q) * D^(2q) * [w]_{A_q} * ∫ ‖f‖ₑ^p w dμ`. -/
theorem IsMuckenhouptAp.lintegral_rpow_uncenteredMaximalFunction_le_of_lt [OpensMeasurableSpace X]
    [ENorm F] (hw : μ.IsMuckenhouptAp q w) (hD : IsDoubling μ D) (hqp : q < p) (f : X → F) :
    ∫⁻ x, uncenteredMaximalFunction μ f x ^ p * w x ∂μ ≤
      ENNReal.ofReal (2 ^ p * (p / (p - q))) * ((D : ℝ≥0∞) ^ (2 * q) * μ.muckenhouptApConst q w) *
        ∫⁻ x, ‖f x‖ₑ ^ p * w x ∂μ := by
  have hp : 0 < p := (one_pos.trans hw.one_lt).trans hqp
  have : SigmaFinite μ := by
    rcases isEmpty_or_nonempty X with _ | ⟨⟨x₀⟩⟩
    · rw [μ.eq_zero_of_isEmpty]
      infer_instance
    · exact ⟨⟨⟨fun n ↦ ball x₀ n, fun _ ↦ trivial, fun n ↦ hw.measure_ball_lt_top x₀ n,
        iUnion_ball_nat x₀⟩⟩⟩
  -- A measurable minorant `g` of `‖f‖ₑ` with the same averages has the same maximal function.
  obtain ⟨g, hg, hgf, hint⟩ := exists_measurable_le_forall_setLIntegral_eq μ (‖f ·‖ₑ)
  have hfg : uncenteredMaximalFunction μ f = uncenteredMaximalFunction μ g := by
    funext x
    simp only [uncenteredMaximalFunction_def, setLAverage_eq, eNorm_eq_self, hint]
  rw [hfg]
  refine (hw.lintegral_rpow_uncenteredMaximalFunction_le_of_measurable hD hqp hg).trans ?_
  gcongr with x
  exact hgf x

end MeasureTheory.Measure
