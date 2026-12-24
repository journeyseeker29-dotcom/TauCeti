/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

import TauCeti.MeasureTheory.Function.EssSup.Basic
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Almost-everywhere vanishing and congruence from superlevel sets

This file characterizes almost-everywhere vanishing of an extended-normed function in terms of the
measures of its positive superlevel sets `{x | t < ‖g x‖ₑ}`, and deduces almost-everywhere
vanishing and congruence under weak-type `(1, 1)` bounds against a Lebesgue integral across
independent input and output measure spaces.

## Main declarations

* `TauCeti.ae_eq_zero_iff_forall_measure_lt_eNorm_eq_zero`: `g =ᵐ[μ] 0` if and only if
  `μ {x | t < ‖g x‖ₑ} = 0` for every `t > 0`.
* `TauCeti.ae_eq_zero_of_forall_mul_measure_lt_eNorm_le_lintegral`: if
  `t * ν {y | t < ‖g y‖ₑ} ≤ A * ∫⁻ x, ‖f x‖ₑ ∂μ` for every `t > 0` and `f =ᵐ[μ] 0`, then
  `g =ᵐ[ν] 0`.
* `TauCeti.ae_eq_of_forall_mul_measure_lt_eNorm_sub_le_lintegral`: if
  `t * ν {y | t < ‖g₁ y - g₂ y‖ₑ} ≤ A * ∫⁻ x, ‖f₁ x - f₂ x‖ₑ ∂μ` for every `t > 0` and
  `f₁ =ᵐ[μ] f₂`, then `g₁ =ᵐ[ν] g₂`.
-/

public section

open Set MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace TauCeti

section SuperlevelZero

variable {X Y E F : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}

/-- A function `g` vanishes almost everywhere if and only if every positive superlevel set
`{x | t < ‖g x‖ₑ}` has measure zero. -/
theorem ae_eq_zero_iff_forall_measure_lt_eNorm_eq_zero
    [TopologicalSpace F] [ENormedAddMonoid F] {g : X → F} :
    g =ᵐ[μ] 0 ↔ ∀ t : ℝ≥0, 0 < t → μ {x | (t : ℝ≥0∞) < ‖g x‖ₑ} = 0 := by
  refine ⟨fun hg t _ ↦
      measure_eq_zero_iff_ae_notMem.2 (hg.mono fun x hx hlt ↦ by simp [hx] at hlt), fun h ↦ ?_⟩
  have hle : ∀ᵐ x ∂μ, ‖g x‖ₑ ≤ 0 :=
    ae_le_of_forall_nnreal_measure_setOf_lt_ne_zero fun c hc ↦ by
      rcases eq_or_ne c 0 with rfl | hc0
      · simp
      · exact (hc (h c (pos_iff_ne_zero.2 hc0))).elim
  exact hle.mono fun x hx ↦ eNorm_eq_zero.1 (le_antisymm hx bot_le)

/-- If `t * ν {y | t < ‖g y‖ₑ} ≤ A * ∫⁻ x, ‖f x‖ₑ ∂μ` for every `t > 0` and `f =ᵐ[μ] 0`, then
`g =ᵐ[ν] 0`. -/
theorem ae_eq_zero_of_forall_mul_measure_lt_eNorm_le_lintegral
    [TopologicalSpace E] [ESeminormedAddMonoid E]
    [TopologicalSpace F] [ENormedAddMonoid F]
    {A : ℝ≥0∞} {f : X → E} {g : Y → F}
    (hweak : ∀ t : ℝ≥0, 0 < t →
      (t : ℝ≥0∞) * ν {y | (t : ℝ≥0∞) < ‖g y‖ₑ} ≤ A * ∫⁻ x, ‖f x‖ₑ ∂μ)
    (hfae : f =ᵐ[μ] 0) : g =ᵐ[ν] 0 := by
  refine ae_eq_zero_iff_forall_measure_lt_eNorm_eq_zero.2 fun t ht ↦ ?_
  have hzero : ∫⁻ x, ‖f x‖ₑ ∂μ = 0 :=
    lintegral_eq_zero_of_ae_eq_zero (hfae.mono fun x hx ↦ by simp [hx])
  have hw := hweak t ht
  rw [hzero, mul_zero] at hw
  exact (mul_eq_zero.1 (le_antisymm hw bot_le)).resolve_left (ENNReal.coe_ne_zero.2 ht.ne')

/-- If `t * ν {y | t < ‖g₁ y - g₂ y‖ₑ} ≤ A * ∫⁻ x, ‖f₁ x - f₂ x‖ₑ ∂μ` for every `t > 0` and
`f₁ =ᵐ[μ] f₂`, then `g₁ =ᵐ[ν] g₂`. -/
theorem ae_eq_of_forall_mul_measure_lt_eNorm_sub_le_lintegral
    [SeminormedAddGroup E] [NormedAddGroup F]
    {A : ℝ≥0∞} {f₁ f₂ : X → E} {g₁ g₂ : Y → F}
    (hweak : ∀ t : ℝ≥0, 0 < t →
      (t : ℝ≥0∞) * ν {y | (t : ℝ≥0∞) < ‖g₁ y - g₂ y‖ₑ} ≤ A * ∫⁻ x, ‖f₁ x - f₂ x‖ₑ ∂μ)
    (hf : f₁ =ᵐ[μ] f₂) : g₁ =ᵐ[ν] g₂ := by
  have hsub : g₁ - g₂ =ᵐ[ν] 0 :=
    ae_eq_zero_of_forall_mul_measure_lt_eNorm_le_lintegral (f := f₁ - f₂) hweak hf.sub_eq
  exact Filter.eventuallyEq_iff_sub.mpr hsub

end SuperlevelZero


section WeakTypeConvergence

variable {X 𝕜 F : Type*} [MeasurableSpace X] [RCLike 𝕜]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {μ : Measure X}
  {T : (X → 𝕜) → X → F} {C₁ : ℝ≥0∞} {ι : Type*} {l : Filter ι}

/-- An operator that is additive and homogeneous almost everywhere on integrable functions and
satisfies a weak-type `(1, 1)` bound with finite constant sends a family of integrable functions
converging to `f` in `L¹` to a family converging to `T f` in measure. -/
theorem tendstoInMeasure_of_weakType_of_tendsto_lintegral
    (hC₁ : C₁ ≠ ∞)
    (hadd : ∀ f g, Integrable f μ → Integrable g μ → T (f + g) =ᵐ[μ] T f + T g)
    (hsmul : ∀ (c : 𝕜) f, Integrable f μ → T (c • f) =ᵐ[μ] c • T f)
    (hweak : ∀ f, Integrable f μ → ∀ t : ℝ≥0∞,
      t * μ {x | t < ‖T f x‖ₑ} ≤ C₁ * ∫⁻ x, ‖f x‖ₑ ∂μ)
    {g : ι → X → 𝕜} {f : X → 𝕜} (hg : ∀ i, Integrable (g i) μ) (hf : Integrable f μ)
    (hL1 : Tendsto (fun i ↦ ∫⁻ x, ‖g i x - f x‖ₑ ∂μ) l (𝓝 0)) :
    TendstoInMeasure μ (fun i ↦ T (g i)) l (T f) := by
  have hneg : ∀ g, Integrable g μ → T (-g) =ᵐ[μ] -T g := fun g hg ↦ by
    simpa [neg_one_smul] using hsmul (-1 : 𝕜) g hg
  have hdiff : ∀ i, T (g i - f) =ᵐ[μ] T (g i) - T f := fun i ↦ by
    rw [sub_eq_add_neg]
    filter_upwards [hadd (g i) (-f) (hg i) hf.neg, hneg f hf] with x h1 h2
    rw [h1, Pi.add_apply, h2, Pi.neg_apply, Pi.sub_apply, sub_eq_add_neg]
  rw [tendstoInMeasure_iff_eNorm]
  intro ε hε hεtop
  have hε2 : 0 < ε / 2 := ENNReal.div_pos hε.ne' (by norm_num)
  have hbound : ∀ i, μ {x | ε ≤ ‖T (g i) x - T f x‖ₑ} ≤
      ((ε / 2)⁻¹ * C₁) * ∫⁻ x, ‖(g i - f) x‖ₑ ∂μ := fun i ↦ by
    have h1 : μ {x | ε ≤ ‖T (g i) x - T f x‖ₑ} ≤ μ {x | ε / 2 < ‖T (g i - f) x‖ₑ} := by
      refine measure_mono_ae ?_
      filter_upwards [hdiff i] with x hx hle
      rw [hx, Pi.sub_apply]
      exact (ENNReal.half_lt_self hε.ne' hεtop).trans_le hle
    refine h1.trans ?_
    rw [mul_assoc, ← ENNReal.div_eq_inv_mul,
      ENNReal.le_div_iff_mul_le (Or.inl hε2.ne')
        (Or.inl (ENNReal.div_ne_top hεtop (by norm_num))), mul_comm]
    exact hweak (g i - f) ((hg i).sub hf) (ε / 2)
  have hmul : Tendsto (fun i ↦ ((ε / 2)⁻¹ * C₁) * ∫⁻ x, ‖(g i - f) x‖ₑ ∂μ) l (𝓝 0) := by
    simp only [Pi.sub_apply]
    simpa using ENNReal.Tendsto.const_mul hL1
      (Or.inr (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hε2.ne') hC₁))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul (fun _ ↦ zero_le) hbound

end WeakTypeConvergence

end TauCeti
