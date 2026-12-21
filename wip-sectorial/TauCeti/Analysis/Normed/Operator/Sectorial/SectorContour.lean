/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.Normed.Operator.Sectorial.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Decay classes, strip contour deformation, and Cauchy's formula on sectors

This file provides the complex-analytic backbone for the holomorphic functional calculus on
sectors:

* `TauCeti.IsSectorDecay`: the class `Ψ(S⁰_μ)` of holomorphic functions on `openSector μ`
  satisfying `‖ψ z‖ ≤ C * min (‖z‖ ^ s) (‖z‖ ^ (-s))` for some `C > 0, s > 0`.
* `TauCeti.IsSectorBounded` and `TauCeti.sectorSupNorm`: the class `H∞(S⁰_μ)` of bounded
  holomorphic functions on `openSector μ` and its supremum norm.
* `TauCeti.isSectorDecay_rho`: the standard regularizer `ρ(z) = z / (1 + z)²` belongs to
  `Ψ(S⁰_μ)` with exponent `s = 1` for every `0 ≤ μ < π`.
* `TauCeti.integral_strip_eq`: Cauchy–Goursat contour shifting along horizontal lines in a
  horizontal strip for exponentially decaying holomorphic functions `G : ℂ → F`.
* `TauCeti.sectorCauchyIntegral`: the log-polar contour integral along `∂S_θ`, together with
  Cauchy's integral formula on `openSector θ` (`sectorCauchyIntegral_eq_of_mem`) and vanishing
  outside `closedSector θ` (`sectorCauchyIntegral_eq_zero_of_notMem`).

## References

* A. McIntosh, *Operators which have an `H_∞` functional calculus*, Proc. Centre Math. Anal.
  Austral. Nat. Univ. **14** (1986), 210–231.
* M. Haase, *The Functional Calculus for Sectorial Operators*, Birkhäuser (2006), Chapter 2.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped Real

namespace TauCeti

/-! ### Holomorphic decay and bounded classes on sectors -/

/-- A function `ψ : ℂ → ℂ` belongs to the sector decay class `Ψ(S⁰_μ)` if it is holomorphic on
`openSector μ` and satisfies `‖ψ z‖ ≤ C * min (‖z‖ ^ s) (‖z‖ ^ (-s))` for some `C > 0, s > 0`. -/
def IsSectorDecay (μ : ℝ) (ψ : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ ψ (openSector μ) ∧
    ∃ C : ℝ, 0 < C ∧ ∃ s : ℝ, 0 < s ∧
      ∀ z ∈ openSector μ, ‖ψ z‖ ≤ C * min (‖z‖ ^ s) (‖z‖ ^ (-s))

/-- A function `f : ℂ → ℂ` belongs to `H∞(S⁰_μ)` if it is holomorphic and bounded on
`openSector μ`. -/
def IsSectorBounded (μ : ℝ) (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f (openSector μ) ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ openSector μ, ‖f z‖ ≤ M

/-- The supremum norm `sup_{z ∈ openSector μ} ‖f z‖`. -/
def sectorSupNorm (μ : ℝ) (f : ℂ → ℂ) : ℝ :=
  sSup (Set.range fun z : openSector μ ↦ ‖f z.val‖)

/-- The conjugate-reflection `ψ*(z) = conj (ψ (conj z))`. -/
def starConj (ψ : ℂ → ℂ) (z : ℂ) : ℂ :=
  starRingEnd ℂ (ψ (starRingEnd ℂ z))

/-- The standard regularizer `ρ(z) = z / (1 + z)²`. -/
def sectorRho (z : ℂ) : ℂ :=
  z / (1 + z) ^ 2

theorem sectorSupNorm_nonneg {μ : ℝ} (hμ : 0 < μ) (f : ℂ → ℂ) : 0 ≤ sectorSupNorm μ f := by
  by_cases hbdd : BddAbove (Set.range fun z : openSector μ ↦ ‖f z.val‖)
  · have h1 : (1 : ℂ) ∈ openSector μ := ofReal_pos_mem_openSector zero_lt_one hμ
    exact (norm_nonneg (f 1)).trans (le_csSup hbdd ⟨⟨1, h1⟩, rfl⟩)
  · rw [sectorSupNorm, Real.sSup_of_not_bddAbove hbdd]

theorem norm_le_sectorSupNorm {μ : ℝ} {f : ℂ → ℂ} (hf : IsSectorBounded μ f)
    {z : ℂ} (hz : z ∈ openSector μ) : ‖f z‖ ≤ sectorSupNorm μ f := by
  obtain ⟨_, M, _, hM⟩ := hf
  have hbdd : BddAbove (Set.range fun w : openSector μ ↦ ‖f w.val‖) :=
    ⟨M, forall_mem_range.mpr fun w ↦ hM w.val w.property⟩
  exact le_csSup hbdd ⟨⟨z, hz⟩, rfl⟩

theorem sectorSupNorm_le {μ : ℝ} (hμ : 0 < μ) {f : ℂ → ℂ} {M : ℝ}
    (hf : ∀ z ∈ openSector μ, ‖f z‖ ≤ M) : sectorSupNorm μ f ≤ M := by
  have hne : (Set.range fun z : openSector μ ↦ ‖f z.val‖).Nonempty :=
    ⟨‖f 1‖, ⟨⟨1, ofReal_pos_mem_openSector zero_lt_one hμ⟩, rfl⟩⟩
  exact csSup_le hne (forall_mem_range.mpr fun z ↦ hf z.val z.property)

theorem min_rpow_exp_eq (u s : ℝ) (hs : 0 < s) :
    min (Real.exp u ^ s) (Real.exp u ^ (-s)) = Real.exp (-s * |u|) := by
  rw [← Real.exp_mul, ← Real.exp_mul]
  rcases le_or_gt 0 u with hu | hu
  · rw [abs_of_nonneg hu, min_eq_right (Real.exp_le_exp.mpr (by nlinarith)), mul_comm]
  · rw [abs_of_neg hu, min_eq_left (Real.exp_le_exp.mpr (by nlinarith))]; ring_nf

theorem norm_exp_add_mul_I (u θ : ℝ) :
    ‖Complex.exp ((u : ℂ) + (θ : ℂ) * I)‖ = Real.exp u := by
  rw [Complex.norm_exp]; simp

theorem IsSectorDecay.isSectorBounded {μ : ℝ} {ψ : ℂ → ℂ} (hψ : IsSectorDecay μ ψ) :
    IsSectorBounded μ ψ := by
  obtain ⟨hdiff, C, hC, s, hs, hbd⟩ := hψ
  refine ⟨hdiff, C, hC.le, fun z hz ↦ (hbd z hz).trans ?_⟩
  have hmin : min (‖z‖ ^ s) (‖z‖ ^ (-s)) ≤ 1 := by
    rcases le_total ‖z‖ 1 with h1 | h1
    · exact (min_le_left _ _).trans (Real.rpow_le_one (norm_nonneg z) h1 hs.le)
    · exact (min_le_right _ _).trans
        (Real.rpow_le_one_of_one_le_of_nonpos h1 (neg_nonpos.mpr hs.le))
  nlinarith

theorem IsSectorDecay.mono {μ₁ μ₂ : ℝ} {ψ : ℂ → ℂ} (h : μ₁ ≤ μ₂) (hψ : IsSectorDecay μ₂ ψ) :
    IsSectorDecay μ₁ ψ :=
  ⟨hψ.1.mono (openSector_mono h),
    let ⟨C, hC, s, hs, hbd⟩ := hψ.2
    ⟨C, hC, s, hs, fun z hz ↦ hbd z (openSector_mono h hz)⟩⟩

theorem IsSectorDecay.add {μ : ℝ} {ψ φ : ℂ → ℂ}
    (hψ : IsSectorDecay μ ψ) (hφ : IsSectorDecay μ φ) :
    IsSectorDecay μ (fun z ↦ ψ z + φ z) := by
  obtain ⟨hd1, C₁, hC₁, s₁, hs₁, hb1⟩ := hψ
  obtain ⟨hd2, C₂, hC₂, s₂, hs₂, hb2⟩ := hφ
  refine ⟨hd1.add hd2, C₁ + C₂, by positivity, min s₁ s₂, lt_min hs₁ hs₂, fun z hz ↦ ?_⟩
  have hle : ∀ {s s' : ℝ}, 0 < s → s ≤ s' →
      min (‖z‖ ^ s') (‖z‖ ^ (-s')) ≤ min (‖z‖ ^ s) (‖z‖ ^ (-s)) := fun {s s'} _ hss' ↦ by
    have hpos : 0 < ‖z‖ := norm_pos_iff.mpr (mem_openSector.mp hz).1
    rcases le_total ‖z‖ 1 with h1 | h1
    · exact (min_le_left _ _).trans (le_min (Real.rpow_le_rpow_of_exponent_ge hpos h1 hss')
        ((Real.rpow_le_one hpos.le h1 (by linarith)).trans
          (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hpos h1 (by linarith))))
    · exact (min_le_right _ _).trans (le_min
        ((Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)).trans
          (Real.one_le_rpow h1 (by linarith)))
        (Real.rpow_le_rpow_of_exponent_le h1 (by linarith)))
  have h1 := (hb1 z hz).trans
    (mul_le_mul_of_nonneg_left (hle (lt_min hs₁ hs₂) (min_le_left s₁ s₂)) hC₁.le)
  have h2 := (hb2 z hz).trans
    (mul_le_mul_of_nonneg_left (hle (lt_min hs₁ hs₂) (min_le_right s₁ s₂)) hC₂.le)
  calc ‖ψ z + φ z‖ ≤ ‖ψ z‖ + ‖φ z‖ := norm_add_le _ _
    _ ≤ (C₁ + C₂) * min (‖z‖ ^ min s₁ s₂) (‖z‖ ^ (-min s₁ s₂)) := by linarith

theorem IsSectorDecay.smul {μ : ℝ} {ψ : ℂ → ℂ} (c : ℂ) (hψ : IsSectorDecay μ ψ) :
    IsSectorDecay μ (fun z ↦ c * ψ z) := by
  obtain ⟨hd, C, hC, s, hs, hb⟩ := hψ
  refine ⟨(differentiableOn_const c).mul hd, (‖c‖ + 1) * C, by positivity, s, hs, fun z hz ↦ ?_⟩
  rw [norm_mul]
  calc ‖c‖ * ‖ψ z‖ ≤ (‖c‖ + 1) * (C * min (‖z‖ ^ s) (‖z‖ ^ (-s))) :=
        mul_le_mul (by linarith) (hb z hz) (norm_nonneg _) (by positivity)
    _ = (‖c‖ + 1) * C * min (‖z‖ ^ s) (‖z‖ ^ (-s)) := by ring

theorem IsSectorDecay.mul_bounded {μ : ℝ} {f ψ : ℂ → ℂ}
    (hf : IsSectorBounded μ f) (hψ : IsSectorDecay μ ψ) :
    IsSectorDecay μ (fun z ↦ f z * ψ z) := by
  obtain ⟨hdf, M, hM, hbf⟩ := hf
  obtain ⟨hdψ, C, hC, s, hs, hbψ⟩ := hψ
  refine ⟨hdf.mul hdψ, (M + 1) * C, by positivity, s, hs, fun z hz ↦ ?_⟩
  rw [norm_mul]
  calc ‖f z‖ * ‖ψ z‖ ≤ (M + 1) * (C * min (‖z‖ ^ s) (‖z‖ ^ (-s))) :=
        mul_le_mul ((hbf z hz).trans (by linarith)) (hbψ z hz) (norm_nonneg _) (by positivity)
    _ = (M + 1) * C * min (‖z‖ ^ s) (‖z‖ ^ (-s)) := by ring

theorem IsSectorDecay.mul {μ : ℝ} {ψ φ : ℂ → ℂ}
    (hψ : IsSectorDecay μ ψ) (hφ : IsSectorDecay μ φ) :
    IsSectorDecay μ (fun z ↦ ψ z * φ z) :=
  hφ.mul_bounded hψ.isSectorBounded

theorem IsSectorDecay.scale {μ t : ℝ} {ψ : ℂ → ℂ} (ht : 0 < t) (hψ : IsSectorDecay μ ψ) :
    IsSectorDecay μ (fun z ↦ ψ ((t : ℂ) * z)) := by
  obtain ⟨hd, C, hC, s, hs, hb⟩ := hψ
  refine ⟨hd.comp ((differentiableOn_const (t : ℂ)).mul differentiableOn_id)
    (fun z hz ↦ pos_mul_mem_openSector ht hz),
    C * max (t ^ s) (t ^ (-s)), by positivity, s, hs, fun z hz ↦ ?_⟩
  have h1 := hb ((t : ℂ) * z) (pos_mul_mem_openSector ht hz)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le,
    Real.mul_rpow ht.le (norm_nonneg z), Real.mul_rpow ht.le (norm_nonneg z)] at h1
  have hmin : min (t ^ s * ‖z‖ ^ s) (t ^ (-s) * ‖z‖ ^ (-s)) ≤
      max (t ^ s) (t ^ (-s)) * min (‖z‖ ^ s) (‖z‖ ^ (-s)) := by
    rw [mul_min_of_nonneg _ _ (le_trans (Real.rpow_nonneg ht.le s) (le_max_left _ _))]
    refine le_min ?_ ?_
    · exact (min_le_left _ _).trans
        (mul_le_mul_of_nonneg_right (le_max_left (t ^ s) (t ^ (-s)))
          (Real.rpow_nonneg (norm_nonneg z) s))
    · exact (min_le_right _ _).trans
        (mul_le_mul_of_nonneg_right (le_max_right (t ^ s) (t ^ (-s)))
          (Real.rpow_nonneg (norm_nonneg z) (-s)))
  calc ‖ψ ((t : ℂ) * z)‖ ≤ C * (max (t ^ s) (t ^ (-s)) * min (‖z‖ ^ s) (‖z‖ ^ (-s))) :=
        h1.trans (mul_le_mul_of_nonneg_left hmin hC.le)
    _ = C * max (t ^ s) (t ^ (-s)) * min (‖z‖ ^ s) (‖z‖ ^ (-s)) := by ring

theorem IsSectorDecay.starConj {μ : ℝ} {ψ : ℂ → ℂ} (hμ : μ ≤ π) (hψ : IsSectorDecay μ ψ) :
    IsSectorDecay μ (TauCeti.starConj ψ) := by
  obtain ⟨hd, C, hC, s, hs, hb⟩ := hψ
  refine ⟨fun z hz ↦ ?_, C, hC, s, hs, fun z hz ↦ ?_⟩
  · have hzc : starRingEnd ℂ z ∈ openSector μ := conj_mem_openSector hz
    have hc : HasDerivAt ψ (deriv ψ (starRingEnd ℂ z)) (starRingEnd ℂ z) :=
      (hd.differentiableAt ((isOpen_openSector hμ).mem_nhds hzc)).hasDerivAt
    have hconj : HasDerivAt (TauCeti.starConj ψ)
        (starRingEnd ℂ (deriv ψ (starRingEnd ℂ z))) z := by
      rw [hasDerivAt_iff_tendsto_slope] at hc ⊢
      have hcomp : Tendsto (fun w ↦ slope ψ (starRingEnd ℂ z) (starRingEnd ℂ w))
          (𝓝[≠] z) (𝓝 (deriv ψ (starRingEnd ℂ z))) :=
        hc.comp (tendsto_nhdsWithin_iff.mpr
          ⟨Complex.continuous_conj.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
            eventually_nhdsWithin_of_forall fun w (hw : w ≠ z) ↦ by
              have h := (map_ne_zero (starRingEnd ℂ)).mpr (sub_ne_zero.mpr hw)
              rwa [map_sub, sub_ne_zero] at h⟩)
      refine (Complex.continuous_conj.continuousAt.tendsto.comp hcomp).congr fun w ↦ ?_
      simp [TauCeti.starConj, slope_def_field]
    exact hconj.differentiableAt.differentiableWithinAt
  · simpa only [TauCeti.starConj, Complex.norm_conj] using
      hb (starRingEnd ℂ z) (conj_mem_openSector hz)

/-- Check: `ρ(z) = z / (1 + z)²` belongs to `Ψ(S⁰_μ)` with exponent `s = 1` for every
`0 ≤ μ < π`. -/
theorem isSectorDecay_rho {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ : μ < π) : IsSectorDecay μ sectorRho := by
  have hcos : -1 < Real.cos μ := by
    rw [← Real.cos_pi]
    exact Real.strictAntiOn_cos ⟨hμ0, hμ.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hμ
  have hdenom : ∀ z ∈ openSector μ,
      (1 + Real.cos μ) / 2 * (1 + ‖z‖) ^ 2 ≤ ‖1 + z‖ ^ 2 := by
    intro z hz
    have hz' := mem_openSector.mp hz
    have hre : ‖z‖ * Real.cos μ ≤ z.re := by
      have hcos_le : Real.cos μ ≤ Real.cos z.arg := by
        rw [← Real.cos_abs z.arg]
        exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, by linarith [hz'.2]⟩
          ⟨hμ0, hμ.le⟩ hz'.2.le
      have hre_eq : z.re = ‖z‖ * Real.cos z.arg := by
        rw [Complex.cos_arg hz'.1, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hz'.1)]
      rw [hre_eq]
      exact mul_le_mul_of_nonneg_left hcos_le (norm_nonneg z)
    have hsq : ‖1 + z‖ ^ 2 = 1 + 2 * z.re + ‖z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
      simp only [add_re, one_re, add_im, one_im, zero_add]
      ring
    nlinarith [sq_nonneg (1 - ‖z‖), norm_nonneg z, Real.cos_le_one μ]
  have hpos_c : 0 < (1 + Real.cos μ) / 2 := by linarith
  have hne : ∀ z ∈ openSector μ, 1 + z ≠ 0 := fun z hz h0 ↦ by
    have := hdenom z hz
    rw [h0, norm_zero, zero_pow two_ne_zero] at this
    have hpos : 0 < (1 + Real.cos μ) / 2 * (1 + ‖z‖) ^ 2 := by positivity
    linarith
  refine ⟨DifferentiableOn.div differentiableOn_id
    (((differentiableOn_const 1).add differentiableOn_id).pow 2)
    (fun z hz ↦ pow_ne_zero 2 (hne z hz)),
    ((1 + Real.cos μ) / 2)⁻¹, inv_pos.mpr hpos_c, 1, zero_lt_one, fun z hz ↦ ?_⟩
  rw [sectorRho, norm_div, norm_pow]
  have hd : (1 + Real.cos μ) / 2 * (1 + ‖z‖) ^ 2 ≤ ‖1 + z‖ ^ 2 := hdenom z hz
  have h1 : ‖z‖ / ‖1 + z‖ ^ 2 ≤ ((1 + Real.cos μ) / 2)⁻¹ * (‖z‖ / (1 + ‖z‖) ^ 2) := by
    rw [inv_mul_eq_div, div_div, mul_comm ((1 + ‖z‖) ^ 2)]
    exact div_le_div_of_nonneg_left (norm_nonneg z) (by positivity) hd
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hpos_c.le))
  rw [Real.rpow_one, Real.rpow_neg_one]
  refine le_min ?_ ?_
  · exact div_le_self (norm_nonneg z) (by nlinarith [norm_nonneg z])
  · rw [div_le_iff₀ (by positivity : 0 < (1 + ‖z‖) ^ 2)]
    have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr (mem_openSector.mp hz).1
    calc ‖z‖ = ‖z‖⁻¹ * ‖z‖ ^ 2 := by field_simp
      _ ≤ ‖z‖⁻¹ * (1 + ‖z‖) ^ 2 := by gcongr; linarith

/-! ### Exponential decay integrability and strip contour shifting -/

/-- `u ↦ exp (-s * |u|)` is integrable on `ℝ`. -/
theorem integrable_exp_neg_mul_abs {s : ℝ} (hs : 0 < s) :
    Integrable (fun u : ℝ ↦ Real.exp (-s * |u|)) volume := by
  have h1 : IntegrableOn (fun u : ℝ ↦ Real.exp (-s * u)) (Ioi 0) volume := by
    simpa [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0
  have h2 : IntegrableOn (fun u : ℝ ↦ Real.exp (s * u)) (Iic 0) volume :=
    integrableOn_exp_mul_Iic hs 0
  have hpos : IntegrableOn (fun u : ℝ ↦ Real.exp (-s * |u|)) (Ioi 0) volume :=
    h1.congr_fun (fun u (hu : 0 < u) ↦ by rw [abs_of_pos hu]) measurableSet_Ioi
  have hneg : IntegrableOn (fun u : ℝ ↦ Real.exp (-s * |u|)) (Iic 0) volume :=
    h2.congr_fun (fun u (hu : u ≤ 0) ↦ by rw [abs_of_nonpos hu]; ring_nf) measurableSet_Iic
  rw [← integrableOn_univ, ← Iic_union_Ioi]
  exact hneg.union hpos

/-- Integral of `u ↦ exp (-s * |u|)` over `ℝ` equals `2 / s`. -/
theorem integral_exp_neg_mul_abs {s : ℝ} (hs : 0 < s) :
    ∫ u : ℝ, Real.exp (-s * |u|) = 2 / s := by
  have h1 : IntegrableOn (fun u : ℝ ↦ Real.exp (-s * |u|)) (Ioi 0) volume :=
    (integrable_exp_neg_mul_abs hs).integrableOn
  have h2 : IntegrableOn (fun u : ℝ ↦ Real.exp (-s * |u|)) (Iic 0) volume :=
    (integrable_exp_neg_mul_abs hs).integrableOn
  have hunion : ∫ u : ℝ, Real.exp (-s * |u|) =
      (∫ u in Iic (0 : ℝ), Real.exp (-s * |u|)) + ∫ u in Ioi (0 : ℝ), Real.exp (-s * |u|) := by
    rw [← setIntegral_univ, ← Iic_union_Ioi,
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi h2 h1]
  rw [hunion]
  have hi1 : ∫ u in Ioi (0 : ℝ), Real.exp (-s * |u|) = 1 / s := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun u (hu : 0 < u) ↦ by rw [abs_of_pos hu])]
    simpa [neg_mul] using integral_exp_mul_Ioi (neg_lt_zero.mpr hs) 0
  have hi2 : ∫ u in Iic (0 : ℝ), Real.exp (-s * |u|) = 1 / s := by
    rw [setIntegral_congr_fun measurableSet_Iic
      (fun u (hu : u ≤ 0) ↦ by show Real.exp (-s * |u|) = Real.exp (s * u); rw [abs_of_nonpos hu]; ring_nf)]
    simpa using integral_exp_mul_Iic hs 0
  rw [hi1, hi2]; ring

/-- **Strip contour shifting.** If `G : ℂ → F` is holomorphic on the closed strip
`{w : ℂ | θ₁ ≤ w.im ∧ w.im ≤ θ₂}` and decays exponentially `‖G w‖ ≤ C * exp (-s * |w.re|)`
uniformly on that strip, then the line integrals along `im w = θ₁` and `im w = θ₂` are equal. -/
theorem integral_strip_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {G : ℂ → F} {θ₁ θ₂ C s : ℝ} (hθ : θ₁ ≤ θ₂) (hs : 0 < s)
    (hdiff : DifferentiableOn ℂ G {w : ℂ | θ₁ ≤ w.im ∧ w.im ≤ θ₂})
    (hdecay : ∀ w : ℂ, θ₁ ≤ w.im → w.im ≤ θ₂ → ‖G w‖ ≤ C * Real.exp (-s * |w.re|)) :
    (∫ u : ℝ, G ((u : ℂ) + (θ₁ : ℂ) * I)) = ∫ u : ℝ, G ((u : ℂ) + (θ₂ : ℂ) * I) := by
  have hint : ∀ θ, θ₁ ≤ θ → θ ≤ θ₂ → Integrable (fun u : ℝ ↦ G ((u : ℂ) + (θ : ℂ) * I)) volume :=
    fun θ h1 h2 ↦ by
      have hcont : Continuous (fun u : ℝ ↦ G ((u : ℂ) + (θ : ℂ) * I)) :=
        hdiff.continuousOn.comp_continuous (continuous_ofReal.add continuous_const) fun u ↦ by
          simp [h1, h2]
      refine ((integrable_exp_neg_mul_abs hs).const_mul C).mono' hcont.aestronglyMeasurable
        (Eventually.of_forall fun u ↦ ?_)
      simpa using hdecay ((u : ℂ) + (θ : ℂ) * I) (by simp [h1]) (by simp [h2])
  have hrect : ∀ R : ℝ, 0 < R →
      ‖(∫ u in (-R)..R, G ((u : ℂ) + (θ₁ : ℂ) * I)) -
        (∫ u in (-R)..R, G ((u : ℂ) + (θ₂ : ℂ) * I))‖ ≤
        2 * (θ₂ - θ₁) * C * Real.exp (-s * R) := by
    intro R hR
    have hsub : (uIcc (-R) R) ×ℂ (uIcc θ₁ θ₂) ⊆ {w : ℂ | θ₁ ≤ w.im ∧ w.im ≤ θ₂} := by
      intro w hw; rw [uIcc_of_le hθ] at hw; exact hw.2
    have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn G
      (((-R : ℝ) : ℂ) + (θ₁ : ℂ) * I) ((R : ℂ) + (θ₂ : ℂ) * I) (hdiff.mono (by simpa using hsub))
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, add_im, mul_im, zero_add] at hcauchy
    have heq : (∫ u in (-R)..R, G ((u : ℂ) + (θ₁ : ℂ) * I)) -
        (∫ u in (-R)..R, G ((u : ℂ) + (θ₂ : ℂ) * I)) =
        I • (∫ y in θ₁..θ₂, G (((-R : ℝ) : ℂ) + (y : ℂ) * I)) -
        I • (∫ y in θ₁..θ₂, G ((R : ℂ) + (y : ℂ) * I)) :=
      eq_sub_of_add_eq (sub_eq_zero.mp hcauchy)
    rw [heq]
    have hside : ∀ r : ℝ, |r| = R →
        ‖I • (∫ y in θ₁..θ₂, G ((r : ℂ) + (y : ℂ) * I))‖ ≤
          (θ₂ - θ₁) * C * Real.exp (-s * R) := fun r hr ↦ by
      rw [norm_smul, Complex.norm_I, one_mul]
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := θ₁) (b := θ₂)
        (C := C * Real.exp (-s * R)) (f := fun y : ℝ ↦ G ((r : ℂ) + (y : ℂ) * I)) fun y hy ↦ by
          rw [uIoc_of_le hθ] at hy
          have := hdecay ((r : ℂ) + (y : ℂ) * I) (by simp [hy.1.le]) (by simp [hy.2])
          simpa [hr] using this
      rw [abs_of_nonneg (sub_nonneg.mpr hθ)] at hle; linarith
    calc ‖I • (∫ y in θ₁..θ₂, G (((-R : ℝ) : ℂ) + (y : ℂ) * I)) -
            I • (∫ y in θ₁..θ₂, G ((R : ℂ) + (y : ℂ) * I))‖
        ≤ ‖I • (∫ y in θ₁..θ₂, G (((-R : ℝ) : ℂ) + (y : ℂ) * I))‖ +
            ‖I • (∫ y in θ₁..θ₂, G ((R : ℂ) + (y : ℂ) * I))‖ := norm_sub_le _ _
      _ ≤ (θ₂ - θ₁) * C * Real.exp (-s * R) + (θ₂ - θ₁) * C * Real.exp (-s * R) :=
            add_le_add (hside (-R) (by rw [abs_neg, abs_of_pos hR])) (hside R (abs_of_pos hR))
      _ = 2 * (θ₂ - θ₁) * C * Real.exp (-s * R) := by ring
  have hlim1 := intervalIntegral_tendsto_integral (hint θ₁ le_rfl hθ)
    tendsto_neg_atTop_atBot tendsto_id
  have hlim2 := intervalIntegral_tendsto_integral (hint θ₂ hθ le_rfl)
    tendsto_neg_atTop_atBot tendsto_id
  have hzero : Tendsto (fun R : ℝ ↦ 2 * (θ₂ - θ₁) * C * Real.exp (-s * R)) atTop (𝓝 0) := by
    have hexp := Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hs) tendsto_id)
    simpa using hexp.const_mul (2 * (θ₂ - θ₁) * C)
  have hnorm_zero := squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (eventually_atTop.mpr ⟨1, fun R hR ↦ hrect R (by linarith)⟩) hzero
  exact sub_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique (hlim1.sub hlim2).norm hnorm_zero))

/-! ### Sector Cauchy integral formula -/

/-- The log-polar boundary integral along `∂S_θ` (oriented positively around `S_θ`) of
`λ ↦ ψ λ * (λ - z)⁻¹`. -/
def sectorCauchyIntegral (θ : ℝ) (ψ : ℂ → ℂ) (z : ℂ) : ℂ :=
  ((2 * π : ℂ) * I)⁻¹ *
    ((∫ u : ℝ, Complex.exp ((u : ℂ) - (θ : ℂ) * I) * ψ (Complex.exp ((u : ℂ) - (θ : ℂ) * I)) *
        (Complex.exp ((u : ℂ) - (θ : ℂ) * I) - z)⁻¹) -
     (∫ u : ℝ, Complex.exp ((u : ℂ) + (θ : ℂ) * I) * ψ (Complex.exp ((u : ℂ) + (θ : ℂ) * I)) *
        (Complex.exp ((u : ℂ) + (θ : ℂ) * I) - z)⁻¹))

/-- Geometric lower bound on `‖exp (u + φ i) - z‖` whenever `φ` and `z.arg` are separated by
at least `δ ∈ (0, π]` modulo `2π`. -/
theorem norm_exp_sub_ge_of_angle_gap {u φ δ : ℝ} {z : ℂ} (hz : z ≠ 0)
    (hδ0 : 0 < δ) (hδπ : δ ≤ π) (hgap1 : δ ≤ |φ - z.arg|) (hgap2 : |φ - z.arg| ≤ 2 * π - δ) :
    Real.sqrt ((1 - Real.cos δ) / 2) * Real.exp u ≤ ‖Complex.exp ((u : ℂ) + (φ : ℂ) * I) - z‖ := by
  have hcos_lt : Real.cos δ < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hδ0.le, hδπ⟩ hδ0
  have hcos_le : Real.cos (φ - z.arg) ≤ Real.cos δ := by
    rcases le_or_gt |φ - z.arg| π with hle | hgt
    · rw [← Real.cos_abs (φ - z.arg)]
      exact Real.strictAntiOn_cos.antitoneOn ⟨hδ0.le, hδπ⟩ ⟨abs_nonneg _, hle⟩ hgap1
    · rw [← Real.cos_abs (φ - z.arg), ← Real.cos_two_pi_sub]
      exact Real.strictAntiOn_cos.antitoneOn ⟨hδ0.le, hδπ⟩ ⟨by linarith, by linarith⟩ (by linarith)
  set w := Complex.exp ((u : ℂ) + (φ : ℂ) * I)
  have hw_norm : ‖w‖ = Real.exp u := norm_exp_add_mul_I u φ
  have hwr : w.re = Real.exp u * Real.cos φ := by
    simp only [w, Complex.exp_add, Complex.exp_mul_I, Complex.mul_re, Complex.add_re,
      Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.I_re, Complex.I_im,
      Complex.exp_ofReal_re, Complex.exp_ofReal_im, mul_zero, sub_zero, zero_mul, add_zero,
      mul_one, Complex.sin_ofReal_im]
  have hwi : w.im = Real.exp u * Real.sin φ := by
    simp only [w, Complex.exp_add, Complex.exp_mul_I, Complex.mul_im, Complex.add_im,
      Complex.sin_ofReal_re, Complex.I_re, Complex.I_im,
      Complex.exp_ofReal_re, Complex.exp_ofReal_im, mul_zero, zero_mul, add_zero,
      mul_one, Complex.cos_ofReal_im, zero_add]
  have hinner : w.re * z.re + w.im * z.im = Real.exp u * ‖z‖ * Real.cos (φ - z.arg) := by
    have hzr : z.re = ‖z‖ * Real.cos z.arg := by
      rw [Complex.cos_arg hz, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hz)]
    have hzi : z.im = ‖z‖ * Real.sin z.arg := by
      rw [Complex.sin_arg, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hz)]
    rw [hwr, hwi, hzr, hzi, Real.cos_sub]; ring
  have hsq : ‖w - z‖ ^ 2 = Real.exp u ^ 2 + ‖z‖ ^ 2 - 2 * (w.re * z.re + w.im * z.im) := by
    rw [← hw_norm, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
    simp only [sub_re, sub_im]; ring
  have hbound_sq : ((1 - Real.cos δ) / 2) * Real.exp u ^ 2 ≤ ‖w - z‖ ^ 2 := by
    rw [hsq, hinner]
    have hprod : 2 * (Real.exp u * ‖z‖ * Real.cos (φ - z.arg)) ≤
        2 * (Real.exp u * ‖z‖ * Real.cos δ) := by
      have : 0 ≤ Real.exp u * ‖z‖ := mul_nonneg (Real.exp_pos u).le (norm_nonneg z)
      nlinarith
    have h1 : Real.cos δ ≤ 1 := Real.cos_le_one _
    have h2 : -1 ≤ Real.cos δ := Real.neg_one_le_cos _
    rcases le_or_gt (Real.cos δ) 0 with hc0 | hc0
    · nlinarith [sq_nonneg ‖z‖, sq_nonneg (Real.exp u),
        mul_nonneg (Real.exp_pos u).le (norm_nonneg z)]
    · nlinarith [sq_nonneg (‖z‖ - Real.cos δ * Real.exp u), sq_nonneg (Real.exp u)]
  have hsqrt : (Real.sqrt ((1 - Real.cos δ) / 2) * Real.exp u) ^ 2 ≤ ‖w - z‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    exact hbound_sq
  nlinarith [Real.sqrt_nonneg ((1 - Real.cos δ) / 2), Real.exp_pos u, norm_nonneg (w - z)]

/-- **Vanishing of the sector Cauchy integral outside `closedSector θ`.** -/
theorem sectorCauchyIntegral_eq_zero_of_notMem {θ μ : ℝ} {ψ : ℂ → ℂ} {z : ℂ}
    (hθ0 : 0 ≤ θ) (hθμ : θ < μ) (hμ : μ ≤ π) (hψ : IsSectorDecay μ ψ)
    (hz : z ∉ closedSector θ) : sectorCauchyIntegral θ ψ z = 0 := by
  obtain ⟨hdiff, C, _, s, hs, hbd⟩ := hψ
  rw [mem_closedSector, not_or, not_le] at hz
  set δ := |z.arg| - θ
  have hδ0 : 0 < δ := sub_pos.mpr hz.2
  have hδπ : δ ≤ π := by linarith [Complex.abs_arg_le_pi z]
  have hcos_lt : Real.cos δ < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hδ0.le, hδπ⟩ hδ0
  set c := Real.sqrt ((1 - Real.cos δ) / 2)
  have hc : 0 < c := Real.sqrt_pos.mpr (by linarith)
  have hlower : ∀ u φ : ℝ, |φ| ≤ θ → c * Real.exp u ≤ ‖Complex.exp ((u : ℂ) + (φ : ℂ) * I) - z‖ :=
    fun u φ hφ ↦ by
      have hg1 : δ ≤ |φ - z.arg| := by
        have := abs_sub_abs_le_abs_sub z.arg φ; rw [abs_sub_comm] at this; linarith
      have hg2 : |φ - z.arg| ≤ 2 * π - δ := by
        have hsum : |φ - z.arg| ≤ |φ| + |z.arg| := by
          simpa [sub_eq_add_neg] using abs_add_le φ (-z.arg)
        linarith [Complex.abs_arg_le_pi z]
      exact norm_exp_sub_ge_of_angle_gap hz.1 hδ0 hδπ hg1 hg2
  let G : ℂ → ℂ := fun w ↦ Complex.exp w * ψ (Complex.exp w) * (Complex.exp w - z)⁻¹
  have hG_diff : DifferentiableOn ℂ G {w : ℂ | -θ ≤ w.im ∧ w.im ≤ θ} := by
    have hmem : ∀ w ∈ {w : ℂ | -θ ≤ w.im ∧ w.im ≤ θ}, Complex.exp w ∈ openSector μ := fun w hw ↦ by
      rw [← Complex.re_add_im w]; exact exp_mem_openSector ((abs_le.mpr hw).trans_lt hθμ) hμ
    have hne : ∀ w ∈ {w : ℂ | -θ ≤ w.im ∧ w.im ≤ θ}, Complex.exp w - z ≠ 0 := fun w hw h0 ↦ by
      have hpos : 0 < c * Real.exp w.re := mul_pos hc (Real.exp_pos _)
      have hle := hlower w.re w.im (abs_le.mpr hw)
      rw [Complex.re_add_im w, h0, norm_zero] at hle; linarith
    exact (Complex.differentiable_exp.differentiableOn.mul
      (hdiff.comp Complex.differentiable_exp.differentiableOn hmem)).mul
      ((Complex.differentiable_exp.differentiableOn.sub (differentiableOn_const z)).inv hne)
  have hG_decay : ∀ w : ℂ, -θ ≤ w.im → w.im ≤ θ → ‖G w‖ ≤ (C / c) * Real.exp (-s * |w.re|) := by
    intro w h1 h2
    have hmem : Complex.exp w ∈ openSector μ := by
      rw [← Complex.re_add_im w]; exact exp_mem_openSector ((abs_le.mpr ⟨h1, h2⟩).trans_lt hθμ) hμ
    have hψw : ‖ψ (Complex.exp w)‖ ≤ C * Real.exp (-s * |w.re|) := by
      have h := hbd (Complex.exp w) hmem
      rwa [Complex.norm_exp, min_rpow_exp_eq w.re s hs] at h
    have hlow : c * Real.exp w.re ≤ ‖Complex.exp w - z‖ := by
      simpa only [Complex.re_add_im w] using hlower w.re w.im (abs_le.mpr ⟨h1, h2⟩)
    have hquot : ‖Complex.exp w‖ / ‖Complex.exp w - z‖ ≤ c⁻¹ := by
      rw [Complex.norm_exp, div_le_iff₀ (lt_of_lt_of_le (mul_pos hc (Real.exp_pos _)) hlow)]
      calc Real.exp w.re = c⁻¹ * (c * Real.exp w.re) := by field_simp [hc.ne']
        _ ≤ c⁻¹ * ‖Complex.exp w - z‖ := mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr hc.le)
    simp only [G, norm_mul, norm_inv]
    calc ‖Complex.exp w‖ * ‖ψ (Complex.exp w)‖ * ‖Complex.exp w - z‖⁻¹
        = (‖Complex.exp w‖ / ‖Complex.exp w - z‖) * ‖ψ (Complex.exp w)‖ := by ring
      _ ≤ c⁻¹ * (C * Real.exp (-s * |w.re|)) :=
          mul_le_mul hquot hψw (norm_nonneg _) (inv_nonneg.mpr hc.le)
      _ = (C / c) * Real.exp (-s * |w.re|) := by ring
  have hshift := integral_strip_eq (by linarith : -θ ≤ θ) hs hG_diff hG_decay
  have heq : (∫ u : ℝ, G ((u : ℂ) - (θ : ℂ) * I)) = ∫ u : ℝ, G ((u : ℂ) + (θ : ℂ) * I) := by
    simpa [sub_eq_add_neg, neg_mul] using hshift
  simp only [sectorCauchyIntegral]
  change ((2 * π : ℂ) * I)⁻¹ * ((∫ u : ℝ, G ((u : ℂ) - (θ : ℂ) * I)) -
    (∫ u : ℝ, G ((u : ℂ) + (θ : ℂ) * I))) = 0
  rw [heq, sub_self, mul_zero]

/-- Elementary boundary integral of `w ↦ w⁻¹` around the square `[-ε, ε] × [-ε, ε]` equals
`2 * π * I`. -/
private theorem integral_boundary_square_inv {ε : ℝ} (hε : 0 < ε) :
    (∫ x : ℝ in (-ε)..ε, ((x : ℂ) + (-(ε : ℂ)) * I)⁻¹) -
      (∫ x : ℝ in (-ε)..ε, ((x : ℂ) + (ε : ℂ) * I)⁻¹) +
      I * (∫ y : ℝ in (-ε)..ε, ((ε : ℂ) + (y : ℂ) * I)⁻¹) -
      I * (∫ y : ℝ in (-ε)..ε, ((-(ε : ℂ)) + (y : ℂ) * I)⁻¹) = (2 * π : ℂ) * I := by
  have hd_bot : ∀ t : ℝ, (t : ℂ) + (-(ε : ℂ)) * I ≠ 0 := fun t h ↦ by
    have := congrArg Complex.im h; simp at this; linarith
  have hd_top : ∀ t : ℝ, (t : ℂ) + (ε : ℂ) * I ≠ 0 := fun t h ↦ by
    have := congrArg Complex.im h; simp at this; linarith
  have hd_right : ∀ t : ℝ, (ε : ℂ) + (t : ℂ) * I ≠ 0 := fun t h ↦ by
    have := congrArg Complex.re h; simp at this; linarith
  have hd_left : ∀ t : ℝ, (-(ε : ℂ)) + (t : ℂ) * I ≠ 0 := fun t h ↦ by
    have := congrArg Complex.re h; simp at this; linarith
  have hi_bot : IntervalIntegrable (fun t : ℝ ↦ ((t : ℂ) + (-(ε : ℂ)) * I)⁻¹) volume (-ε) ε :=
    ((continuous_ofReal.add continuous_const).inv₀ hd_bot).intervalIntegrable _ _
  have hi_top : IntervalIntegrable (fun t : ℝ ↦ ((t : ℂ) + (ε : ℂ) * I)⁻¹) volume (-ε) ε :=
    ((continuous_ofReal.add continuous_const).inv₀ hd_top).intervalIntegrable _ _
  have hi_right : IntervalIntegrable (fun t : ℝ ↦ ((ε : ℂ) + (t : ℂ) * I)⁻¹) volume (-ε) ε :=
    ((continuous_const.add (continuous_ofReal.mul continuous_const)).inv₀
      hd_right).intervalIntegrable _ _
  have hi_left : IntervalIntegrable (fun t : ℝ ↦ ((-(ε : ℂ)) + (t : ℂ) * I)⁻¹) volume (-ε) ε :=
    ((continuous_const.add (continuous_ofReal.mul continuous_const)).inv₀
      hd_left).intervalIntegrable _ _
  have h1 : ∀ t : ℝ, ((t : ℂ) + (-(ε : ℂ)) * I)⁻¹ - ((t : ℂ) + (ε : ℂ) * I)⁻¹ =
      (2 * I) * ((ε / (t ^ 2 + ε ^ 2) : ℝ) : ℂ) := fun t ↦ by
    have hpos : (t : ℂ) ^ 2 + (ε : ℂ) ^ 2 ≠ 0 := by
      exact_mod_cast (show t ^ 2 + ε ^ 2 ≠ 0 by positivity)
    have hprod : ((t : ℂ) + (-(ε : ℂ)) * I) * ((t : ℂ) + (ε : ℂ) * I) = (t : ℂ) ^ 2 + (ε : ℂ) ^ 2 := by
      ring_nf; rw [Complex.I_sq]; ring
    rw [inv_sub_inv (hd_bot t) (hd_top t), hprod]
    push_cast; field_simp [hpos]; ring
  have h2 : ∀ t : ℝ, I * ((ε : ℂ) + (t : ℂ) * I)⁻¹ - I * ((-(ε : ℂ)) + (t : ℂ) * I)⁻¹ =
      (2 * I) * ((ε / (t ^ 2 + ε ^ 2) : ℝ) : ℂ) := fun t ↦ by
    have hpos : (t : ℂ) ^ 2 + (ε : ℂ) ^ 2 ≠ 0 := by
      exact_mod_cast (show t ^ 2 + ε ^ 2 ≠ 0 by positivity)
    have hprod : ((ε : ℂ) + (t : ℂ) * I) * ((-(ε : ℂ)) + (t : ℂ) * I) =
        -((t : ℂ) ^ 2 + (ε : ℂ) ^ 2) := by
      ring_nf; rw [Complex.I_sq]; ring
    rw [← mul_sub, inv_sub_inv (hd_right t) (hd_left t), hprod]
    push_cast; field_simp [hpos]; ring
  have hreal : ∫ t : ℝ in (-ε)..ε, ε / (t ^ 2 + ε ^ 2) = π / 2 := by
    have hsubst : ∫ t : ℝ in (-ε)..ε, ε / (t ^ 2 + ε ^ 2) =
        ∫ u : ℝ in (-1 : ℝ)..1, (1 + u ^ 2)⁻¹ := by
      have hcomp := intervalIntegral.integral_comp_mul_left (a := -1) (b := 1)
        (f := fun t : ℝ ↦ ε / (t ^ 2 + ε ^ 2)) hε.ne'
      simp only [mul_neg, mul_one, smul_eq_mul] at hcomp
      have hsc : ∫ u : ℝ in (-1 : ℝ)..1, ε / ((ε * u) ^ 2 + ε ^ 2) =
          ε⁻¹ * ∫ u : ℝ in (-1 : ℝ)..1, (1 + u ^ 2)⁻¹ := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun u _ ↦ ?_
        have : (ε * u) ^ 2 + ε ^ 2 = ε ^ 2 * (1 + u ^ 2) := by ring
        rw [this]; field_simp [hε.ne']
      rw [hcomp] at hsc
      exact mul_left_cancel₀ (inv_ne_zero hε.ne') hsc
    rw [hsubst, integral_inv_one_add_sq, Real.arctan_one, Real.arctan_neg, Real.arctan_one]
    ring
  have hhoriz : (∫ x : ℝ in (-ε)..ε, ((x : ℂ) + (-(ε : ℂ)) * I)⁻¹) -
      (∫ x : ℝ in (-ε)..ε, ((x : ℂ) + (ε : ℂ) * I)⁻¹) = (π : ℂ) * I := by
    rw [← intervalIntegral.integral_sub hi_bot hi_top]
    simp_rw [h1]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, hreal]
    push_cast; ring
  have hvert : I * (∫ y : ℝ in (-ε)..ε, ((ε : ℂ) + (y : ℂ) * I)⁻¹) -
      I * (∫ y : ℝ in (-ε)..ε, ((-(ε : ℂ)) + (y : ℂ) * I)⁻¹) = (π : ℂ) * I := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hi_right.const_mul I) (hi_left.const_mul I)]
    simp_rw [h2]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, hreal]
    push_cast; ring
  rw [add_sub_assoc, hhoriz, hvert]; ring

/-- Boundary integral of `G` around a closed rectangle `[a, b] × [c, d]`. -/
private def rectBoundaryInt (G : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  (∫ x : ℝ in a..b, G ((x : ℂ) + (c : ℂ) * I)) - (∫ x : ℝ in a..b, G ((x : ℂ) + (d : ℂ) * I)) +
    I * (∫ y : ℝ in c..d, G ((b : ℂ) + (y : ℂ) * I)) -
    I * (∫ y : ℝ in c..d, G ((a : ℂ) + (y : ℂ) * I))

/-- If `G` is holomorphic on `[a, b] × [c, d]` except at an interior point `w₀`, then the
boundary integral around `[a, b] × [c, d]` equals the boundary integral around any small square
`[w₀.re - ε, w₀.re + ε] × [w₀.im - ε, w₀.im + ε]` contained inside it. -/
private theorem rectBoundaryInt_eq_small_square {G : ℂ → ℂ} {a b c d ε : ℝ} {w₀ : ℂ}
    (hε : 0 < ε) (ha : a < w₀.re - ε) (hb : w₀.re + ε < b)
    (hc : c < w₀.im - ε) (hd : w₀.im + ε < d)
    (hdiff : DifferentiableOn ℂ G ((Icc a b) ×ℂ (Icc c d) \ {w₀})) :
    rectBoundaryInt G a b c d =
      rectBoundaryInt G (w₀.re - ε) (w₀.re + ε) (w₀.im - ε) (w₀.im + ε) := by
  have hzero : ∀ a' b' c' d' : ℝ, a ≤ a' → a' ≤ b' → b' ≤ b → c ≤ c' → c' ≤ d' → d' ≤ d →
      w₀ ∉ (Icc a' b') ×ℂ (Icc c' d') → rectBoundaryInt G a' b' c' d' = 0 := by
    intro a' b' c' d' ha1 hab hb1 hc1 hcd hd1 hnot
    have hsub : (uIcc a' b') ×ℂ (uIcc c' d') ⊆ (Icc a b) ×ℂ (Icc c d) \ {w₀} := by
      intro w hw
      rw [uIcc_of_le hab, uIcc_of_le hcd] at hw
      exact ⟨⟨⟨ha1.trans hw.1.1, hw.1.2.trans hb1⟩, ⟨hc1.trans hw.2.1, hw.2.2.trans hd1⟩⟩,
        fun h0 ↦ hnot ((Set.mem_singleton_iff.mp h0) ▸ hw)⟩
    have hcg := Complex.integral_boundary_rect_eq_zero_of_differentiableOn G
      ((a' : ℂ) + (c' : ℂ) * I) ((b' : ℂ) + (d' : ℂ) * I) (hdiff.mono (by simpa using hsub))
    simpa [rectBoundaryInt, smul_eq_mul] using hcg
  have hL := hzero a (w₀.re - ε) c d le_rfl ha.le (by linarith) le_rfl (by linarith) le_rfl
    (fun h ↦ by linarith [h.1.2])
  have hR := hzero (w₀.re + ε) b c d (by linarith) hb.le le_rfl le_rfl (by linarith) le_rfl
    (fun h ↦ by linarith [h.1.1])
  have hB := hzero (w₀.re - ε) (w₀.re + ε) c (w₀.im - ε) ha.le (by linarith) hb.le
    le_rfl hc.le (by linarith) (fun h ↦ by linarith [h.2.2])
  have hT := hzero (w₀.re - ε) (w₀.re + ε) (w₀.im + ε) d ha.le (by linarith) hb.le
    (by linarith) hd.le le_rfl (fun h ↦ by linarith [h.2.1])
  have hiH : ∀ y x₁ x₂ : ℝ, a ≤ x₁ → x₁ ≤ x₂ → x₂ ≤ b → c ≤ y → y ≤ d → y ≠ w₀.im →
      IntervalIntegrable (fun x : ℝ ↦ G ((x : ℂ) + (y : ℂ) * I)) volume x₁ x₂ := by
    intro y x₁ x₂ hx1 hx12 hx2 hy1 hy2 hyne
    have hcont : ContinuousOn (fun x : ℝ ↦ G ((x : ℂ) + (y : ℂ) * I)) (Icc x₁ x₂) :=
      hdiff.continuousOn.comp
        (Complex.continuous_ofReal.add continuous_const).continuousOn
        (fun x hx ↦ ⟨⟨by simpa using ⟨hx1.trans hx.1, hx.2.trans hx2⟩,
          by simpa using ⟨hy1, hy2⟩⟩, fun h0 ↦
          hyne (by simpa using congrArg Complex.im (Set.mem_singleton_iff.mp h0))⟩)
    exact hcont.intervalIntegrable_of_Icc hx12
  have hiV : ∀ x y₁ y₂ : ℝ, a ≤ x → x ≤ b → c ≤ y₁ → y₁ ≤ y₂ → y₂ ≤ d → x ≠ w₀.re →
      IntervalIntegrable (fun y : ℝ ↦ G ((x : ℂ) + (y : ℂ) * I)) volume y₁ y₂ := by
    intro x y₁ y₂ hx1 hx2 hy1 hy12 hy2 hxne
    have hcont : ContinuousOn (fun y : ℝ ↦ G ((x : ℂ) + (y : ℂ) * I)) (Icc y₁ y₂) :=
      hdiff.continuousOn.comp
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
        (fun y hy ↦ ⟨⟨by simpa using ⟨hx1, hx2⟩,
          by simpa using ⟨hy1.trans hy.1, hy.2.trans hy2⟩⟩, fun h0 ↦
          hxne (by simpa using congrArg Complex.re (Set.mem_singleton_iff.mp h0))⟩)
    exact hcont.intervalIntegrable_of_Icc hy12
  have hbot : ∫ x in a..b, G ((x : ℂ) + (c : ℂ) * I) =
      (∫ x in a..(w₀.re - ε), G ((x : ℂ) + (c : ℂ) * I)) +
      (∫ x in (w₀.re - ε)..(w₀.re + ε), G ((x : ℂ) + (c : ℂ) * I)) +
      (∫ x in (w₀.re + ε)..b, G ((x : ℂ) + (c : ℂ) * I)) := by
    rw [intervalIntegral.integral_add_adjacent_intervals
      (hiH c a (w₀.re - ε) le_rfl ha.le (by linarith) le_rfl (by linarith) (by linarith))
      (hiH c (w₀.re - ε) (w₀.re + ε) ha.le (by linarith) hb.le le_rfl (by linarith) (by linarith)),
      intervalIntegral.integral_add_adjacent_intervals
      (hiH c a (w₀.re + ε) le_rfl (by linarith) hb.le le_rfl (by linarith) (by linarith))
      (hiH c (w₀.re + ε) b (by linarith) hb.le le_rfl le_rfl (by linarith) (by linarith))]
  have htop : ∫ x in a..b, G ((x : ℂ) + (d : ℂ) * I) =
      (∫ x in a..(w₀.re - ε), G ((x : ℂ) + (d : ℂ) * I)) +
      (∫ x in (w₀.re - ε)..(w₀.re + ε), G ((x : ℂ) + (d : ℂ) * I)) +
      (∫ x in (w₀.re + ε)..b, G ((x : ℂ) + (d : ℂ) * I)) := by
    rw [intervalIntegral.integral_add_adjacent_intervals
      (hiH d a (w₀.re - ε) le_rfl ha.le (by linarith) (by linarith) le_rfl (by linarith))
      (hiH d (w₀.re - ε) (w₀.re + ε) ha.le (by linarith) hb.le (by linarith) le_rfl (by linarith)),
      intervalIntegral.integral_add_adjacent_intervals
      (hiH d a (w₀.re + ε) le_rfl (by linarith) hb.le (by linarith) le_rfl (by linarith))
      (hiH d (w₀.re + ε) b (by linarith) hb.le le_rfl (by linarith) le_rfl (by linarith))]
  have hvL : ∫ y in c..d, G (((w₀.re - ε : ℝ) : ℂ) + (y : ℂ) * I) =
      (∫ y in c..(w₀.im - ε), G (((w₀.re - ε : ℝ) : ℂ) + (y : ℂ) * I)) +
      (∫ y in (w₀.im - ε)..(w₀.im + ε), G (((w₀.re - ε : ℝ) : ℂ) + (y : ℂ) * I)) +
      (∫ y in (w₀.im + ε)..d, G (((w₀.re - ε : ℝ) : ℂ) + (y : ℂ) * I)) := by
    rw [intervalIntegral.integral_add_adjacent_intervals
      (hiV (w₀.re - ε) c (w₀.im - ε) ha.le (by linarith) le_rfl hc.le (by linarith) (by linarith))
      (hiV (w₀.re - ε) (w₀.im - ε) (w₀.im + ε) ha.le (by linarith) hc.le (by linarith) hd.le
        (by linarith)),
      intervalIntegral.integral_add_adjacent_intervals
      (hiV (w₀.re - ε) c (w₀.im + ε) ha.le (by linarith) le_rfl (by linarith) hd.le (by linarith))
      (hiV (w₀.re - ε) (w₀.im + ε) d ha.le (by linarith) (by linarith) hd.le le_rfl (by linarith))]
  have hvR : ∫ y in c..d, G (((w₀.re + ε : ℝ) : ℂ) + (y : ℂ) * I) =
      (∫ y in c..(w₀.im - ε), G (((w₀.re + ε : ℝ) : ℂ) + (y : ℂ) * I)) +
      (∫ y in (w₀.im - ε)..(w₀.im + ε), G (((w₀.re + ε : ℝ) : ℂ) + (y : ℂ) * I)) +
      (∫ y in (w₀.im + ε)..d, G (((w₀.re + ε : ℝ) : ℂ) + (y : ℂ) * I)) := by
    rw [intervalIntegral.integral_add_adjacent_intervals
      (hiV (w₀.re + ε) c (w₀.im - ε) (by linarith) hb.le le_rfl hc.le (by linarith) (by linarith))
      (hiV (w₀.re + ε) (w₀.im - ε) (w₀.im + ε) (by linarith) hb.le hc.le (by linarith) hd.le
        (by linarith)),
      intervalIntegral.integral_add_adjacent_intervals
      (hiV (w₀.re + ε) c (w₀.im + ε) (by linarith) hb.le le_rfl (by linarith) hd.le (by linarith))
      (hiV (w₀.re + ε) (w₀.im + ε) d (by linarith) hb.le (by linarith) hd.le le_rfl (by linarith))]
  dsimp only [rectBoundaryInt] at hL hR hB hT ⊢
  linear_combination hL + hR + hB + hT + hbot - htop - I * hvL + I * hvR

/-- Local boundedness of the regular part `G w - ψ (exp w₀) * (w - w₀)⁻¹` near `w₀`. -/
private theorem exists_norm_pole_sub_le {μ : ℝ} {ψ : ℂ → ℂ} {w₀ : ℂ}
    (hμ : μ ≤ π) (hdiff : DifferentiableOn ℂ ψ (openSector μ))
    (hw₀ : Complex.exp w₀ ∈ openSector μ) :
    ∃ δ > 0, ∃ M ≥ 0, ∀ w : ℂ, 0 < ‖w - w₀‖ → ‖w - w₀‖ < δ →
      ‖Complex.exp w * ψ (Complex.exp w) * (Complex.exp w - Complex.exp w₀)⁻¹ -
        ψ (Complex.exp w₀) * (w - w₀)⁻¹‖ ≤ M := by
  set z := Complex.exp w₀
  have hz_ne : z ≠ 0 := Complex.exp_ne_zero w₀
  have hda_f : DifferentiableAt ℂ (fun w ↦ Complex.exp w * ψ (Complex.exp w)) w₀ :=
    Complex.differentiable_exp.differentiableAt.mul
      ((hdiff.differentiableAt ((isOpen_openSector hμ).mem_nhds hw₀)).comp w₀
        Complex.differentiable_exp.differentiableAt)
  obtain ⟨M₁, hM₁_ev⟩ := hda_f.isBigO_sub.bound
  have hM₂_ev : ∀ᶠ w in 𝓝 w₀,
      ‖Complex.exp w - z - z * (w - w₀)‖ ≤ (‖z‖ / 2) * ‖w - w₀‖ := by
    have := (Complex.hasDerivAt_exp w₀).isLittleO.bound (half_pos (norm_pos_iff.mpr hz_ne))
    filter_upwards [this] with w hw
    simpa [z, smul_eq_mul, mul_comm] using hw
  have hquad_exp : ∀ w : ℂ, ‖w - w₀‖ ≤ 1 →
      ‖Complex.exp w - z - z * (w - w₀)‖ ≤ ‖z‖ * Real.exp 1 * ‖w - w₀‖ ^ 2 := fun w hw ↦ by
    have hfactor : Complex.exp w - z - z * (w - w₀) =
        z * (Complex.exp (w - w₀) - 1 - (w - w₀)) := by
      simp only [z, mul_sub, mul_one, ← Complex.exp_add, add_sub_cancel]
    rw [hfactor, norm_mul]
    have h1 := Complex.norm_exp_sub_sum_le_norm_mul_exp (w - w₀) 2
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one] at h1
    have htail : ‖Complex.exp (w - w₀) - 1 - (w - w₀)‖ ≤ Real.exp 1 * ‖w - w₀‖ ^ 2 := by
      calc ‖Complex.exp (w - w₀) - 1 - (w - w₀)‖
          = ‖Complex.exp (w - w₀) - (1 + (w - w₀))‖ := by rw [sub_add_eq_sub_sub]
        _ ≤ ‖w - w₀‖ ^ 2 * Real.exp ‖w - w₀‖ := h1
        _ ≤ ‖w - w₀‖ ^ 2 * Real.exp 1 := mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr hw) (sq_nonneg _)
        _ = Real.exp 1 * ‖w - w₀‖ ^ 2 := by ring
    calc ‖z‖ * ‖Complex.exp (w - w₀) - 1 - (w - w₀)‖
        ≤ ‖z‖ * (Real.exp 1 * ‖w - w₀‖ ^ 2) := mul_le_mul_of_nonneg_left htail (norm_nonneg z)
      _ = ‖z‖ * Real.exp 1 * ‖w - w₀‖ ^ 2 := by ring
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.eventually_nhds_iff.mp (hM₁_ev.and hM₂_ev)
  refine ⟨min δ₁ 1, lt_min hδ₁ zero_lt_one,
    (2 / ‖z‖) * (max M₁ 0 + ‖ψ z‖ * ‖z‖ * Real.exp 1), by positivity, fun w hw0 hwδ ↦ ?_⟩
  have hdist : dist w w₀ < δ₁ := by simpa [dist_eq_norm] using hwδ.trans_le (min_le_left _ _)
  have ⟨hf_bd, hexp_bd⟩ := hball hdist
  have hlow_exp : (‖z‖ / 2) * ‖w - w₀‖ ≤ ‖Complex.exp w - z‖ := by
    have htri : ‖z * (w - w₀)‖ - ‖Complex.exp w - z - z * (w - w₀)‖ ≤ ‖Complex.exp w - z‖ := by
      have h1 := norm_sub_norm_le (z * (w - w₀)) (-(Complex.exp w - z - z * (w - w₀)))
      have heq : z * (w - w₀) - -(Complex.exp w - z - z * (w - w₀)) = Complex.exp w - z := by ring
      rw [heq, norm_neg] at h1
      exact h1
    rw [norm_mul] at htri; linarith
  have hexp_ne : Complex.exp w - z ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hlow_exp
    linarith [mul_pos (half_pos (norm_pos_iff.mpr hz_ne)) hw0]
  have hw_ne : w - w₀ ≠ 0 := norm_pos_iff.mp hw0
  have hH_eq : Complex.exp w * ψ (Complex.exp w) * (Complex.exp w - z)⁻¹ - ψ z * (w - w₀)⁻¹ =
      ((Complex.exp w * ψ (Complex.exp w) - z * ψ z) * (w - w₀) -
        ψ z * (Complex.exp w - z - z * (w - w₀))) / ((Complex.exp w - z) * (w - w₀)) := by
    field_simp [hexp_ne, hw_ne]; ring
  rw [hH_eq, norm_div, norm_mul]
  have hf_bd' : ‖Complex.exp w * ψ (Complex.exp w) - z * ψ z‖ ≤ max M₁ 0 * ‖w - w₀‖ :=
    hf_bd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hnum : ‖(Complex.exp w * ψ (Complex.exp w) - z * ψ z) * (w - w₀) -
      ψ z * (Complex.exp w - z - z * (w - w₀))‖ ≤
      (max M₁ 0 + ‖ψ z‖ * ‖z‖ * Real.exp 1) * ‖w - w₀‖ ^ 2 := by
    calc ‖(Complex.exp w * ψ (Complex.exp w) - z * ψ z) * (w - w₀) -
            ψ z * (Complex.exp w - z - z * (w - w₀))‖
        ≤ ‖Complex.exp w * ψ (Complex.exp w) - z * ψ z‖ * ‖w - w₀‖ +
          ‖ψ z‖ * ‖Complex.exp w - z - z * (w - w₀)‖ := by
            simpa only [norm_mul] using
              norm_sub_le ((Complex.exp w * ψ (Complex.exp w) - z * ψ z) * (w - w₀))
                (ψ z * (Complex.exp w - z - z * (w - w₀)))
      _ ≤ (max M₁ 0 * ‖w - w₀‖) * ‖w - w₀‖ +
          ‖ψ z‖ * (‖z‖ * Real.exp 1 * ‖w - w₀‖ ^ 2) := add_le_add
            (mul_le_mul_of_nonneg_right hf_bd' (norm_nonneg _))
            (mul_le_mul_of_nonneg_left (hquad_exp w (hwδ.trans_le (min_le_right _ _)).le)
              (norm_nonneg _))
      _ = (max M₁ 0 + ‖ψ z‖ * ‖z‖ * Real.exp 1) * ‖w - w₀‖ ^ 2 := by ring
  have hden : (‖z‖ / 2) * ‖w - w₀‖ ^ 2 ≤ ‖Complex.exp w - z‖ * ‖w - w₀‖ := by
    calc (‖z‖ / 2) * ‖w - w₀‖ ^ 2 = ((‖z‖ / 2) * ‖w - w₀‖) * ‖w - w₀‖ := by ring
      _ ≤ ‖Complex.exp w - z‖ * ‖w - w₀‖ := mul_le_mul_of_nonneg_right hlow_exp (norm_nonneg _)
  calc ‖(Complex.exp w * ψ (Complex.exp w) - z * ψ z) * (w - w₀) -
          ψ z * (Complex.exp w - z - z * (w - w₀))‖ / (‖Complex.exp w - z‖ * ‖w - w₀‖)
      ≤ ((max M₁ 0 + ‖ψ z‖ * ‖z‖ * Real.exp 1) * ‖w - w₀‖ ^ 2) / ((‖z‖ / 2) * ‖w - w₀‖ ^ 2) :=
        div_le_div₀ (by positivity) hnum (mul_pos (half_pos (norm_pos_iff.mpr hz_ne))
          (sq_pos_of_pos hw0)) hden
    _ = (2 / ‖z‖) * (max M₁ 0 + ‖ψ z‖ * ‖z‖ * Real.exp 1) := by
        field_simp [norm_ne_zero_iff.mpr hz_ne, hw0.ne']

/-- **Cauchy's integral formula on a sector.** For `ψ ∈ Ψ(S⁰_μ)` and `z ∈ openSector θ`
(`0 < θ < μ ≤ π`), `sectorCauchyIntegral θ ψ z = ψ z`. -/
theorem sectorCauchyIntegral_eq_of_mem {θ μ : ℝ} {ψ : ℂ → ℂ} {z : ℂ}
    (hθμ : θ < μ) (hμ : μ ≤ π) (hψ : IsSectorDecay μ ψ) (hz : z ∈ openSector θ) :
    sectorCauchyIntegral θ ψ z = ψ z := by
  obtain ⟨hdiff, C, hC, s, hs, hbd⟩ := hψ
  have hz' := mem_openSector.mp hz
  let u₀ : ℝ := Real.log ‖z‖
  let φ₀ : ℝ := z.arg
  let w₀ : ℂ := (u₀ : ℂ) + (φ₀ : ℂ) * I
  have hw₀_re : w₀.re = u₀ := by simp [w₀]
  have hw₀_im : w₀.im = φ₀ := by simp [w₀]
  have hw₀_exp : Complex.exp w₀ = z := by
    simp only [w₀, u₀, φ₀, Complex.exp_add, ← Complex.ofReal_exp,
      Real.exp_log (norm_pos_iff.mpr hz'.1), Complex.exp_mul_I]
    exact Complex.norm_mul_cos_add_sin_mul_I z
  have hφ₀_lt : |φ₀| < θ := hz'.2
  have hθ0 : 0 < θ := (abs_nonneg φ₀).trans_lt hφ₀_lt
  let G : ℂ → ℂ := fun w ↦ Complex.exp w * ψ (Complex.exp w) * (Complex.exp w - z)⁻¹
  let H : ℂ → ℂ := fun w ↦ G w - ψ z * (w - w₀)⁻¹
  have huniq : ∀ w : ℂ, -θ ≤ w.im → w.im ≤ θ → Complex.exp w = z → w = w₀ := fun w h1 h2 heq ↦ by
    have hre : w.re = u₀ := by
      have hn := congrArg norm heq; rw [Complex.norm_exp] at hn
      exact Real.exp_eq_exp.mp (hn.trans (Real.exp_log (norm_pos_iff.mpr hz'.1)).symm)
    have him : w.im = φ₀ := by
      have ha := congrArg Complex.arg heq
      have harg_w : (Complex.exp w).arg = w.im := by
        conv_lhs => rw [← Complex.re_add_im w]
        exact arg_exp_add_mul_I (by linarith) (by linarith)
      rwa [harg_w] at ha
    exact Complex.ext (by rwa [hw₀_re]) (by rwa [hw₀_im])
  have hG_diff_on : ∀ R : ℝ,
      DifferentiableOn ℂ G ((Icc (-R) R) ×ℂ (Icc (-θ) θ) \ {w₀}) := fun R ↦ by
    have hmem : ∀ w ∈ (Icc (-R) R) ×ℂ (Icc (-θ) θ) \ {w₀}, Complex.exp w ∈ openSector μ :=
      fun w hw ↦ by
        rw [← Complex.re_add_im w]
        exact exp_mem_openSector ((abs_le.mpr hw.1.2).trans_lt hθμ) hμ
    have hne : ∀ w ∈ (Icc (-R) R) ×ℂ (Icc (-θ) θ) \ {w₀}, Complex.exp w - z ≠ 0 :=
      fun w hw h0 ↦ hw.2 (Set.mem_singleton_iff.mpr (huniq w hw.1.2.1 hw.1.2.2 (sub_eq_zero.mp h0)))
    exact (Complex.differentiable_exp.differentiableOn.mul
      (hdiff.comp Complex.differentiable_exp.differentiableOn hmem)).mul
      ((Complex.differentiable_exp.differentiableOn.sub (differentiableOn_const z)).inv hne)
  obtain ⟨δ, hδ, M, hM, hH_le⟩ := exists_norm_pole_sub_le hμ hdiff
    (hw₀_exp.symm ▸ openSector_mono hθμ.le hz)
  -- Step 1: For every `R > |u₀| + 1`, `rectBoundaryInt G (-R) R (-θ) θ = 2πi * ψ z`.
  have hrect_val : ∀ R : ℝ, |u₀| + 1 < R →
      rectBoundaryInt G (-R) R (-θ) θ = (2 * π : ℂ) * I * ψ z := by
    intro R hR
    have hbound_ε : ∀ ε : ℝ, 0 < ε → ε < min (min (θ - |φ₀|) 1) (δ / 2) →
        ‖rectBoundaryInt G (-R) R (-θ) θ - (2 * π : ℂ) * I * ψ z‖ ≤ 8 * M * ε := by
      intro ε hε hε_lt
      have hε1 : ε < θ - |φ₀| := hε_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      have hε2 : ε < 1 := hε_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      have hε3 : ε < δ / 2 := hε_lt.trans_le (min_le_right _ _)
      have ha : -R < w₀.re - ε := by
        rw [hw₀_re]; linarith [(abs_le.mp (by linarith : |u₀| ≤ R - 1)).1]
      have hb : w₀.re + ε < R := by
        rw [hw₀_re]; linarith [(abs_le.mp (by linarith : |u₀| ≤ R - 1)).2]
      have hc : -θ < w₀.im - ε := by
        rw [hw₀_im]; linarith [(abs_lt.mp hφ₀_lt).1, abs_le.mp (le_refl |φ₀|)]
      have hd : w₀.im + ε < θ := by
        rw [hw₀_im]; linarith [(abs_lt.mp hφ₀_lt).2, abs_le.mp (le_refl |φ₀|)]
      rw [rectBoundaryInt_eq_small_square hε ha hb hc hd (hG_diff_on R)]
      -- Compute the pole part `rectBoundaryInt (fun w ↦ ψ z * (w - w₀)⁻¹) = 2πi * ψ z`.
      have hsq_inv : rectBoundaryInt (fun w ↦ ψ z * (w - w₀)⁻¹)
          (w₀.re - ε) (w₀.re + ε) (w₀.im - ε) (w₀.im + ε) = (2 * π : ℂ) * I * ψ z := by
        dsimp only [rectBoundaryInt]
        have hshift_x : ∀ y : ℝ,
            ∫ x in (w₀.re - ε)..(w₀.re + ε), ψ z * (((x : ℂ) + (y : ℂ) * I) - w₀)⁻¹ =
            ψ z * ∫ x in (-ε)..ε, ((x : ℂ) + ((y - w₀.im : ℝ) : ℂ) * I)⁻¹ := fun y ↦ by
          rw [intervalIntegral.integral_const_mul]
          have hcomp := intervalIntegral.integral_comp_add_right
            (f := fun x : ℝ ↦ ((x : ℂ) + ((y - w₀.im : ℝ) : ℂ) * I)⁻¹)
            (a := w₀.re - ε) (b := w₀.re + ε) (-w₀.re)
          have ha' : w₀.re - ε + -w₀.re = -ε := by ring
          have hb' : w₀.re + ε + -w₀.re = ε := by ring
          rw [ha', hb'] at hcomp
          rw [← hcomp]
          congr 1
          exact intervalIntegral.integral_congr fun x _ ↦ by
            congr 1; apply Complex.ext <;> simp [sub_eq_add_neg]
        have hshift_y : ∀ x : ℝ,
            ∫ y in (w₀.im - ε)..(w₀.im + ε), ψ z * (((x : ℂ) + (y : ℂ) * I) - w₀)⁻¹ =
            ψ z * ∫ y in (-ε)..ε, (((x - w₀.re : ℝ) : ℂ) + (y : ℂ) * I)⁻¹ := fun x ↦ by
          rw [intervalIntegral.integral_const_mul]
          have hcomp := intervalIntegral.integral_comp_add_right
            (f := fun y : ℝ ↦ (((x - w₀.re : ℝ) : ℂ) + (y : ℂ) * I)⁻¹)
            (a := w₀.im - ε) (b := w₀.im + ε) (-w₀.im)
          have ha' : w₀.im - ε + -w₀.im = -ε := by ring
          have hb' : w₀.im + ε + -w₀.im = ε := by ring
          rw [ha', hb'] at hcomp
          rw [← hcomp]
          congr 1
          exact intervalIntegral.integral_congr fun y _ ↦ by
            congr 1; apply Complex.ext <;> simp [sub_eq_add_neg]
        rw [hshift_x, hshift_x, hshift_y, hshift_y]
        simp only [sub_sub_cancel_left, add_sub_cancel_left, Complex.ofReal_neg]
        linear_combination ψ z * integral_boundary_square_inv hε
      -- Subtract the pole part from `G` side by side using continuity on the square boundary.
      have hG_split : rectBoundaryInt G (w₀.re - ε) (w₀.re + ε) (w₀.im - ε) (w₀.im + ε) -
          (2 * π : ℂ) * I * ψ z =
          rectBoundaryInt H (w₀.re - ε) (w₀.re + ε) (w₀.im - ε) (w₀.im + ε) := by
        rw [← hsq_inv]
        have hiG_h : ∀ y : ℝ, -θ ≤ y → y ≤ θ → y ≠ w₀.im →
            IntervalIntegrable (fun x : ℝ ↦ G ((x : ℂ) + (y : ℂ) * I)) volume (w₀.re - ε) (w₀.re + ε) := by
          intro y hy1 hy2 hyne
          have hcont : ContinuousOn (fun x : ℝ ↦ G ((x : ℂ) + (y : ℂ) * I))
              (Icc (w₀.re - ε) (w₀.re + ε)) :=
            (hG_diff_on R).continuousOn.comp
              (Complex.continuous_ofReal.add continuous_const).continuousOn
              (fun x hx ↦ ⟨⟨by simpa using ⟨ha.le.trans hx.1, hx.2.trans hb.le⟩,
                by simpa using ⟨hy1, hy2⟩⟩, fun h0 ↦
                hyne (by simpa using congrArg Complex.im (Set.mem_singleton_iff.mp h0))⟩)
          exact hcont.intervalIntegrable_of_Icc (by linarith)
        have hiP_h : ∀ y : ℝ, y ≠ w₀.im →
            IntervalIntegrable (fun x : ℝ ↦ ψ z * (((x : ℂ) + (y : ℂ) * I) - w₀)⁻¹)
              volume (w₀.re - ε) (w₀.re + ε) := fun y hyne ↦
          (continuous_const.mul (((continuous_ofReal.add continuous_const).sub
            continuous_const).inv₀ fun x h0 ↦
              hyne (by rw [hw₀_im]; simpa using congrArg Complex.im (sub_eq_zero.mp h0)))).intervalIntegrable _ _
        have hiG_v : ∀ x : ℝ, -R ≤ x → x ≤ R → x ≠ w₀.re →
            IntervalIntegrable (fun y : ℝ ↦ G ((x : ℂ) + (y : ℂ) * I)) volume (w₀.im - ε) (w₀.im + ε) := by
          intro x hx1 hx2 hxne
          have hcont : ContinuousOn (fun y : ℝ ↦ G ((x : ℂ) + (y : ℂ) * I))
              (Icc (w₀.im - ε) (w₀.im + ε)) :=
            (hG_diff_on R).continuousOn.comp
              (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
              (fun y hy ↦ ⟨⟨by simpa using ⟨hx1, hx2⟩,
                by simpa using ⟨hc.le.trans hy.1, hy.2.trans hd.le⟩⟩, fun h0 ↦
                hxne (by simpa using congrArg Complex.re (Set.mem_singleton_iff.mp h0))⟩)
          exact hcont.intervalIntegrable_of_Icc (by linarith)
        have hiP_v : ∀ x : ℝ, x ≠ w₀.re →
            IntervalIntegrable (fun y : ℝ ↦ ψ z * (((x : ℂ) + (y : ℂ) * I) - w₀)⁻¹)
              volume (w₀.im - ε) (w₀.im + ε) := fun x hxne ↦
          (continuous_const.mul (((continuous_const.add (continuous_ofReal.mul continuous_const)).sub
            continuous_const).inv₀ fun y h0 ↦
              hxne (by rw [hw₀_re]; simpa using congrArg Complex.re (sub_eq_zero.mp h0)))).intervalIntegrable _ _
        dsimp only [rectBoundaryInt, H]
        rw [intervalIntegral.integral_sub (hiG_h (w₀.im - ε) hc.le (by linarith) (by linarith))
              (hiP_h (w₀.im - ε) (by linarith)),
            intervalIntegral.integral_sub (hiG_h (w₀.im + ε) (by linarith) hd.le (by linarith))
              (hiP_h (w₀.im + ε) (by linarith)),
            intervalIntegral.integral_sub (hiG_v (w₀.re + ε) (by linarith) hb.le (by linarith))
              (hiP_v (w₀.re + ε) (by linarith)),
            intervalIntegral.integral_sub (hiG_v (w₀.re - ε) ha.le (by linarith) (by linarith))
              (hiP_v (w₀.re - ε) (by linarith))]
        ring
      rw [hG_split]
      have hnorm_on_sq : ∀ x y : ℝ,
          (x = w₀.re - ε ∨ x = w₀.re + ε ∨ y = w₀.im - ε ∨ y = w₀.im + ε) →
          |x - w₀.re| ≤ ε → |y - w₀.im| ≤ ε → ‖H ((x : ℂ) + (y : ℂ) * I)‖ ≤ M := fun x y hor hx hy ↦ by
        have hge : ε ≤ ‖((x : ℂ) + (y : ℂ) * I) - w₀‖ := by
          rcases hor with rfl | rfl | rfl | rfl
          · calc ε = |(((w₀.re - ε : ℝ) : ℂ) + (y : ℂ) * I - w₀).re| := by simp [abs_of_pos hε]
              _ ≤ ‖(((w₀.re - ε : ℝ) : ℂ) + (y : ℂ) * I) - w₀‖ := Complex.abs_re_le_norm _
          · calc ε = |(((w₀.re + ε : ℝ) : ℂ) + (y : ℂ) * I - w₀).re| := by simp [abs_of_pos hε]
              _ ≤ ‖(((w₀.re + ε : ℝ) : ℂ) + (y : ℂ) * I) - w₀‖ := Complex.abs_re_le_norm _
          · calc ε = |((x : ℂ) + ((w₀.im - ε : ℝ) : ℂ) * I - w₀).im| := by simp [abs_of_pos hε]
              _ ≤ ‖((x : ℂ) + ((w₀.im - ε : ℝ) : ℂ) * I) - w₀‖ := Complex.abs_im_le_norm _
          · calc ε = |((x : ℂ) + ((w₀.im + ε : ℝ) : ℂ) * I - w₀).im| := by simp [abs_of_pos hε]
              _ ≤ ‖((x : ℂ) + ((w₀.im + ε : ℝ) : ℂ) * I) - w₀‖ := Complex.abs_im_le_norm _
        have hlt : ‖((x : ℂ) + (y : ℂ) * I) - w₀‖ < δ := by
          have := Complex.norm_le_abs_re_add_abs_im (((x : ℂ) + (y : ℂ) * I) - w₀)
          simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_self, add_zero, sub_im, add_im, mul_im, zero_add] at this
          linarith
        simpa only [H, G, hw₀_exp] using hH_le _ (hε.trans_le hge) hlt
      dsimp only [rectBoundaryInt]
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := w₀.re - ε) (b := w₀.re + ε)
        (C := M) (f := fun x : ℝ ↦ H ((x : ℂ) + ((w₀.im - ε : ℝ) : ℂ) * I)) fun x hx ↦ by
          rw [uIoc_of_le (by linarith)] at hx
          exact hnorm_on_sq x (w₀.im - ε) (Or.inr (Or.inr (Or.inl rfl)))
            (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩) (by simp [abs_of_pos hε])
      have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := w₀.re - ε) (b := w₀.re + ε)
        (C := M) (f := fun x : ℝ ↦ H ((x : ℂ) + ((w₀.im + ε : ℝ) : ℂ) * I)) fun x hx ↦ by
          rw [uIoc_of_le (by linarith)] at hx
          exact hnorm_on_sq x (w₀.im + ε) (Or.inr (Or.inr (Or.inr rfl)))
            (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩) (by simp [abs_of_pos hε])
      have h3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := w₀.im - ε) (b := w₀.im + ε)
        (C := M) (f := fun y : ℝ ↦ H (((w₀.re + ε : ℝ) : ℂ) + (y : ℂ) * I)) fun y hy ↦ by
          rw [uIoc_of_le (by linarith)] at hy
          exact hnorm_on_sq (w₀.re + ε) y (Or.inr (Or.inl rfl))
            (by simp [abs_of_pos hε]) (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩)
      have h4 := intervalIntegral.norm_integral_le_of_norm_le_const (a := w₀.im - ε) (b := w₀.im + ε)
        (C := M) (f := fun y : ℝ ↦ H (((w₀.re - ε : ℝ) : ℂ) + (y : ℂ) * I)) fun y hy ↦ by
          rw [uIoc_of_le (by linarith)] at hy
          exact hnorm_on_sq (w₀.re - ε) y (Or.inl rfl)
            (by simp [abs_of_pos hε]) (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩)
      have hlen : |(w₀.re + ε) - (w₀.re - ε)| = 2 * ε := by
        rw [show (w₀.re + ε) - (w₀.re - ε) = 2 * ε by ring, abs_of_pos (by linarith)]
      have hlen' : |(w₀.im + ε) - (w₀.im - ε)| = 2 * ε := by
        rw [show (w₀.im + ε) - (w₀.im - ε) = 2 * ε by ring, abs_of_pos (by linarith)]
      rw [hlen] at h1 h2; rw [hlen'] at h3 h4
      have t1 := norm_sub_le
        ((∫ x in (w₀.re - ε)..(w₀.re + ε), H ((x : ℂ) + ((w₀.im - ε : ℝ) : ℂ) * I)) -
          (∫ x in (w₀.re - ε)..(w₀.re + ε), H ((x : ℂ) + ((w₀.im + ε : ℝ) : ℂ) * I)) +
          I * (∫ y in (w₀.im - ε)..(w₀.im + ε), H (((w₀.re + ε : ℝ) : ℂ) + (y : ℂ) * I)))
        (I * (∫ y in (w₀.im - ε)..(w₀.im + ε), H (((w₀.re - ε : ℝ) : ℂ) + (y : ℂ) * I)))
      have t2 := norm_add_le
        ((∫ x in (w₀.re - ε)..(w₀.re + ε), H ((x : ℂ) + ((w₀.im - ε : ℝ) : ℂ) * I)) -
          (∫ x in (w₀.re - ε)..(w₀.re + ε), H ((x : ℂ) + ((w₀.im + ε : ℝ) : ℂ) * I)))
        (I * (∫ y in (w₀.im - ε)..(w₀.im + ε), H (((w₀.re + ε : ℝ) : ℂ) + (y : ℂ) * I)))
      have t3 := norm_sub_le
        (∫ x in (w₀.re - ε)..(w₀.re + ε), H ((x : ℂ) + ((w₀.im - ε : ℝ) : ℂ) * I))
        (∫ x in (w₀.re - ε)..(w₀.re + ε), H ((x : ℂ) + ((w₀.im + ε : ℝ) : ℂ) * I))
      rw [norm_mul, Complex.norm_I, one_mul] at t1 t2
      linarith
    have hnorm0 : ‖rectBoundaryInt G (-R) R (-θ) θ - (2 * π : ℂ) * I * ψ z‖ = 0 := by
      by_contra hne
      have hpos : 0 < ‖rectBoundaryInt G (-R) R (-θ) θ - (2 * π : ℂ) * I * ψ z‖ :=
        lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      let ε₀ := min (min (min (θ - |φ₀|) 1) (δ / 2))
        (‖rectBoundaryInt G (-R) R (-θ) θ - (2 * π : ℂ) * I * ψ z‖ / (8 * (M + 1))) / 2
      have hε₀_pos : 0 < ε₀ := by have : 0 < θ - |φ₀| := sub_pos.mpr hφ₀_lt; positivity
      have hε₀_lt : ε₀ < min (min (θ - |φ₀|) 1) (δ / 2) := by
        have hpos1 : 0 < min (min (θ - |φ₀|) 1) (δ / 2) :=
          lt_min (lt_min (sub_pos.mpr hφ₀_lt) zero_lt_one) (half_pos hδ)
        have hle := min_le_left (min (min (θ - |φ₀|) 1) (δ / 2))
          (‖rectBoundaryInt G (-R) R (-θ) θ - (2 * π : ℂ) * I * ψ z‖ / (8 * (M + 1)))
        dsimp only [ε₀]; linarith
      have hle := hbound_ε ε₀ hε₀_pos hε₀_lt
      have hε₀_le2 : ε₀ ≤ ‖rectBoundaryInt G (-R) R (-θ) θ - (2 * π : ℂ) * I * ψ z‖ /
          (16 * (M + 1)) := by
        have := min_le_right (min (min (θ - |φ₀|) 1) (δ / 2))
          (‖rectBoundaryInt G (-R) R (-θ) θ - (2 * π : ℂ) * I * ψ z‖ / (8 * (M + 1)))
        have hdiv : ‖rectBoundaryInt G (-R) R (-θ) θ - (2 * π : ℂ) * I * ψ z‖ / (8 * (M + 1)) / 2 =
            ‖rectBoundaryInt G (-R) R (-θ) θ - (2 * π : ℂ) * I * ψ z‖ / (16 * (M + 1)) := by
          field_simp; ring
        dsimp only [ε₀]; linarith
      have hlt2 : 8 * M * ε₀ < ‖rectBoundaryInt G (-R) R (-θ) θ - (2 * π : ℂ) * I * ψ z‖ := by
        calc 8 * M * ε₀ ≤ 8 * (M + 1) * ε₀ := by nlinarith
          _ ≤ 8 * (M + 1) * (‖rectBoundaryInt G (-R) R (-θ) θ - (2 * π : ℂ) * I * ψ z‖ /
              (16 * (M + 1))) := by gcongr
          _ = ‖rectBoundaryInt G (-R) R (-θ) θ - (2 * π : ℂ) * I * ψ z‖ / 2 := by
              field_simp; ring
          _ < ‖rectBoundaryInt G (-R) R (-θ) θ - (2 * π : ℂ) * I * ψ z‖ := by linarith
      linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  -- Step 2: Let `R → ∞`; vertical sides vanish exponentially and horizontal sides converge.
  have hdecay_rays : ∀ φ : ℝ, |φ| = θ → Integrable (fun u : ℝ ↦ G ((u : ℂ) + (φ : ℂ) * I)) volume := by
    intro φ hφ
    have hgap0 : 0 < θ - |φ₀| := sub_pos.mpr hφ₀_lt
    have hgapπ : θ - |φ₀| ≤ π := by linarith [abs_nonneg φ₀]
    have hcos_lt : Real.cos (θ - |φ₀|) < 1 := by
      rw [← Real.cos_zero]
      exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hgap0.le, hgapπ⟩ hgap0
    set c := Real.sqrt ((1 - Real.cos (θ - |φ₀|)) / 2)
    have hc : 0 < c := Real.sqrt_pos.mpr (by linarith)
    have hlow : ∀ u : ℝ, c * Real.exp u ≤ ‖Complex.exp ((u : ℂ) + (φ : ℂ) * I) - z‖ := fun u ↦ by
      have hg1 : θ - |φ₀| ≤ |φ - φ₀| := by
        have := abs_sub_abs_le_abs_sub φ φ₀; rw [hφ] at this; exact this
      have hg2 : |φ - φ₀| ≤ 2 * π - (θ - |φ₀|) := by
        have hsum : |φ - φ₀| ≤ |φ| + |φ₀| := by
          simpa [sub_eq_add_neg] using abs_add_le φ (-φ₀)
        linarith
      exact norm_exp_sub_ge_of_angle_gap hz'.1 hgap0 hgapπ hg1 hg2
    have hcont : Continuous (fun u : ℝ ↦ G ((u : ℂ) + (φ : ℂ) * I)) := by
      have hmem : ∀ u : ℝ, Complex.exp ((u : ℂ) + (φ : ℂ) * I) ∈ openSector μ := fun u ↦
        exp_mem_openSector (hφ.symm ▸ hθμ) hμ
      have hne : ∀ u : ℝ, Complex.exp ((u : ℂ) + (φ : ℂ) * I) - z ≠ 0 := fun u h0 ↦ by
        have := hlow u; rw [h0, norm_zero] at this; linarith [mul_pos hc (Real.exp_pos u)]
      exact ((Complex.continuous_exp.comp (continuous_ofReal.add continuous_const)).mul
        (hdiff.continuousOn.comp_continuous
          (Complex.continuous_exp.comp (continuous_ofReal.add continuous_const)) hmem)).mul
        (((Complex.continuous_exp.comp (continuous_ofReal.add continuous_const)).sub
          continuous_const).inv₀ hne)
    refine ((integrable_exp_neg_mul_abs hs).const_mul (C / c)).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun u ↦ ?_)
    have hψu : ‖ψ (Complex.exp ((u : ℂ) + (φ : ℂ) * I))‖ ≤ C * Real.exp (-s * |u|) := by
      have h := hbd _ (exp_mem_openSector (u := u) (hφ.symm ▸ hθμ) hμ)
      rwa [norm_exp_add_mul_I, min_rpow_exp_eq u s hs] at h
    have hquot : Real.exp u / ‖Complex.exp ((u : ℂ) + (φ : ℂ) * I) - z‖ ≤ c⁻¹ := by
      rw [div_le_iff₀ (lt_of_lt_of_le (mul_pos hc (Real.exp_pos u)) (hlow u))]
      calc Real.exp u = c⁻¹ * (c * Real.exp u) := by field_simp [hc.ne']
        _ ≤ c⁻¹ * ‖Complex.exp ((u : ℂ) + (φ : ℂ) * I) - z‖ :=
            mul_le_mul_of_nonneg_left (hlow u) (inv_nonneg.mpr hc.le)
    simp only [G, norm_mul, norm_inv, norm_exp_add_mul_I]
    calc Real.exp u * ‖ψ (Complex.exp ((u : ℂ) + (φ : ℂ) * I))‖ *
            ‖Complex.exp ((u : ℂ) + (φ : ℂ) * I) - z‖⁻¹
        = (Real.exp u / ‖Complex.exp ((u : ℂ) + (φ : ℂ) * I) - z‖) *
            ‖ψ (Complex.exp ((u : ℂ) + (φ : ℂ) * I))‖ := by ring
      _ ≤ c⁻¹ * (C * Real.exp (-s * |u|)) :=
          mul_le_mul hquot hψu (norm_nonneg _) (inv_nonneg.mpr hc.le)
      _ = (C / c) * Real.exp (-s * |u|) := by ring
  have hlim_bot := intervalIntegral_tendsto_integral
    (hdecay_rays (-θ) (by rw [abs_neg, abs_of_pos hθ0])) tendsto_neg_atTop_atBot tendsto_id
  have hlim_top := intervalIntegral_tendsto_integral
    (hdecay_rays θ (abs_of_pos hθ0)) tendsto_neg_atTop_atBot tendsto_id
  have hlim_vert : Tendsto (fun R : ℝ ↦
      I * (∫ y in (-θ)..θ, G ((R : ℂ) + (y : ℂ) * I)) -
      I * (∫ y in (-θ)..θ, G (((-R : ℝ) : ℂ) + (y : ℂ) * I))) atTop (𝓝 0) := by
    have hside_R : ∀ R : ℝ, |u₀| + 1 < R →
        ‖I * (∫ y in (-θ)..θ, G ((R : ℂ) + (y : ℂ) * I)) -
          I * (∫ y in (-θ)..θ, G (((-R : ℝ) : ℂ) + (y : ℂ) * I))‖ ≤
          8 * θ * C * Real.exp (-s * R) := fun R hR ↦ by
      have hpos_R : ∀ y ∈ Icc (-θ) θ, ‖G ((R : ℂ) + (y : ℂ) * I)‖ ≤ 2 * C * Real.exp (-s * R) := by
        intro y hy
        have hψy : ‖ψ (Complex.exp ((R : ℂ) + (y : ℂ) * I))‖ ≤ C * Real.exp (-s * R) := by
          have h := hbd _ (exp_mem_openSector (u := R) ((abs_le.mpr hy).trans_lt hθμ) hμ)
          rwa [norm_exp_add_mul_I, min_rpow_exp_eq R s hs,
            abs_of_pos (by linarith [abs_nonneg u₀])] at h
        have hlow : Real.exp R / 2 ≤ ‖Complex.exp ((R : ℂ) + (y : ℂ) * I) - z‖ := by
          have h2 : ‖z‖ ≤ Real.exp R / 2 := by
            have h1 : Real.exp u₀ = ‖z‖ := Real.exp_log (norm_pos_iff.mpr hz'.1)
            have hexp : Real.exp (u₀ + 1) ≤ Real.exp R :=
              Real.exp_le_exp.mpr (by linarith [le_abs_self u₀])
            rw [Real.exp_add, h1] at hexp
            nlinarith [Real.add_one_le_exp (1 : ℝ), norm_nonneg z]
          have htri := norm_sub_norm_le (Complex.exp ((R : ℂ) + (y : ℂ) * I)) z
          rw [norm_exp_add_mul_I] at htri; linarith
        simp only [G, norm_mul, norm_inv, norm_exp_add_mul_I]
        have hquot : Real.exp R / ‖Complex.exp ((R : ℂ) + (y : ℂ) * I) - z‖ ≤ 2 := by
          rw [div_le_iff₀ (lt_of_lt_of_le (half_pos (Real.exp_pos R)) hlow)]; linarith
        calc Real.exp R * ‖ψ (Complex.exp ((R : ℂ) + (y : ℂ) * I))‖ *
                ‖Complex.exp ((R : ℂ) + (y : ℂ) * I) - z‖⁻¹
            = (Real.exp R / ‖Complex.exp ((R : ℂ) + (y : ℂ) * I) - z‖) *
                ‖ψ (Complex.exp ((R : ℂ) + (y : ℂ) * I))‖ := by ring
          _ ≤ 2 * (C * Real.exp (-s * R)) := mul_le_mul hquot hψy (norm_nonneg _) (by norm_num)
          _ = 2 * C * Real.exp (-s * R) := by ring
      have hneg_R : ∀ y ∈ Icc (-θ) θ, ‖G (((-R : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤ 2 * C * Real.exp (-s * R) := by
        intro y hy
        have hψy : ‖ψ (Complex.exp (((-R : ℝ) : ℂ) + (y : ℂ) * I))‖ ≤ C * Real.exp (-s * R) := by
          have h := hbd _ (exp_mem_openSector (u := -R) ((abs_le.mpr hy).trans_lt hθμ) hμ)
          rwa [norm_exp_add_mul_I, min_rpow_exp_eq (-R) s hs, abs_neg,
            abs_of_pos (by linarith [abs_nonneg u₀])] at h
        have hlow : Real.exp (-R) ≤ ‖Complex.exp (((-R : ℝ) : ℂ) + (y : ℂ) * I) - z‖ := by
          have h2 : Real.exp (-R) ≤ ‖z‖ / 2 := by
            have h1 : Real.exp u₀ = ‖z‖ := Real.exp_log (norm_pos_iff.mpr hz'.1)
            have hexp : Real.exp (-R + 1) ≤ Real.exp u₀ :=
              Real.exp_le_exp.mpr (by linarith [neg_le_abs u₀])
            rw [Real.exp_add, h1] at hexp
            nlinarith [Real.add_one_le_exp (1 : ℝ), Real.exp_pos (-R)]
          have htri := norm_sub_norm_le z (Complex.exp (((-R : ℝ) : ℂ) + (y : ℂ) * I))
          rw [norm_sub_rev, norm_exp_add_mul_I] at htri; linarith
        simp only [G, norm_mul, norm_inv, norm_exp_add_mul_I]
        have hquot : Real.exp (-R) / ‖Complex.exp (((-R : ℝ) : ℂ) + (y : ℂ) * I) - z‖ ≤ 1 := by
          rw [div_le_one (lt_of_lt_of_le (Real.exp_pos (-R)) hlow)]; exact hlow
        calc Real.exp (-R) * ‖ψ (Complex.exp (((-R : ℝ) : ℂ) + (y : ℂ) * I))‖ *
                ‖Complex.exp (((-R : ℝ) : ℂ) + (y : ℂ) * I) - z‖⁻¹
            = (Real.exp (-R) / ‖Complex.exp (((-R : ℝ) : ℂ) + (y : ℂ) * I) - z‖) *
                ‖ψ (Complex.exp (((-R : ℝ) : ℂ) + (y : ℂ) * I))‖ := by ring
          _ ≤ 1 * (C * Real.exp (-s * R)) := mul_le_mul hquot hψy (norm_nonneg _) zero_le_one
          _ ≤ 2 * C * Real.exp (-s * R) := by nlinarith [Real.exp_pos (-s * R)]
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -θ) (b := θ)
        (C := 2 * C * Real.exp (-s * R)) (f := fun y : ℝ ↦ G ((R : ℂ) + (y : ℂ) * I)) fun y hy ↦ by
          rw [uIoc_of_le (by linarith)] at hy; exact hpos_R y ⟨hy.1.le, hy.2⟩
      have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -θ) (b := θ)
        (C := 2 * C * Real.exp (-s * R)) (f := fun y : ℝ ↦ G (((-R : ℝ) : ℂ) + (y : ℂ) * I))
        fun y hy ↦ by rw [uIoc_of_le (by linarith)] at hy; exact hneg_R y ⟨hy.1.le, hy.2⟩
      have hlen : |θ - -θ| = 2 * θ := by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by linarith)]
      rw [hlen] at h1 h2
      calc ‖I * (∫ y in (-θ)..θ, G ((R : ℂ) + (y : ℂ) * I)) -
              I * (∫ y in (-θ)..θ, G (((-R : ℝ) : ℂ) + (y : ℂ) * I))‖
          ≤ ‖I * (∫ y in (-θ)..θ, G ((R : ℂ) + (y : ℂ) * I))‖ +
            ‖I * (∫ y in (-θ)..θ, G (((-R : ℝ) : ℂ) + (y : ℂ) * I))‖ := norm_sub_le _ _
        _ ≤ 8 * θ * C * Real.exp (-s * R) := by
            rw [norm_mul, Complex.norm_I, one_mul, norm_mul, Complex.norm_I, one_mul]; linarith
    have hexp0 : Tendsto (fun R : ℝ ↦ 8 * θ * C * Real.exp (-s * R)) atTop (𝓝 0) := by
      have := Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hs) tendsto_id)
      simpa using this.const_mul (8 * θ * C)
    exact squeeze_zero_norm' (eventually_atTop.mpr ⟨|u₀| + 2, fun R hR ↦ hside_R R (by linarith)⟩)
      hexp0
  have hlim_sum : Tendsto (fun R : ℝ ↦ rectBoundaryInt G (-R) R (-θ) θ) atTop
      (𝓝 ((∫ u : ℝ, G ((u : ℂ) + ((-θ : ℝ) : ℂ) * I)) -
        (∫ u : ℝ, G ((u : ℂ) + (θ : ℂ) * I)))) := by
    have := (hlim_bot.sub hlim_top).add hlim_vert
    simpa [rectBoundaryInt, add_sub_assoc] using this
  have hconst_lim : Tendsto (fun R : ℝ ↦ rectBoundaryInt G (-R) R (-θ) θ) atTop
      (𝓝 ((2 * π : ℂ) * I * ψ z)) :=
    tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨|u₀| + 2, fun R hR ↦ (hrect_val R (by linarith)).symm⟩)
  have htotal : (∫ u : ℝ, G ((u : ℂ) + ((-θ : ℝ) : ℂ) * I)) -
      (∫ u : ℝ, G ((u : ℂ) + (θ : ℂ) * I)) = (2 * π : ℂ) * I * ψ z :=
    tendsto_nhds_unique hlim_sum hconst_lim
  have h2piI : (2 * π : ℂ) * I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  simp only [sectorCauchyIntegral]
  have hbot_eq : (∫ u : ℝ, G ((u : ℂ) - (θ : ℂ) * I)) =
      ∫ u : ℝ, G ((u : ℂ) + ((-θ : ℝ) : ℂ) * I) := by
    congr 1; ext u; congr 1; push_cast; ring
  change ((2 * π : ℂ) * I)⁻¹ * ((∫ u : ℝ, G ((u : ℂ) - (θ : ℂ) * I)) -
    (∫ u : ℝ, G ((u : ℂ) + (θ : ℂ) * I))) = ψ z
  rw [hbot_eq, htotal, inv_mul_cancel_left₀ h2piI]

end TauCeti

end
