/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.CalderonZygmund.CauchyKernel
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Calculus.Deriv.Linear
public import Mathlib.Analysis.Complex.RealDeriv

/-! # Use test -/

public section

open MeasureTheory Filter Set Topology TauCeti

/-- The principal value exists at almost every point of a Lipschitz graph. -/
theorem useTest_ae {h : ℝ → ℝ} {K : NNReal} (hh : LipschitzWith K h) (a b : ℝ) :
    ∀ᵐ x, x ∈ Ioo a b → ∃ l, Tendsto (fun ε : ℝ ↦
      (∫ y in a..(x - ε), cauchyCurveKernel (fun t ↦ (t : ℂ) + Complex.I * h t) x y *
        deriv (fun t : ℝ ↦ (t : ℂ) + Complex.I * h t) y) +
      ∫ y in (x + ε)..b, cauchyCurveKernel (fun t ↦ (t : ℂ) + Complex.I * h t) x y *
        deriv (fun t : ℝ ↦ (t : ℂ) + Complex.I * h t) y) (𝓝[>] 0) (𝓝 l) := by
  filter_upwards [hh.ae_differentiableAt] with x hd hx
  have hz := (Complex.ofRealCLM.lipschitzWith.add
    ((Complex.I • Complex.ofRealCLM).lipschitzWith.comp hh)).lipschitzOnWith (s := uIcc a b)
  refine ⟨_, tendsto_integral_cauchyCurveKernel_mul_deriv_of_hasDerivAt hx.1 hx.2
    hz.absolutelyContinuousOnInterval
    (fun y hy ↦ Complex.mem_slitPlane_iff.2 (Or.inl (by simpa using hy.2)))
    (fun y hy ↦ Complex.mem_slitPlane_iff.2 (Or.inl (by simpa using hy.1)))
    (Complex.ofRealCLM.hasDerivAt.add (hd.hasDerivAt.ofReal_comp.const_mul Complex.I))
    (Complex.mem_slitPlane_iff.2 (Or.inl (by simp)))⟩
