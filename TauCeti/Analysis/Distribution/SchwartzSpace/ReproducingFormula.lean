/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.Convolution
public import TauCeti.Analysis.Distribution.SchwartzSpace.Dilation

/-! Foundation stub. -/

public section

open ContinuousLinearMap MeasureTheory Metric Module
open scoped FourierTransform SchwartzMap

namespace SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **A discrete reproducing formula.** For every `r > 0` there are Schwartz functions `Φ`, `ψ`,
`θ` with topological support in `ball 0 r`, `∫ Φ = 1`, `∫ ψ = 0` and `∫ θ = 0`, such that

`Φ_{2 c} ⋆ f - Φ_c ⋆ f = θ_c ⋆ (ψ_c ⋆ f)`, where `g_c x = |c ^ dim E| g (c x)`,

for every `c ≠ 0` and every Schwartz function `f` with values in a complex normed space. -/
theorem exists_convolution_dilate_two_mul_sub_eq {r : ℝ} (hr : 0 < r) :
    ∃ Φ ψ θ : 𝓢(E, ℂ), tsupport Φ ⊆ ball 0 r ∧ tsupport ψ ⊆ ball 0 r ∧ tsupport θ ⊆ ball 0 r ∧
      ∫ x, Φ x = 1 ∧ ∫ x, ψ x = 0 ∧ ∫ x, θ x = 0 ∧ ∀ {c : ℝ} (hc : c ≠ 0) (f : 𝓢(E, F)),
        convolution (lsmul ℂ ℂ)
            (|(2 * c) ^ finrank ℝ E| • Φ.dilate (mul_ne_zero two_ne_zero hc)) f -
          convolution (lsmul ℂ ℂ) (|c ^ finrank ℝ E| • Φ.dilate hc) f =
        convolution (lsmul ℂ ℂ) (|c ^ finrank ℝ E| • θ.dilate hc)
          (convolution (lsmul ℂ ℂ) (|c ^ finrank ℝ E| • ψ.dilate hc) f) := by
  sorry

end SchwartzMap
