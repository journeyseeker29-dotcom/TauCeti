/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.L2Multiplier.Basic

/-!
# The `L²` norm of a convolution with a Schwartz kernel

* `SchwartzMap.eLpNorm_convolution_eq_eNorm_fourierMultiplierCLM_toLp`: for a Schwartz function `k`
  and `f ∈ L²` with values in a complex Hilbert space, the `L²` norm of `k ⋆ f` is that of the `L²`
  Fourier multiplier with symbol `𝓕 k` applied to `f`.
-/

public section

open ContinuousLinearMap MeasureTheory
open scoped Convolution ENNReal FourierTransform SchwartzMap

namespace SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

/-- For a Schwartz function `k` and `f ∈ L²` with values in a complex Hilbert space, the `L²` norm
of `k ⋆ f` is that of the `L²` Fourier multiplier with symbol `𝓕 k` applied to `f`. -/
theorem eLpNorm_convolution_eq_eNorm_fourierMultiplierCLM_toLp (k : 𝓢(E, ℂ)) {f : E → F}
    (hf : MemLp f 2) : eLpNorm (k ⋆[lsmul ℂ ℂ, volume] f) 2 volume =
      ‖Lp.fourierMultiplierCLM F ((𝓕 k).toLp ∞) (hf.toLp f)‖ₑ := by
  have h := (𝓕 k).coeFn_fourierMultiplierCLM_toLp_eq_convolution (hf.toLp f)
  rw [← fourierInv_coe, FourierTransform.fourierInv_fourier_eq,
    convolution_congr _ .rfl hf.coeFn_toLp] at h
  rw [Lp.eNorm_def, eLpNorm_congr_ae h]

end SchwartzMap
