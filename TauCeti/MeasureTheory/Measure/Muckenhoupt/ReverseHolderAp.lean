/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Doubling
public import TauCeti.MeasureTheory.Measure.Muckenhoupt.Basic

/-! STAND-IN: the reverse Hölder inequality for `A_p` weights, written in another folder. -/

public section

namespace MeasureTheory.Measure

open Metric TauCeti
open scoped ENNReal NNReal

universe u

set_option warn.sorry false in
theorem exists_reverseHolder (D : ℝ≥0) {p : ℝ} (hp : 1 < p) (K : ℝ≥0) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ≥0, ∀ {X : Type u} [PseudoMetricSpace X] [MeasurableSpace X]
      [BorelSpace X] {μ : Measure X}, IsDoubling μ D → ∀ {w : X → ℝ≥0∞},
        μ.IsMuckenhouptAp p w → μ.muckenhouptApConst p w ≤ K → ∀ (x : X) (r : ℝ),
          (⨍⁻ z in ball x r, w z ^ (1 + ε) ∂μ) ^ (1 / (1 + ε)) ≤ C * ⨍⁻ z in ball x r, w z ∂μ := by
  sorry

end MeasureTheory.Measure
