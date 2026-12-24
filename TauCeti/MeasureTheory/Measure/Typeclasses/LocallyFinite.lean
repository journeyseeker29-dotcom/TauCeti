/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-!
# A criterion for locally finite measures

A measure on a pseudometric space is locally finite as soon as the closed balls about one point
have finite mass (`MeasureTheory.Measure.isLocallyFiniteMeasure_of_measure_closedBall_lt_top`).
-/

public section

open scoped ENNReal

namespace MeasureTheory

/-- A measure on a pseudometric space is locally finite if all closed balls of positive radius about
one point have finite mass. -/
theorem Measure.isLocallyFiniteMeasure_of_measure_closedBall_lt_top {X : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] (μ : Measure X) {x₀ : X}
    (hfin : ∀ r, 0 < r → μ (Metric.closedBall x₀ r) < ∞) : IsLocallyFiniteMeasure μ :=
  ⟨fun x ↦ ⟨Metric.closedBall x₀ (dist x x₀ + 1),
    Metric.closedBall_mem_nhds_of_mem (Metric.mem_ball.2 (lt_add_one _)), hfin _ (by positivity)⟩⟩

end MeasureTheory
