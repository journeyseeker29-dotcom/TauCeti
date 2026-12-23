/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Semicontinuity.Defs
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.MeasureTheory.Measure.InterBall

/-!
# Joint semicontinuity of the measure of a ball

For every measure `μ` on an extended pseudometric space, the measure `μ (eball x r)` of an open
ball is a lower semicontinuous function of the pair `(x, r)` of its centre and its radius. When
open sets are measurable, it is therefore a measurable function of the pair. The same holds for
the balls `ball x r` with real radius of a pseudometric space. No finiteness of `μ` and no
separability of the space is assumed.

Lower semicontinuity in the centre alone, at a fixed radius, is
`MeasureTheory.Measure.lowerSemicontinuous_measure_eball`.

## Main results

* `MeasureTheory.Measure.lowerSemicontinuous_measure_eball_prod`: `(x, r) ↦ μ (eball x r)` is lower
  semicontinuous on `X × ℝ≥0∞`.
* `MeasureTheory.Measure.measurable_measure_eball_prod`: `(x, r) ↦ μ (eball x r)` is measurable.
* `MeasureTheory.Measure.lowerSemicontinuous_measure_ball`: `(x, r) ↦ μ (ball x r)` is lower
  semicontinuous on `X × ℝ`.
* `MeasureTheory.Measure.measurable_measure_ball`: `(x, r) ↦ μ (ball x r)` is measurable.
-/

public section

namespace MeasureTheory.Measure

open Metric Filter
open scoped ENNReal Topology

section PseudoEMetricSpace

variable {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]

/-- For every measure on an extended pseudometric space, the measure of the open ball `eball x r`
is a lower semicontinuous function of the pair `(x, r)`. -/
theorem lowerSemicontinuous_measure_eball_prod (μ : Measure X) :
    LowerSemicontinuous fun p : X × ℝ≥0∞ ↦ μ (eball p.1 p.2) := by
  intro p a ha
  beta_reduce at ha ⊢
  -- Some smaller radius `r < p.2` already gives `a < μ (eball p.1 r)`.
  rw [measure_eball_eq_iSup_lt] at ha
  obtain ⟨r, hr⟩ := lt_iSup_iff.1 ha
  obtain ⟨hr, har⟩ := lt_iSup_iff.1 hr
  -- This persists for centres near `p.1`, and radii near `p.2` still exceed `r`.
  filter_upwards [(continuous_fst.tendsto p).eventually
      (lowerSemicontinuous_measure_eball μ r p.1 a har),
    (continuous_snd.tendsto p).eventually (lt_mem_nhds hr)] with q hq hrq
  exact lt_of_lt_of_le hq (measure_mono (eball_subset_eball (le_of_lt hrq)))

/-- For every measure on an extended pseudometric space whose open sets are measurable, the measure
of the open ball `eball x r` is a measurable function of the pair `(x, r)`. -/
theorem measurable_measure_eball_prod [OpensMeasurableSpace X] (μ : Measure X) :
    Measurable fun p : X × ℝ≥0∞ ↦ μ (eball p.1 p.2) :=
  (lowerSemicontinuous_measure_eball_prod μ).measurable

end PseudoEMetricSpace

section PseudoMetricSpace

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- For every measure on a pseudometric space, the measure of the open ball `ball x r` is a lower
semicontinuous function of the pair `(x, r)`, where `r` ranges over all real numbers. -/
theorem lowerSemicontinuous_measure_ball (μ : Measure X) :
    LowerSemicontinuous fun p : X × ℝ ↦ μ (ball p.1 p.2) := by
  have hcont : Continuous fun p : X × ℝ ↦ (p.1, ENNReal.ofReal p.2) :=
    continuous_fst.prodMk (ENNReal.continuous_ofReal.comp continuous_snd)
  simpa only [Function.comp_def, eball_ofReal] using
    (lowerSemicontinuous_measure_eball_prod μ).comp hcont

/-- For every measure on a pseudometric space whose open sets are measurable, the measure of the
open ball `ball x r` is a measurable function of the pair `(x, r)`, where `r` ranges over all real
numbers. -/
theorem measurable_measure_ball [OpensMeasurableSpace X] (μ : Measure X) :
    Measurable fun p : X × ℝ ↦ μ (ball p.1 p.2) :=
  (lowerSemicontinuous_measure_ball μ).measurable

end PseudoMetricSpace

end MeasureTheory.Measure
