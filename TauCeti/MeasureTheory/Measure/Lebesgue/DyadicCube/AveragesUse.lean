/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube.Average
import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube.Differentiation
import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube.Filtration
import TauCeti.MeasureTheory.Function.BoundedMeanOscillation.Dyadic
import TauCeti.MeasureTheory.Function.Lp.HaarBasis.Line.UMD
import TauCeti.Probability.Martingale.Convergence.RadonNikodym
import TauCeti.Probability.Martingale.Convergence.UniformIntegrable
import TauCeti.Probability.Martingale.Transform.Boundedness.Path
import TauCeti.Probability.Martingale.Transform.Maximal.Path
import TauCeti.Probability.Martingale.Transform.OperatorField.FiniteTestDuality
import TauCeti.Probability.Martingale.Transform.OperatorField.IntervalSum
import TauCeti.Probability.Martingale.Transform.OperatorField.LpExtension
import TauCeti.Probability.Martingale.Transform.OperatorField.RestrictScalars

/-!
# Use test
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace TauCeti

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Roadmap 9.1, the case `b = 1` of `f = ∑ₖ D_k^b f`: the partial sums, which telescope to
`E_N f - E_{-N} f`, converge to `f` in `Lᵖ`. -/
theorem useTelescope [Fintype ι] [Nonempty ι] [CompleteSpace E] {p : ℝ≥0∞} {f : (ι → ℝ) → E}
    (hf : MemLp f p volume) (hp : 1 < p) (hp_top : p ≠ ∞) :
    Tendsto (fun N : ℕ ↦ eLpNorm
      (dyadicExpectation (-(N : ℤ)) f - dyadicExpectation (N : ℤ) f - f) p volume)
      atTop (𝓝 0) := by
  have hE (n : ℤ) : dyadicExpectation (-n) f = fun x ↦
      ⨍ y in shiftedDyadicCube 0 (-n) (shiftedDyadicIndex 0 (-n) x), f y ∂volume := by
    ext x
    simp only [dyadicExpectation_def, shiftedDyadicIndex_zero, shiftedDyadicCube_zero]
  have h1 := (hf.tendsto_eLpNorm_setAverage_shiftedDyadicCube_sub hp.le hp_top 0).comp
    tendsto_natCast_atTop_atTop
  have h2 := (hf.tendsto_eLpNorm_setAverage_shiftedDyadicCube_atBot_zero hp hp_top 0).comp
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  simp only [← hE] at h1 h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using h1.add h2) (fun _ ↦ zero_le) fun N ↦ ?_
  have h := eLpNorm_sub_le (μ := volume) (f := dyadicExpectation (-(N : ℤ)) f - f)
    (g := dyadicExpectation (N : ℤ) f) hp.le
  simpa [sub_right_comm] using h

/-- Every Haar measure and every shift. -/
example [Finite ι] [Nonempty ι] {μ : Measure (ι → ℝ)} [μ.IsAddHaarMeasure] {f : (ι → ℝ) → E}
    (hf : MemLp f 2 μ) (a : ι → Fin 3) :
    Tendsto (fun n : ℤ ↦ eLpNorm (fun x ↦
      ⨍ y in shiftedDyadicCube a (-n) (shiftedDyadicIndex a (-n) x), f y ∂μ) 2 μ) atBot (𝓝 0) :=
  hf.tendsto_eLpNorm_setAverage_shiftedDyadicCube_atBot_zero ENNReal.one_lt_two (by simp) a

/-- The tail lemma for Lebesgue measure. -/
example [Fintype ι] [Nonempty ι] {A : Set (ι → ℝ)} (a : ι → Fin 3)
    (hA : MeasurableSet[⨅ n, shiftedDyadicFiltration a n] A) (hne : A.Nonempty) :
    volume A = ∞ :=
  measure_eq_top_of_measurableSet_iInf_shiftedDyadicFiltration hA hne

/-- The martingale statement without completeness. -/
example [Finite ι] {μ : Measure (ι → ℝ)} [IsFiniteMeasureOnCompacts μ] {f : (ι → ℝ) → E}
    (hf : LocallyIntegrable f μ) (a : ι → Fin 3) :
    StronglyAdapted (shiftedDyadicFiltration a) (fun n x ↦
      ⨍ y in shiftedDyadicCube a (-n) (shiftedDyadicIndex a (-n) x), f y ∂μ) :=
  (hf.martingaleOnCover_shiftedDyadicFiltration a).stronglyAdapted

end TauCeti
