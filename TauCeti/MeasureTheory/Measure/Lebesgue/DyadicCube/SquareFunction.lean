/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube.Average
import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube.Filtration
import TauCeti.Probability.Martingale.Convergence.PurelyInfinite
import TauCeti.Probability.Martingale.Convergence.Relative
import TauCeti.Probability.Martingale.Difference.Parseval

/-!
# Orthogonality of the dyadic martingale differences

Let `D_k f = E_k f - E_{k+1} f` be the dyadic differences (`TauCeti.dyadicDifference`) of a function
`f` on `ℝⁿ = ι → ℝ` with values in a real inner product space `E`, where `E_k f` is the average of
`f` over the dyadic cube of side `2 ^ k` containing the point. They are orthogonal in `L²`:

* `MeasureTheory.MemLp.tsum_eLpNorm_dyadicDifference_sq`: in positive dimension and for complete
  `E`, `∑ₖ ‖D_k f‖₂² = ‖f‖₂²` for every `f ∈ L²`;
* `TauCeti.tsum_eLpNorm_dyadicDifference_sq_le`: `∑ₖ ‖D_k f‖₂² ≤ ‖f‖₂²` for every function `f`, in
  every dimension and without completeness.

The averages `E_{-n} f` form a martingale on a cover for the dyadic filtration, so the identity is
Parseval's identity for martingale differences
(`TauCeti.eLpNorm_sq_eq_eLpNorm_sq_add_tsum_eLpNorm_sub_sq`). The averages converge in `L²` to `f`
over small cubes, and to `0` over large cubes, because every nonempty tail event of the dyadic
filtration has infinite measure.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, §3.1 and §3.5.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace TauCeti

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Parseval's identity for dyadic differences.** In positive dimension, the squared `L²` norms of
the dyadic differences `D_k f` of a square integrable function `f` on `ℝⁿ`, with values in a
complete real inner product space, sum to the squared `L²` norm of `f`. -/
theorem _root_.MeasureTheory.MemLp.tsum_eLpNorm_dyadicDifference_sq [Nonempty ι] [CompleteSpace E]
    {f : (ι → ℝ) → E} (hf : MemLp f 2 volume) :
    ∑' k : ℤ, eLpNorm (dyadicDifference k f) 2 volume ^ 2 = eLpNorm f 2 volume ^ 2 := by
  set ℱ := shiftedDyadicFiltration (0 : ι → Fin 3)
  have hℱ : SigmaFiniteFiltration volume ℱ := sigmaFiniteFiltration_shiftedDyadicFiltration 0
  set A : ℤ → (ι → ℝ) → E := fun n ↦ dyadicExpectation (-n) f with hAdef
  have hA (n : ℤ) : A n = fun x ↦
      ⨍ y in shiftedDyadicCube 0 (-n) (shiftedDyadicIndex 0 (-n) x), f y ∂volume := by
    ext x
    simp only [hAdef, dyadicExpectation_def, shiftedDyadicIndex_zero, shiftedDyadicCube_zero]
  -- The averages are relative conditional expectations of `f`, so they form a martingale.
  have hrel (n : ℤ) : IsRelativeCondExp (ℱ.le n) volume f (A n) := by
    rw [hA]
    exact isRelativeCondExp_shiftedDyadicFiltration 0 (hf.locallyIntegrable one_le_two) n
  have hL (n : ℤ) : MemLp (A n) 2 volume := (hrel n).memLp one_le_two hf
  have hmart : MartingaleOnCover A ℱ volume := by
    refine ⟨fun n ↦ ?_, fun i j _ ↦ (hL j).sigmaIntegrable (ℱ.le i) one_le_two, fun i j hij ↦
      (hrel j).isRelativeCondExp_of_le (hrel i) (ℱ.mono hij)
        (hf.sigmaIntegrable (ℱ.le i) one_le_two)⟩
    rw [hA]
    exact stronglyMeasurable_comp_shiftedDyadicIndex 0 n
      fun m ↦ ⨍ y in shiftedDyadicCube 0 (-n) m, f y ∂volume
  -- Over large cubes they tend to `0`, since nonempty tail events have infinite measure.
  have hleft : Tendsto (fun j ↦ eLpNorm (A j - 0) 2 volume) atBot (𝓝 0) := by
    have h := hmart.tendsto_eLpNorm_restrict_atBot_zero (S := univ) (fun s hs ↦ ?_)
      ENNReal.one_lt_two ENNReal.ofNat_ne_top (hL 0)
    · simpa only [Measure.restrict_univ, sub_zero] using h
    · rw [Measure.restrict_univ]
      rcases s.eq_empty_or_nonempty with rfl | hne
      · exact .inl measure_empty
      · exact .inr (measure_eq_top_of_measurableSet_iInf_shiftedDyadicFiltration volume hs hne)
  -- Over small cubes they tend to `f`, since the cubes generate the Borel σ-algebra.
  have hright : Tendsto (fun j ↦ eLpNorm (A j - f) 2 volume) atTop (𝓝 0) := by
    refine hf.tendsto_eLpNorm_of_isRelativeCondExp_int (k := 0) one_le_two ENNReal.ofNat_ne_top
      (fun j _ ↦ hrel j) (((hf.sigmaIntegrable (ℱ.le 0) one_le_two).mono_measurableSpace
        (le_iSup ℱ 0)).isRelativeCondExp_self ?_)
    rw [iSup_shiftedDyadicFiltration]
    exact hf.aestronglyMeasurable
  have h := eLpNorm_sq_eq_eLpNorm_sq_add_tsum_eLpNorm_sub_sq ℝ
    (fun j ↦ hmart.isRelativeCondExp (by omega : j - 1 ≤ j)) hL hleft hright
  rw [eLpNorm_zero, zero_pow two_ne_zero, zero_add] at h
  rw [h, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun j ↦ ?_
  have hD : A j - A (j - 1) = dyadicDifference (-j) f := by
    ext x
    rw [Pi.sub_apply, dyadicDifference_def, neg_add_eq_sub, ← neg_sub j 1]
  rw [hD, Equiv.neg_apply]

/-- **Orthogonality of dyadic differences.** For every function `f` on `ℝⁿ` with values in a real
inner product space, complete or not, the squared `L²` norms of the dyadic differences `D_k f` sum
to at most the squared `L²` norm of `f`. The dimension may be `0`. If `f` is not almost everywhere
strongly measurable, the right side is `∞`. -/
theorem tsum_eLpNorm_dyadicDifference_sq_le (f : (ι → ℝ) → E) :
    ∑' k : ℤ, eLpNorm (dyadicDifference k f) 2 volume ^ 2 ≤ eLpNorm f 2 volume ^ 2 := by
  by_cases hf : MemLp f 2 volume
  swap
  · rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero, not_lt, top_le_iff] at hf
    simp [hf]
  by_cases hE : CompleteSpace E
  swap
  · -- Averages in an incomplete space are `0` by definition.
    have h (k : ℤ) : dyadicDifference k f = 0 := by
      ext x
      simp [dyadicDifference_def, dyadicExpectation_def, setAverage_eq,
        integral_of_not_completeSpace hE]
    simp [h]
  rcases isEmpty_or_nonempty ι with hι | hι
  · -- In dimension `0` the only dyadic cube is the whole space.
    have h (k : ℤ) : dyadicDifference k f = 0 := by
      ext x
      simp [dyadicDifference_def, dyadicExpectation_def]
    simp [h]
  · exact hf.tsum_eLpNorm_dyadicDifference_sq.le

end TauCeti
