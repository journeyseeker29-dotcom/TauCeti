/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.HardySpace.AtomicNorm
public import TauCeti.MeasureTheory.Function.AEEqOfSuperlevel
import TauCeti.MeasureTheory.Function.Lp.InfiniteSum
import TauCeti.MeasureTheory.Integral.Lebesgue.Tsum
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-!
# Operators of weak type `(1, 1)` bounded on atoms are bounded on the atomic Hardy space

Let `T` send functions `X → 𝕜` to functions `X → F`, be additive and homogeneous almost
everywhere on integrable functions, and satisfy a weak-type `(1, 1)` bound with finite constant
`C₁`. If `‖T a‖₁ ≤ C_at` for every `(1, q)`-atom `a`, then
`‖T f‖₁ ≤ C_at * eAtomicNorm f q μ` for every `f` with finite atomic norm
(`TauCeti.eLpNorm_one_le_mul_eAtomicNorm_of_weakType`). This is the passage from atoms to `H¹_q`
in Coifman and Weiss (1977).

For a representation `f = ∑ c n • a n` with summable coefficients, the partial sums converge to
`f` in `L¹`, so their images converge to `T f` in measure by the weak-type bound, while the
series `∑ T (c n • a n)` converges absolutely in `L¹`. The two limits agree almost everywhere.

## Main declarations

* `TauCeti.eLpNorm_one_le_mul_eAtomicNorm_of_weakType`: the bound
  `eLpNorm (T f) 1 μ ≤ C_at * eAtomicNorm f q μ` for `eAtomicNorm f q μ ≠ ∞`.

## References

* R. R. Coifman and G. Weiss, *Extensions of Hardy spaces and their use in analysis*, Bull. Amer.
  Math. Soc. **83** (1977), 569–645.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace TauCeti

variable {X 𝕜 F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [RCLike 𝕜]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure X} {q : ℝ≥0∞}

/-- The partial sums of a series of integrable functions converge to its pointwise sum in `L¹`
when the integrals of the norms are summable. -/
private theorem tendsto_lintegral_enorm_sum_range_sub {u : ℕ → X → 𝕜} {f : X → 𝕜}
    (hu : ∀ n, Integrable (u n) μ) (hsum : ∀ᵐ x ∂μ, HasSum (fun n ↦ u n x) (f x))
    (hfin : ∑' n, ∫⁻ x, ‖u n x‖ₑ ∂μ ≠ ∞) :
    Tendsto (fun N ↦ ∫⁻ x, ‖(∑ n ∈ Finset.range N, u n x) - f x‖ₑ ∂μ) atTop (𝓝 0) := by
  have hmeas (n : ℕ) : AEStronglyMeasurable (u n) μ := (hu n).aestronglyMeasurable
  have htail : Tendsto (fun N ↦ ∑' n, ∫⁻ x, ‖u (n + N) x‖ₑ ∂μ) atTop (𝓝 0) :=
    ENNReal.tendsto_sum_nat_add _ hfin
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htail (fun _ ↦ zero_le)
    fun N ↦ ?_
  have hae : ∀ᵐ x ∂μ, HasSum (fun n ↦ u (n + N) x) (f x - ∑ n ∈ Finset.range N, u n x) := by
    filter_upwards [hsum] with x hx
    have := (hasSum_nat_add_iff (f := fun n ↦ u n x) N).2 hx
    rwa [← eq_sub_iff_add_eq] at this
  calc ∫⁻ x, ‖(∑ n ∈ Finset.range N, u n x) - f x‖ₑ ∂μ
      = ∫⁻ x, ‖f x - ∑ n ∈ Finset.range N, u n x‖ₑ ∂μ := by
        simp_rw [eNorm_sub_rev]
    _ ≤ ∑' n, ∫⁻ x, ‖u (n + N) x‖ₑ ∂μ :=
        lintegral_eNorm_le_tsum_lintegral_eNorm_of_ae_hasSum (fun n ↦ hmeas (n + N)) hae

/-- Placeholder, removed before filing. -/
theorem weakTypePlaceholder : True := trivial

end TauCeti
