/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Laplace.Datum
public import TauCeti.Analysis.Matrix.Logarithm.WeightedTrace
import Mathlib.Tactic.Abel

/-!
# The logarithmic phase near the identity

The difference of the phases of two matrix logarithms is approximated, up to quadratic error,
by the phase difference at the shifted matrices. For a Laplace datum the latter is its phase
by `TauCeti.DiscreteSeries.IsLaplaceDatum.phase_eq`.

## Main results

* `TauCeti.DiscreteSeries.norm_phaseDiff_log_sub_le`: a quadratic bound on this phase error in
  the Frobenius norms of the two shifted matrices.

## References

* <https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh>
  (Apache 2.0, Copyright 2026 Anthropic, PBC): see the phase comparison in
  `New.DiscreteSeries.IsLaplaceDatum.norm_laplaceIntegrand_le_mul_re_add`
  (`src/New/Appendix/DiscreteSeries/Periods.lean`).
-/

public section

open Matrix
open scoped Matrix.Norms.Frobenius

namespace TauCeti.DiscreteSeries

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- For matrices within Frobenius distance `1 / 2` of the identity, the logarithmic phase difference
and the phase difference at the shifted matrices differ by a weighted quadratic error. -/
theorem norm_phaseDiff_log_sub_le {ε : n → ℤˣ} {l : n → ℤ} {η : m → ℤˣ} {k : m → ℤ}
    {g : Matrix n n ℂ} {g' : Matrix m m ℂ} (hg : ‖g - 1‖ ≤ 2⁻¹) (hg' : ‖g' - 1‖ ≤ 2⁻¹) :
    let D := diagonal (fun i ↦ (lowestKType ε l i : ℂ))
    let D' := diagonal (fun i ↦ (lowestKType η k i : ℂ))
    ‖phaseDiff ε l η k (NormedSpace.log g, NormedSpace.log g') -
      phaseDiff ε l η k (g - 1, g' - 1)‖ ≤
        (3 / 2) * ‖D‖ * ‖g - 1‖ ^ 2 + (3 / 2) * ‖D'‖ * ‖g' - 1‖ ^ 2 := by
  intro D D'
  have hg_one : 1 + (g - 1) = g := by abel
  have hg'_one : 1 + (g' - 1) = g' := by abel
  have hleft := norm_trace_mul_log_one_add_sub_le D hg
  rw [hg_one] at hleft
  have hright := norm_trace_mul_log_one_add_sub_le D' hg'
  rw [hg'_one] at hright
  rw [← map_sub, phaseDiff_eq_trace]
  exact (norm_sub_le _ _).trans (add_le_add hleft hright)

end TauCeti.DiscreteSeries
