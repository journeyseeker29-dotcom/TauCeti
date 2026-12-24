/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.CalderonZygmund.T1.PairingLimit
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Order.Filter.AtTopBot.Interval
import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution.ApproximateIdentity
import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution.Dilate
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff
import TauCeti.Analysis.Distribution.TemperedDistribution.Regularization
import TauCeti.MeasureTheory.Function.LpSeminorm.Support
import TauCeti.MeasureTheory.Integral.CalderonZygmund.T1.CutoffPairing
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Topology.Algebra.Support

/-! Scratch: alternative proof, not part of the piece. -/

public section

open ContinuousLinearMap Filter MeasureTheory Metric Module SchwartzMap
open scoped NNReal Topology

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem scratch_toReal_eLpNorm_two_le
    {R M : ℝ} (hR : 0 < R) (hM0 : 0 ≤ M) {h : 𝓢(V, ℂ)} (hh : tsupport h ⊆ ball 0 R)
    (hM : ∀ x, ‖h x‖ ≤ M) :
    (eLpNorm h 2).toReal ≤ √(R ^ finrank ℝ V * volume.real (ball (0 : V) 1)) * M := by
  have h2 := eLpNorm_le_of_ae_bound_of_ae_compl_eq_zero (p := 2) (μ := volume) (s := ball 0 R)
    h.continuous.aestronglyMeasurable
    (.of_forall fun x hx ↦ image_eq_zero_of_notMem_tsupport fun h' ↦ hx (hh h')) (.of_forall hM)
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (h2.trans_eq ?_)
  rw [ENNReal.toReal_ofNat, ← ofReal_measureReal measure_ball_lt_top.ne,
    volume.addHaar_real_ball_of_pos 0 hR, Real.sqrt_eq_rpow, one_div,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]

end TauCeti
