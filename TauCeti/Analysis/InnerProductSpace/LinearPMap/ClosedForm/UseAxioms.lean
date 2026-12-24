/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import TauCeti.Analysis.InnerProductSpace.LinearPMap.ClosedForm.UseTest
import Lean.Elab.Command

/-! # Axiom check: an error if anything but the three standard axioms is used -/

open Lean Elab Command in
run_cmd
  for n in [`ContinuousLinearMap.le_closedFormOperator_iff,
      `ContinuousLinearMap.re_scalarShiftedForm_self,
      `ContinuousLinearMap.isUnit_continuousLinearMapOfBilin_scalarShiftedForm_of_neg_lt_re,
      `ContinuousLinearMap.existsUnique_accretive_of_closed_form,
      `ContinuousLinearMap.eq_closedFormOperator_of_isSelfAdjoint,
      `ContinuousLinearMap.use_divergence, `ContinuousLinearMap.use_halfplane,
      `ContinuousLinearMap.use_bounded] do
    unless (← getEnv).contains n do throwError "missing {n}"
    let ax ← collectAxioms n
    if ax.isEmpty then throwError "no axioms collected for {n}"
    unless ax.all (· ∈ [``propext, ``Classical.choice, ``Quot.sound]) do
      throwError "{n}: {ax}"
