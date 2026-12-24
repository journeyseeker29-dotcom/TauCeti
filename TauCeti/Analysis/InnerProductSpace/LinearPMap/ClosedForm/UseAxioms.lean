/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SemiboundedForm.Representation
import Lean.Elab.Command

/-! # Axiom check: an error if anything but the three standard axioms is used -/

open Lean Elab Command in
run_cmd
  for n in [`InnerProductSpace.adjoint_continuousLinearMapOfBilin_of_eq_star,
      `ContinuousLinearMap.isFormalAdjoint_closedFormOperator_of_eq_star,
      `ContinuousLinearMap.adjoint_closedFormOperator,
      `ContinuousLinearMap.dense_preimage_closedFormDomain,
      `ContinuousLinearMap.dense_domain_closedFormOperator,
      `ContinuousLinearMap.isSelfAdjoint_closedFormOperator,
      `TauCeti.SemiboundedForm.denseRange_toFormSpace_domain_operator] do
    unless (← getEnv).contains n do throwError "missing {n}"
    let ax ← collectAxioms n
    if ax.isEmpty then throwError "no axioms collected for {n}"
    unless ax.all (· ∈ [``propext, ``Classical.choice, ``Quot.sound]) do
      throwError "{n}: {ax}"
