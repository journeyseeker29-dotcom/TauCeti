/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.SchauderFixedPoint
import TauCeti.Analysis.Calculus.PlumEnclosure
import TauCeti.Analysis.Convex.KakutaniFixedPoint
import TauCeti.Analysis.Convex.KnasterKuratowskiMazurkiewicz
import TauCeti.Analysis.Normed.Operator.Algebra.Lomonosov
import TauCeti.Analysis.PDE.Quasilinear.ContinuousFrozenSolution
import TauCeti.Analysis.PDE.Quasilinear.Existence
import TauCeti.Analysis.PDE.Quasilinear.Interval

/-! # Use test -/

public section

open Set Function Topology


namespace TauCeti


/-- Roadmap form. -/
theorem use_compact {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V] [T2Space V]
    {C : Set V} (hne : C.Nonempty) (hK : IsCompact C) (hC : Convex ℝ C) {f : V → V}
    (hf : ContinuousOn f C) (hfC : MapsTo f C C) : ∃ x ∈ C, IsFixedPt f x :=
  schauder_tychonoff hC hne hK Subset.rfl hf hfC

/-- The Hilbert cube in the non-normable space `ℕ → ℝ`. -/
theorem use_cube {f : (ℕ → ℝ) → ℕ → ℝ} (hf : ContinuousOn f (univ.pi fun _ ↦ Icc 0 1))
    (hfC : MapsTo f (univ.pi fun _ ↦ Icc 0 1) (univ.pi fun _ ↦ Icc 0 1)) :
    ∃ x ∈ univ.pi fun _ : ℕ ↦ Icc (0 : ℝ) 1, IsFixedPt f x :=
  use_compact ⟨0, fun _ _ ↦ by simp⟩ (isCompact_univ_pi fun _ ↦ isCompact_Icc)
    (convex_pi fun _ _ ↦ convex_Icc 0 1) hf hfC

end TauCeti
