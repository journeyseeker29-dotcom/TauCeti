/*
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
*/
module

public import TauCeti.MeasureTheory.Covering.DyadicCubes.SmallBoundary

/-!
# Existence of dyadic systems on spaces of homogeneous type

Every space of homogeneous type, a pseudometric Borel space `(X, d, μ)` with a locally finite,
open-positive doubling measure `μ` with constant `D`, admits a dyadic system.

## Main results

* `TauCeti.exists_dyadicSystem`: existence of a `TauCeti.DyadicSystem` with `δ = 1 / 8`,
  `c₀ = 1 / 3`, `C₀ = 2` and explicit `D`-dependent small-boundary parameters.

## References

* M. Christ, *A `T(b)` theorem with remarks on analytic capacity and the Cauchy integral*,
  Colloq. Math. 60/61 (1990), 601–628, Theorem 11.
* T. Hytönen and A. Kairema, *Systems of dyadic cubes in a doubling metric space*,
  Colloq. Math. 126 (2012), 1–33, Theorem 2.2.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace TauCeti

/-- **Existence of a dyadic system on a space of homogeneous type** (Christ (1990), Theorem 11;
Hytönen–Kairema (2012), Theorem 2.2). Every pseudometric Borel space `(X, d, μ)` with a locally
finite, open-positive doubling measure `μ` with constant `D` admits a `TauCeti.DyadicSystem`
with fixed geometric parameters `δ = 1 / 8`, `c₀ = 1 / 3`, `C₀ = 2`, and explicit
`D`-dependent small-boundary parameters `κ = -log η / (2 log 8)` and `Cbd = 6 ^ κ * η⁻¹`,
where `η = 1 - (max D 2) ^ (-4)`. -/
theorem exists_dyadicSystem {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {D : ℝ≥0} [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hD : IsDoubling μ D) :
    ∃ 𝒟 : DyadicSystem X μ,
      𝒟.δ = 1 / 8 ∧ 𝒟.c₀ = 1 / 3 ∧ 𝒟.C₀ = 2 ∧
      𝒟.κ = -Real.log (1 - ((max D 2 : ℝ≥0) : ℝ) ^ (-4 : ℤ)) / (2 * Real.log 8) ∧
      𝒟.Cbd = (6 : ℝ) ^ 𝒟.κ * (1 - ((max D 2 : ℝ≥0) : ℝ) ^ (-4 : ℤ))⁻¹ := by
  let T := DyadicSystem.Construction.buildNetTree hD
  let η : ℝ := 1 - ((max D 2 : ℝ≥0) : ℝ) ^ (-4 : ℤ)
  let κ : ℝ := -Real.log η / (2 * Real.log 8)
  obtain ⟨hη_pos, _, hκ_pos⟩ := DyadicSystem.Construction.NetTree.small_boundary_params_pos D
  refine ⟨{
    δ := DyadicSystem.Construction.scale
    c₀ := 1 / 3
    C₀ := 2
    κ := κ
    Cbd := (6 : ℝ) ^ κ * η⁻¹
    δ_pos := DyadicSystem.Construction.scale_pos
    δ_lt_one := DyadicSystem.Construction.scale_lt_one
    c₀_pos := by norm_num
    c₀_le_C₀ := by norm_num
    κ_pos := hκ_pos
    Cbd_nonneg := by positivity
    centers := DyadicSystem.Construction.NetTree.Z T
    countable_centers := DyadicSystem.Construction.NetTree.countable_Z T
    cube := fun k z ↦ DyadicSystem.Construction.NetTree.cube T k z.val
    measurableSet_cube := fun k z ↦
      DyadicSystem.Construction.NetTree.measurableSet_cube T k z.val
    pairwiseDisjoint_cube := DyadicSystem.Construction.NetTree.pairwiseDisjoint_cube T
    iUnion_cube := DyadicSystem.Construction.NetTree.iUnion_cube T
    ball_subset_cube := fun k z ↦ DyadicSystem.Construction.NetTree.ball_subset_cube T z.property
    cube_subset_ball := fun k z ↦ DyadicSystem.Construction.NetTree.cube_subset_ball T k z.val
    parent := fun k w ↦ ⟨DyadicSystem.Construction.NetTree.parent T k w.val,
      DyadicSystem.Construction.NetTree.parent_mem T k w.property⟩
    cube_subset_parent := fun k w ↦ DyadicSystem.Construction.NetTree.cube_subset_parent T w.property
    small_boundary := fun k z {_} ht0 _ ↦
      DyadicSystem.Construction.NetTree.small_boundary T hD z.property ht0
  }, rfl, rfl, rfl, rfl, rfl⟩

end TauCeti
