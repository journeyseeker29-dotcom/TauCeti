/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Topology.Algebra.Module.LinearPMap
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint
import TauCeti.Analysis.Normed.Operator.Resolvent.LowerBound

/-!
# Maximal accretive partial linear operators

`LinearPMap.IsMaximalAccretive A` says that a partial linear operator `A` in an inner-product space
`H` over `ℝ` or `ℂ` is accretive, `0 ≤ re ⟪A x, x⟫_𝕜` on its domain, and that `A + 1` maps its
domain onto `H`. The corresponding notion on real Banach spaces, with the opposite sign, is
`TauCeti.Semigroups.IsMDissipative`.

## Main results

* `LinearPMap.IsMaximalAccretive.isClosed`: a maximal accretive operator is closed.
* `LinearPMap.IsMaximalAccretive.dense_domain`: a maximal accretive operator in a Hilbert space is
  densely defined.

## References

* T. Kato, *Perturbation Theory for Linear Operators*, Springer (1995), Chapter V, §3.10.
-/

public section

open scoped InnerProductSpace

variable {𝕜 H : Type*} [RCLike 𝕜] [SeminormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- A partial linear operator `A` in an inner-product space `H` is **maximal accretive** if
`0 ≤ re ⟪A x, x⟫_𝕜` for every `x` in its domain and `x ↦ A x + x` maps the domain onto `H`. -/
@[mk_iff]
structure LinearPMap.IsMaximalAccretive (A : H →ₗ.[𝕜] H) : Prop where
  /-- The numerical range of `A` lies in the closed right half-plane. -/
  re_inner_nonneg (x : A.domain) : 0 ≤ RCLike.re ⟪A x, (x : H)⟫_𝕜
  /-- The operator `A + 1` maps the domain of `A` onto the whole space. -/
  surjective_add_self : Function.Surjective fun x : A.domain => A x + (x : H)

namespace LinearPMap.IsMaximalAccretive

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  {A : H →ₗ.[𝕜] H}

private theorem neg_one_mem_continuousResolventSet (hA : A.IsMaximalAccretive) :
    -(1 : 𝕜) ∈ A.continuousResolventSet := by
  -- `A + 1` is onto, and it is bounded below by `1`.
  refine mem_continuousResolventSet_of_surjective_of_norm_le ?_ one_pos fun x => ?_
  · rw [surjective_neg_smul_sub_iff_surjective_add_smul]
    simpa only [one_smul] using hA.surjective_add_self
  · simpa using sub_mul_norm_le_norm_smul_sub (γ := 0)
      (by simpa only [zero_mul] using hA.re_inner_nonneg) (-1) x

/-- A maximal accretive operator in an inner-product space is closed. -/
protected theorem isClosed (hA : A.IsMaximalAccretive) : A.IsClosed :=
  isClosed_of_mem_continuousResolventSet hA.neg_one_mem_continuousResolventSet

/-- A maximal accretive operator in a Hilbert space is densely defined. -/
theorem dense_domain [CompleteSpace H] (hA : A.IsMaximalAccretive) :
    Dense (A.domain : Set H) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro y hy
  -- Write `y = A x + x`; then `0 = re ⟪y, x⟫ ≥ ‖x‖ ^ 2`.
  obtain ⟨x, rfl⟩ := hA.surjective_add_self y
  have h0 : ⟪A x + (x : H), (x : H)⟫_𝕜 = 0 :=
    Submodule.inner_left_of_mem_orthogonal x.property hy
  have hsum : RCLike.re ⟪A x, (x : H)⟫_𝕜 + ‖(x : H)‖ ^ 2 = 0 := by
    simpa only [inner_add_left, _root_.map_add, inner_self_eq_norm_sq, _root_.map_zero] using
      congrArg RCLike.re h0
  have hx : x = 0 := by
    rw [← Submodule.coe_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff]
    exact le_antisymm (by linarith [hA.re_inner_nonneg x]) (sq_nonneg _)
  simp [hx]

end LinearPMap.IsMaximalAccretive
