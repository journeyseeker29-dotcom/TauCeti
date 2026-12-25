/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Algebra.Support

/-!
# Topological support of a scalar dilation

For `c ≠ 0`, precomposing a function with `x ↦ c • x` replaces its topological support by the
image of that support under `x ↦ c⁻¹ • x`. This is the topological-support analogue of
Mathlib's `support_comp_inv_smul₀`.

## Main results

* `TauCeti.tsupport_comp_smul₀`: `tsupport (fun x ↦ f (c • x)) = c⁻¹ • tsupport f` for `c ≠ 0`.
-/

public section

open scoped Pointwise

namespace TauCeti

variable {G₀ E α : Type*} [GroupWithZero G₀] [TopologicalSpace E] [MulAction G₀ E]
  [ContinuousConstSMul G₀ E] [Zero α]

/-- The topological support of `x ↦ f (c • x)`, for `c ≠ 0`, is the image of the topological
support of `f` under `x ↦ c⁻¹ • x`. -/
theorem tsupport_comp_smul₀ (f : E → α) {c : G₀} (hc : c ≠ 0) :
    tsupport (fun x ↦ f (c • x)) = c⁻¹ • tsupport f := by
  have h : (fun x ↦ f (c • x)) = f ∘ Homeomorph.smulOfNeZero c hc := rfl
  rw [h, tsupport_comp_eq_preimage]
  ext x
  simp only [Set.mem_preimage, Homeomorph.smulOfNeZero_apply,
    Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hc), inv_inv]

end TauCeti
