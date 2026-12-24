/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ClosedForm.Accretive

/-! # Use test -/

public section
noncomputable section
open scoped InnerProductSpace
namespace ContinuousLinearMap

variable {𝕜 V H G : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]

/-- The form `⟪B (D u), D v⟫`. -/
def divForm (B : G →L[𝕜] G) (D : V →L[𝕜] G) : V →L⋆[𝕜] V →L[𝕜] 𝕜 :=
  (innerSL 𝕜).bilinearComp (B.comp D) D

theorem divForm_apply (B : G →L[𝕜] G) (D : V →L[𝕜] G) (u v : V) :
    divForm B D u v = ⟪B (D u), D v⟫_𝕜 := by
  simp [divForm]

/-- Roadmap 12.1 for an abstract `W^{1,2}`: `D` is the gradient, `B` is multiplication by `A`. -/
theorem use_divergence [CompleteSpace V] (j : V →L[𝕜] H) (hj : Function.Injective j) (hd : DenseRange j)
    (D : V →L[𝕜] G) (hnorm : ∀ u, ‖u‖ ^ 2 = ‖j u‖ ^ 2 + ‖D u‖ ^ 2) (B : G →L[𝕜] G) {l : ℝ}
    (hl : 0 < l) (hB : ∀ g, l * ‖g‖ ^ 2 ≤ RCLike.re ⟪B g, g⟫_𝕜) :
    ∃! A : H →ₗ.[𝕜] H, (∀ x : A.domain, 0 ≤ RCLike.re ⟪A x, (x : H)⟫_𝕜) ∧
      (Function.Surjective fun x : A.domain => A x + (x : H)) ∧
        ∀ x : A.domain, ∃ u : V, j u = (x : H) ∧ ∀ v : V, ⟪B (D u), D v⟫_𝕜 = ⟪A x, j v⟫_𝕜 := by
  have h := existsUnique_accretive_of_closed_form j hj hd (divForm B D)
    (fun u => by rw [divForm_apply]; exact le_trans (by positivity) (hB (D u))) (ω := l) hl
    (fun u => by rw [divForm_apply, hnorm, mul_add]; linarith [hB (D u)])
  simpa only [divForm_apply] using h

/-- `(s + L) u = f` is uniquely solvable for `re s > 0`. -/
theorem use_halfplane [CompleteSpace V] (j : V →L[𝕜] H) (hj : Function.Injective j) (hd : DenseRange j)
    (q : V →L⋆[𝕜] V →L[𝕜] 𝕜) (hq : ∀ u, 0 ≤ RCLike.re (q u u)) {ω c : ℝ} (hc : 0 < c)
    (h : ∀ u, c * ‖u‖ ^ 2 ≤ RCLike.re (q u u) + ω * ‖j u‖ ^ 2) {s : 𝕜} (hs : 0 < RCLike.re s) :
    -s ∈ (closedFormOperator j hj hd q).continuousResolventSet :=
  neg_mem_continuousResolventSet_closedFormOperator j hj hd q
    (isUnit_continuousLinearMapOfBilin_scalarShiftedForm_of_neg_lt_re j hc h (γ := 0)
      (by simpa using hq) (by simpa using hs))

/-- A bounded accretive operator is the only maximal accretive operator with its form (it need
not be symmetric): the case `V = H`, `ω = 1`. -/
theorem use_bounded [CompleteSpace H] (S : H →L[𝕜] H) (hS : ∀ x, 0 ≤ RCLike.re ⟪S x, x⟫_𝕜) :
    ∃! A : H →ₗ.[𝕜] H, (∀ x : A.domain, 0 ≤ RCLike.re ⟪A x, (x : H)⟫_𝕜) ∧
      (Function.Surjective fun x : A.domain => A x + (x : H)) ∧
        ∀ x : A.domain, ∃ u : H, ContinuousLinearMap.id 𝕜 H u = (x : H) ∧
          ∀ v : H, divForm S (ContinuousLinearMap.id 𝕜 H) u v = ⟪A x, ContinuousLinearMap.id 𝕜 H v⟫_𝕜 :=
  existsUnique_accretive_of_closed_form (ContinuousLinearMap.id 𝕜 H) Function.injective_id
    Function.surjective_id.denseRange _ (fun u => by rw [divForm_apply]; exact hS u) (ω := 1)
    one_pos (fun u => by
      rw [divForm_apply, one_mul, one_mul]
      exact le_add_of_nonneg_left (hS u))

end ContinuousLinearMap
