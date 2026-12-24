module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ClosedForm.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-! # Use test -/

public section
noncomputable section
open scoped InnerProductSpace
namespace ContinuousLinearMap


/-- Roadmap 12.1 shape: a form with a Garding bound, its adjoint form, `L* = operator of A*`. -/
theorem use_garding {𝕜 V H : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (j : V →L[𝕜] H) (hj : Function.Injective j) (hd : DenseRange j)
    (q q' : V →L⋆[𝕜] V →L[𝕜] 𝕜) (hq : ∀ u v, q' u v = star (q v u)) {ω c : ℝ} (hc : 0 < c)
    (h : ∀ u, c * ‖u‖ ^ 2 ≤ RCLike.re (q u u) + ω * ‖j u‖ ^ 2) :
    (closedFormOperator j hj hd q).adjoint = closedFormOperator j hj hd q' ∧
      (closedFormOperator j hj hd q').adjoint = closedFormOperator j hj hd q ∧
      Dense (j ⁻¹' (closedFormDomain j q : Set H)) := by
  have hu := isUnit_continuousLinearMapOfBilin_shiftedForm j hc le_rfl h
  have hu' : IsUnit (InnerProductSpace.continuousLinearMapOfBilin (shiftedForm j q' ω)) :=
    isUnit_continuousLinearMapOfBilin_shiftedForm j hc le_rfl fun u ↦ by
      rw [hq, RCLike.star_def, RCLike.conj_re]; exact h u
  rw [← scalarShiftedForm_ofReal] at hu hu'
  exact ⟨adjoint_closedFormOperator j hj hd q q' hq hu,
    adjoint_closedFormOperator j hj hd q' q (fun u v ↦ by rw [hq, star_star]) hu',
    dense_preimage_closedFormDomain j hj q hu⟩

/-- The real case on main follows from the general lemma. -/
theorem use_real {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (B : F →L[ℝ] F →L[ℝ] ℝ) :
    ContinuousLinearMap.adjoint (InnerProductSpace.continuousLinearMapOfBilin B) =
      InnerProductSpace.continuousLinearMapOfBilin B.flip :=
  InnerProductSpace.adjoint_continuousLinearMapOfBilin_of_eq_star fun _ _ ↦ by
    rw [flip_apply, star_trivial]

abbrev E2 := EuclideanSpace ℂ (Fin 2)

/-- The operator of the nonsymmetric matrix `!![1, 1; 0, 1]`. -/
def T : E2 →L[ℂ] E2 := Matrix.toEuclideanCLM (𝕜 := ℂ) !![1, 1; 0, 1]

/-- The form `⟪T u, v⟫`. -/
def f (S : E2 →L[ℂ] E2) : E2 →L⋆[ℂ] E2 →L[ℂ] ℂ := (innerSL ℂ).comp S

theorem f_apply (S : E2 →L[ℂ] E2) (u v : E2) : f S u v = ⟪S u, v⟫_ℂ := by
  simp [f]

def L (S : E2 →L[ℂ] E2) : E2 →ₗ.[ℂ] E2 :=
  closedFormOperator (.id ℂ E2) Function.injective_id Function.surjective_id.denseRange (f S)

theorem mem_graph_L (S : E2 →L[ℂ] E2) (x : E2) : (x, S x) ∈ (L S).graph :=
  (mem_graph_closedFormOperator_iff _ _ _ _).2 ⟨x, rfl, fun v ↦ f_apply S x v⟩

theorem isUnit_T : IsUnit T := by
  have h : IsUnit (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [Matrix.isUnit_iff_isUnit_det]; simp
  exact h.map (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ))

/-- The new theorem at the nonsymmetric form. -/
theorem adjoint_L : (L T).adjoint = L (adjoint T) := by
  refine adjoint_closedFormOperator _ _ _ (f T) (f (adjoint T)) (fun u v ↦ ?_) (z := 0) ?_
  · rw [f_apply, f_apply, adjoint_inner_left, RCLike.star_def, inner_conj_symm]
  · rw [scalarShiftedForm_zero]
    have : InnerProductSpace.continuousLinearMapOfBilin (f T) = T := by
      refine ContinuousLinearMap.ext fun v ↦ ?_
      exact (InnerProductSpace.unique_continuousLinearMapOfBilin _ fun w ↦ (f_apply T v w).symm).symm
    rw [this]; exact isUnit_T

/-- The form is not Hermitian, and its operator is not self-adjoint. -/
theorem not_isSelfAdjoint_L : ¬ IsSelfAdjoint (L T) := by
  intro h
  have h1 : L (adjoint T) = L T := adjoint_L.symm.trans (LinearPMap.isSelfAdjoint_def.1 h)
  have h2 := mem_graph_L (adjoint T) (EuclideanSpace.single 0 1)
  rw [h1] at h2
  have h3 := LinearPMap.mem_graph_snd_inj (L T) h2 (mem_graph_L T (EuclideanSpace.single 0 1)) rfl
  have h4 := congrArg (fun y ↦ ⟪y, (EuclideanSpace.single 1 1 : E2)⟫_ℂ) h3
  simp only [adjoint_inner_left] at h4
  simp [T, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
    Matrix.ofLp_toEuclideanCLM] at h4

end ContinuousLinearMap
