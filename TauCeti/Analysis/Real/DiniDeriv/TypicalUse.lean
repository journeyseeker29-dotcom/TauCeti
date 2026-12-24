module

public import TauCeti.Analysis.Real.DiniDeriv.Typical
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Analysis.Calculus.Deriv.Basic

/-! # Use test for the typical continuous function -/

public section
open Set Filter TauCeti.Real

#check @isMeagre_setOf_exists_rightDini_finite
#check @residual_forall_not_differentiableAt
#print axioms residual_forall_not_differentiableAt
#print axioms isMeagre_setOf_exists_rightDini_finite
#print axioms dist_nonneg
#print axioms ContinuousMap.dist_le
#print axioms TauCeti.Real.hasDerivAt_iff_dini

/-- a dense set of nowhere differentiable functions, in particular one near each `f` -/
theorem use_dense {a b : ℝ} (hab : a < b) :
    Dense {g : C(Icc a b, ℝ) | ∀ x ∈ Ioo a b, ¬ DifferentiableAt ℝ (IccExtend hab.le ⇑g) x} :=
  dense_of_mem_residual (residual_forall_not_differentiableAt hab)

/-- the unit interval -/
theorem use_exists : ∃ g : C(Icc (0 : ℝ) 1, ℝ), ∀ x ∈ Ioo (0 : ℝ) 1,
    ¬ DifferentiableAt ℝ (IccExtend zero_le_one ⇑g) x :=
  (use_dense zero_lt_one).nonempty

/-- the headline as an infinite Dini derivative at every point -/
theorem use_infinite {a b : ℝ} (hab : a < b) :
    ∀ᶠ g : C(Icc a b, ℝ) in residual C(Icc a b, ℝ), ∀ x ∈ Ico a b,
      upperRightDini (IccExtend hab.le ⇑g) x = ⊤ ∨ lowerRightDini (IccExtend hab.le ⇑g) x = ⊥ := by
  have h := isMeagre_setOf_exists_rightDini_finite hab
  rw [IsMeagre] at h
  filter_upwards [h] with g hg x hx
  by_contra! h
  exact hg ⟨x, hx, h⟩

/-- the general interval `a ≤ b` -/
theorem use_le {a b : ℝ} (hab : a ≤ b) :
    ∀ᶠ g : C(Icc a b, ℝ) in residual C(Icc a b, ℝ),
      ∀ x ∈ Ioo a b, ¬ DifferentiableAt ℝ (IccExtend hab ⇑g) x := by
  rcases hab.eq_or_lt with rfl | h
  · simp
  · exact residual_forall_not_differentiableAt h
