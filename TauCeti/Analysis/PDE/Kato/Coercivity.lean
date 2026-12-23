/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Kato.Operator

/-!
# Adjoint identity and shifted coercivity for `katoForm`

This file proves the integral formula `J_A(u, v) = ∫ ⟪A(x) ∇u(x), ∇v(x)⟫_ℂ dx`, nonnegativity
of `Re J_A(u, u)` and the shifted lower bound `min λ s * ‖u‖² ≤ Re J_A(u, u) + s ‖u‖₂²` on
`ComplexW12 volume ⊤` for `TauCeti.PDE.IsUniformlyEllipticComplex.katoForm` (README §12.1 of the
`RealVariableHarmonicAnalysis` roadmap). For `0 < s` this is coercivity of `J_A + s⟨·,·⟩`;
for `s ≤ 0` it is only a diagonal lower bound with a nonpositive constant.

## Main results

* `TauCeti.PDE.IsUniformlyEllipticComplex.katoForm_eq_integral`: integral formula.
* `TauCeti.PDE.IsUniformlyEllipticComplex.re_katoForm_nonneg`: `0 ≤ (hA.katoForm u u).re`.
* `TauCeti.PDE.IsUniformlyEllipticComplex.min_mul_norm_sq_le_re_katoForm_add_mul_norm_value_sq`:
  shifted lower bound `min λ s * ‖u‖² ≤ Re J_A(u, u) + s ‖u‖₂²` (coercivity when `0 < s`).
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace TauCeti.PDE.IsUniformlyEllipticComplex

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : EuclideanSpace ℝ ι → Matrix ι ι ℂ} {lam Lam : ℝ}

/-- Integral formula `J_A(u, v) = ∫ ⟪A(x) ∇u(x), ∇v(x)⟫_ℂ dx`. -/
theorem katoForm_eq_integral (hA : IsUniformlyEllipticComplex A lam Lam)
    (u v : ComplexW12 (volume : Measure (EuclideanSpace ℝ ι)) ⊤) :
    hA.katoForm u v =
      ∫ x, ⟪Matrix.toEuclideanLin (A x) (ComplexW12.gradient u x),
        ComplexW12.gradient v x⟫_ℂ ∂wholeSpaceMeasure ι := by
  rw [katoForm_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hA.mulLpL_apply_ae (ComplexW12.gradient u)] with x hx
  rw [hx]

/-- Nonnegativity of `Re J_A(u, u)`. -/
theorem re_katoForm_nonneg (hA : IsUniformlyEllipticComplex A lam Lam)
    (u : ComplexW12 (volume : Measure (EuclideanSpace ℝ ι)) ⊤) :
    0 ≤ (hA.katoForm u u).re :=
  le_trans (mul_nonneg hA.lam_pos.le (sq_nonneg _)) (hA.mul_norm_gradient_sq_le_re_katoForm u)

/-- Shifted diagonal lower bound for `J_A`, for every shift `s : ℝ`:
`min λ s * ‖u‖² ≤ Re J_A(u, u) + s ‖u‖₂²`. When `0 < s` the constant `min λ s` is positive and
this is coercivity of `J_A + s⟨·,·⟩` on `ComplexW12 volume ⊤`; when `s ≤ 0` it is only a lower
bound on the diagonal, not coercivity. -/
theorem min_mul_norm_sq_le_re_katoForm_add_mul_norm_value_sq
    (hA : IsUniformlyEllipticComplex A lam Lam)
    (s : ℝ) (u : ComplexW12 (volume : Measure (EuclideanSpace ℝ ι)) ⊤) :
    min lam s * ‖u‖ ^ 2 ≤ (hA.katoForm u u).re + s * ‖ComplexW12.value u‖ ^ 2 := by
  rw [ComplexW12.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, mul_add]
  have h1 : min lam s * ‖ComplexW12.value u‖ ^ 2 ≤ s * ‖ComplexW12.value u‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
  have h2 : min lam s * ‖ComplexW12.gradient u‖ ^ 2 ≤ lam * ‖ComplexW12.gradient u‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
  linarith [hA.mul_norm_gradient_sq_le_re_katoForm u]

end TauCeti.PDE.IsUniformlyEllipticComplex
