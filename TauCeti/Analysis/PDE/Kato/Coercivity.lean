/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Kato.Operator

/-!
# Adjoint identity and shifted coercivity for `katoForm`

This file proves nonnegativity of `Re J_A(u, u)`, the adjoint identity
`J_{Aᴴ}(v, u) = star (J_A(u, v))`, and shifted coercivity on `ComplexW12 volume ⊤` for
`TauCeti.PDE.IsUniformlyEllipticComplex.katoForm`.

## Main results

* `TauCeti.PDE.IsUniformlyEllipticComplex.re_katoForm_nonneg`: `0 ≤ (hA.katoForm u u).re`.
* `TauCeti.PDE.IsUniformlyEllipticComplex.katoForm_conjTranspose`:
  `hA.conjTranspose.katoForm v u = star (hA.katoForm u v)`.
* `TauCeti.PDE.IsUniformlyEllipticComplex.min_mul_norm_sq_le_re_katoForm_add_mul_norm_value_sq`:
  shifted coercivity `min λ s * ‖u‖² ≤ Re J_A(u, u) + s ‖u‖₂²`.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace TauCeti.PDE.IsUniformlyEllipticComplex

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : EuclideanSpace ℝ ι → Matrix ι ι ℂ} {lam Lam : ℝ}

/-- Nonnegativity of `Re J_A(u, u)`. -/
theorem re_katoForm_nonneg (hA : IsUniformlyEllipticComplex A lam Lam)
    (u : ComplexW12 (volume : Measure (EuclideanSpace ℝ ι)) ⊤) :
    0 ≤ (hA.katoForm u u).re :=
  le_trans (mul_nonneg hA.lam_pos.le (sq_nonneg _)) (hA.mul_norm_gradient_sq_le_re_katoForm u)

/-- Adjoint form identity: `J_{Aᴴ}(v, u) = star (J_A(u, v))`. -/
theorem katoForm_conjTranspose (hA : IsUniformlyEllipticComplex A lam Lam)
    (u v : ComplexW12 (volume : Measure (EuclideanSpace ℝ ι)) ⊤) :
    hA.conjTranspose.katoForm v u = star (hA.katoForm u v) := by
  rw [katoForm_apply, katoForm_apply, ← inner_conj_symm, hA.inner_mulLpL]
  simp only [Complex.star_def]

/-- Shifted coercivity of `J_A` for any shift `s : ℝ`:
`min λ s * ‖u‖² ≤ Re J_A(u, u) + s ‖u‖₂²`. -/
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
