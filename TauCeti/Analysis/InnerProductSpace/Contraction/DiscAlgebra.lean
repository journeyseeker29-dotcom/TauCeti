/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import TauCeti.Analysis.Complex.HolomorphicFunctions.DiscAlgebra
import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.InnerProductSpace.Contraction.VonNeumann

/-!
# Disc-algebra functional calculus for contractions

For a contraction `V : H →L[ℂ] H` (`‖V‖ ≤ 1`) on a complex Hilbert space `H`, polynomial
evaluation `p ↦ Polynomial.aeval V p` is contractive for the supremum norm on the closed unit
disc by von Neumann's inequality (`ContinuousLinearMap.norm_aeval_le_of_norm_le_one`). Since
polynomials are dense in the disc algebra `TauCeti.discAlgebra 0 1`
(`TauCeti.DiscAlgebra.denseRange_aeval_coord`), this homomorphism extends uniquely by continuity
to a contractive unital `ℂ`-algebra homomorphism
`ContinuousLinearMap.discAlgebraCalculus V hV : TauCeti.discAlgebra 0 1 →ₐ[ℂ] (H →L[ℂ] H)`.

## Main statements

* `ContinuousLinearMap.norm_aeval_le_norm_aeval_coord`: von Neumann's inequality in disc-algebra
  form, `‖Polynomial.aeval V p‖ ≤ ‖Polynomial.aeval (coord 0 1) p‖`.
* `ContinuousLinearMap.discAlgebraCalculus`: the disc-algebra functional calculus
  `TauCeti.discAlgebra 0 1 →ₐ[ℂ] (H →L[ℂ] H)` of a contraction `V` on a complex Hilbert space.
* `ContinuousLinearMap.norm_discAlgebraCalculus_le`: **von Neumann's inequality for the disc
  algebra**, `‖discAlgebraCalculus V hV f‖ ≤ ‖f‖`.
* `ContinuousLinearMap.discAlgebraCalculus_unique`: uniqueness among continuous `ℂ`-algebra
  homomorphisms sending `TauCeti.DiscAlgebra.coord 0 1` to `V`.

## References

* J. von Neumann, *Eine Spektraltheorie für allgemeine Operatoren eines unitären Raumes*,
  Math. Nachr. **4** (1951), 258–281.
-/

public section

namespace ContinuousLinearMap

open Metric Polynomial TauCeti TauCeti.DiscAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Von Neumann's inequality in disc-algebra form: for a contraction `V` on a complex Hilbert
space and any polynomial `p : ℂ[X]`, `‖p(V)‖ ≤ ‖p(coord 0 1)‖`. -/
theorem norm_aeval_le_norm_aeval_coord {V : H →L[ℂ] H} (hV : ‖V‖ ≤ 1) (p : ℂ[X]) :
    ‖Polynomial.aeval (R := ℂ) V p‖ ≤ ‖Polynomial.aeval (R := ℂ) (coord 0 1) p‖ := by
  rw [norm_aeval_coord_eq_sSup p]
  exact norm_aeval_le_of_norm_le_one V hV p

variable [CompleteSpace H]

/-- Underlying continuous linear extension of `p ↦ Polynomial.aeval V p` to `discAlgebra 0 1`. -/
private noncomputable def discAlgebraCalculusCLM (V : H →L[ℂ] H) :
    discAlgebra 0 1 →L[ℂ] (H →L[ℂ] H) :=
  (Polynomial.aeval (R := ℂ) V).toLinearMap.extendOfNorm
    (Polynomial.aeval (R := ℂ) (coord 0 1)).toLinearMap

private theorem discAlgebraCalculusCLM_aeval_coord {V : H →L[ℂ] H} (hV : ‖V‖ ≤ 1) (p : ℂ[X]) :
    discAlgebraCalculusCLM V (Polynomial.aeval (R := ℂ) (coord 0 1) p) =
      Polynomial.aeval (R := ℂ) V p :=
  LinearMap.extendOfNorm_eq (denseRange_aeval_coord 0 1)
    ⟨1, fun q => by simpa using norm_aeval_le_norm_aeval_coord hV q⟩ p

private theorem discAlgebraCalculusCLM_mul {V : H →L[ℂ] H} (hV : ‖V‖ ≤ 1)
    (f g : discAlgebra 0 1) :
    discAlgebraCalculusCLM V (f * g) = discAlgebraCalculusCLM V f * discAlgebraCalculusCLM V g := by
  have hpoly : ∀ (p : ℂ[X]) (g : discAlgebra 0 1),
      discAlgebraCalculusCLM V (Polynomial.aeval (R := ℂ) (coord 0 1) p * g) =
        discAlgebraCalculusCLM V (Polynomial.aeval (R := ℂ) (coord 0 1) p) *
          discAlgebraCalculusCLM V g := fun p =>
    (denseRange_aeval_coord 0 1).induction
      (by
        rintro _ ⟨q, rfl⟩
        rw [← map_mul, discAlgebraCalculusCLM_aeval_coord hV,
          discAlgebraCalculusCLM_aeval_coord hV, discAlgebraCalculusCLM_aeval_coord hV, map_mul])
      (isClosed_eq ((discAlgebraCalculusCLM V).continuous.comp (continuous_const.mul continuous_id))
        (continuous_const.mul (discAlgebraCalculusCLM V).continuous))
  exact (denseRange_aeval_coord 0 1).induction
    (by rintro _ ⟨p, rfl⟩; exact hpoly p g)
    (isClosed_eq ((discAlgebraCalculusCLM V).continuous.comp (continuous_id.mul continuous_const))
      ((discAlgebraCalculusCLM V).continuous.mul continuous_const)) f

/-- **Disc-algebra functional calculus** for a contraction `V` on a complex Hilbert space `H`:
the unique continuous unital `ℂ`-algebra homomorphism `TauCeti.discAlgebra 0 1 →ₐ[ℂ] (H →L[ℂ] H)`
extending polynomial evaluation `p ↦ Polynomial.aeval V p`. -/
noncomputable def discAlgebraCalculus (V : H →L[ℂ] H) (hV : ‖V‖ ≤ 1) :
    discAlgebra 0 1 →ₐ[ℂ] (H →L[ℂ] H) where
  toFun := discAlgebraCalculusCLM V
  map_one' := by
    simpa only [map_one] using discAlgebraCalculusCLM_aeval_coord hV 1
  map_mul' := discAlgebraCalculusCLM_mul hV
  map_zero' := map_zero _
  map_add' := map_add _
  commutes' c := by
    simpa only [Polynomial.aeval_C] using discAlgebraCalculusCLM_aeval_coord hV (Polynomial.C c)

private theorem coe_discAlgebraCalculus (V : H →L[ℂ] H) (hV : ‖V‖ ≤ 1) :
    ⇑(discAlgebraCalculus V hV) = discAlgebraCalculusCLM V := (rfl)

/-- The disc-algebra functional calculus extends polynomial evaluation. -/
@[simp]
theorem discAlgebraCalculus_aeval_coord {V : H →L[ℂ] H} (hV : ‖V‖ ≤ 1) (p : ℂ[X]) :
    discAlgebraCalculus V hV (Polynomial.aeval (R := ℂ) (coord 0 1) p) =
      Polynomial.aeval (R := ℂ) V p := by
  rw [coe_discAlgebraCalculus]
  exact discAlgebraCalculusCLM_aeval_coord hV p

/-- The disc-algebra functional calculus sends the coordinate function `coord 0 1` to `V`. -/
@[simp]
theorem discAlgebraCalculus_coord {V : H →L[ℂ] H} (hV : ‖V‖ ≤ 1) :
    discAlgebraCalculus V hV (coord 0 1) = V := by
  simpa using discAlgebraCalculus_aeval_coord hV Polynomial.X

/-- The disc-algebra functional calculus is continuous. -/
theorem continuous_discAlgebraCalculus {V : H →L[ℂ] H} (hV : ‖V‖ ≤ 1) :
    Continuous (discAlgebraCalculus V hV) := by
  rw [coe_discAlgebraCalculus]
  exact (discAlgebraCalculusCLM V).continuous

/-- **Von Neumann's inequality for the disc algebra**: for any contraction `V` on a complex Hilbert
space and any `f ∈ TauCeti.discAlgebra 0 1`, `‖f(V)‖ ≤ ‖f‖`. -/
theorem norm_discAlgebraCalculus_le {V : H →L[ℂ] H} (hV : ‖V‖ ≤ 1) (f : discAlgebra 0 1) :
    ‖discAlgebraCalculus V hV f‖ ≤ ‖f‖ := by
  rw [coe_discAlgebraCalculus, discAlgebraCalculusCLM]
  exact (LinearMap.norm_extendOfNorm_apply_le (denseRange_aeval_coord 0 1) 1
    (fun p => by simpa using norm_aeval_le_norm_aeval_coord hV p) f).trans_eq (one_mul _)

/-- **Von Neumann's inequality for the disc algebra, pointwise bound form.** If `‖extend f z‖ ≤ c`
for all `z ∈ closedBall 0 1`, then `‖discAlgebraCalculus V hV f‖ ≤ c`. -/
theorem norm_discAlgebraCalculus_le_of_forall_norm_le {V : H →L[ℂ] H} (hV : ‖V‖ ≤ 1)
    (f : discAlgebra 0 1) {c : ℝ} (hc : ∀ z ∈ closedBall (0 : ℂ) 1, ‖DiscAlgebra.extend f z‖ ≤ c) :
    ‖discAlgebraCalculus V hV f‖ ≤ c := by
  refine (norm_discAlgebraCalculus_le hV f).trans ?_
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (hc 0 (mem_closedBall_self zero_le_one))
  rw [AddSubgroupClass.coe_norm, ContinuousMap.norm_le _ hc0]
  intro z
  rw [← DiscAlgebra.extend_apply]
  exact hc z z.property

/-- **Uniqueness of the disc-algebra functional calculus.** Any continuous `ℂ`-algebra
homomorphism from `TauCeti.discAlgebra 0 1` to `H →L[ℂ] H` mapping `coord 0 1` to `V` equals
`discAlgebraCalculus V hV`. -/
theorem discAlgebraCalculus_unique {V : H →L[ℂ] H} (hV : ‖V‖ ≤ 1)
    {Φ : discAlgebra 0 1 →ₐ[ℂ] (H →L[ℂ] H)} (hΦ_cont : Continuous Φ)
    (hΦ_coord : Φ (coord 0 1) = V) :
    Φ = discAlgebraCalculus V hV := by
  refine AlgHom.ext fun f => (denseRange_aeval_coord 0 1).induction ?_ ?_ f
  · rintro _ ⟨p, rfl⟩
    rw [discAlgebraCalculus_aeval_coord hV, ← Polynomial.aeval_algHom_apply, hΦ_coord]
  · exact isClosed_eq hΦ_cont (continuous_discAlgebraCalculus hV)

end ContinuousLinearMap
