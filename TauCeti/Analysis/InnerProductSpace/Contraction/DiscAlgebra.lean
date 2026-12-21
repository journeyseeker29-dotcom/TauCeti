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
# Disc-algebra functional calculus and von Neumann's inequality

For a contraction `V : H →L[ℂ] H` (`‖V‖ ≤ 1`) on a complex Hilbert space `H`, polynomial
evaluation `p ↦ Polynomial.aeval V p` is contractive for the supremum norm on the closed unit
disc by von Neumann's inequality (`ContinuousLinearMap.norm_aeval_le_of_norm_le_one`). Since
polynomials are dense in the disc algebra `TauCeti.discAlgebra 0 1`
(`TauCeti.DiscAlgebra.denseRange_aeval_coord`), this homomorphism extends uniquely by continuity
to a contractive unital `ℂ`-algebra homomorphism
`ContinuousLinearMap.discAlgebraCalculus V hV : TauCeti.discAlgebra 0 1 →ₐ[ℂ] (H →L[ℂ] H)`.

## Main statements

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

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Underlying continuous linear extension of `p ↦ Polynomial.aeval V p` to `discAlgebra 0 1`. -/
private noncomputable def discAlgebraCalculusCLM (V : H →L[ℂ] H) :
    discAlgebra 0 1 →L[ℂ] (H →L[ℂ] H) :=
  (Polynomial.aeval (R := ℂ) V).toLinearMap.extendOfNorm
    (Polynomial.aeval (R := ℂ) (coord 0 1)).toLinearMap

/-- **Disc-algebra functional calculus** for a contraction `V` on a complex Hilbert space `H`:
the unique continuous unital `ℂ`-algebra homomorphism `TauCeti.discAlgebra 0 1 →ₐ[ℂ] (H →L[ℂ] H)`
extending polynomial evaluation `p ↦ Polynomial.aeval V p`. -/
noncomputable def discAlgebraCalculus (V : H →L[ℂ] H) (hV : ‖V‖ ≤ 1) :
    discAlgebra 0 1 →ₐ[ℂ] (H →L[ℂ] H) :=
  have hnorm : ∀ p : ℂ[X],
      ‖Polynomial.aeval (R := ℂ) V p‖ ≤ 1 * ‖Polynomial.aeval (R := ℂ) (coord 0 1) p‖ :=
    fun p => by
      rw [one_mul, norm_aeval_coord_eq_sSup p]
      exact norm_aeval_le_of_norm_le_one V hV p
  have haeval : ∀ p : ℂ[X],
      discAlgebraCalculusCLM V (Polynomial.aeval (R := ℂ) (coord 0 1) p) =
        Polynomial.aeval (R := ℂ) V p :=
    LinearMap.extendOfNorm_eq (denseRange_aeval_coord 0 1) ⟨1, hnorm⟩
  { toFun := discAlgebraCalculusCLM V
    map_one' := by
      have h1 : (1 : discAlgebra 0 1) = Polynomial.aeval (R := ℂ) (coord 0 1) 1 := by simp
      rw [h1, haeval, map_one]
    map_mul' f g := by
      refine (denseRange_aeval_coord 0 1).induction ?_ (isClosed_eq (by fun_prop) (by fun_prop)) f
      rintro _ ⟨p, rfl⟩
      refine (denseRange_aeval_coord 0 1).induction ?_ (isClosed_eq (by fun_prop) (by fun_prop)) g
      rintro _ ⟨q, rfl⟩
      rw [← map_mul, haeval, haeval, haeval, map_mul]
    map_zero' := map_zero _
    map_add' := map_add _
    commutes' c := by
      have hc : algebraMap ℂ (discAlgebra 0 1) c =
          Polynomial.aeval (R := ℂ) (coord 0 1) (Polynomial.C c) := by simp
      rw [hc, haeval, Polynomial.aeval_C] }

/-- The disc-algebra functional calculus agrees with `Polynomial.aeval V` on polynomials. -/
@[simp]
theorem discAlgebraCalculus_aeval_coord {V : H →L[ℂ] H} (hV : ‖V‖ ≤ 1) (p : ℂ[X]) :
    discAlgebraCalculus V hV (Polynomial.aeval (R := ℂ) (coord 0 1) p) =
      Polynomial.aeval (R := ℂ) V p := by
  simp only [discAlgebraCalculus, discAlgebraCalculusCLM, AlgHom.coe_mk, RingHom.coe_mk,
    MonoidHom.coe_mk, OneHom.coe_mk]
  refine LinearMap.extendOfNorm_eq (denseRange_aeval_coord 0 1) ⟨1, fun q => ?_⟩ p
  rw [one_mul, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, norm_aeval_coord_eq_sSup q]
  exact norm_aeval_le_of_norm_le_one V hV q

/-- The disc-algebra functional calculus sends the coordinate function `coord 0 1` to `V`. -/
@[simp]
theorem discAlgebraCalculus_coord {V : H →L[ℂ] H} (hV : ‖V‖ ≤ 1) :
    discAlgebraCalculus V hV (coord 0 1) = V := by
  simpa using discAlgebraCalculus_aeval_coord hV Polynomial.X

/-- The disc-algebra functional calculus of a contraction is continuous. -/
@[fun_prop]
theorem continuous_discAlgebraCalculus {V : H →L[ℂ] H} (hV : ‖V‖ ≤ 1) :
    Continuous (discAlgebraCalculus V hV) := by
  simp only [discAlgebraCalculus, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  exact (discAlgebraCalculusCLM V).continuous

/-- **Von Neumann's inequality for the disc algebra.** For a contraction `V` on a complex Hilbert
space and any `f ∈ TauCeti.discAlgebra 0 1`, `‖f(V)‖ ≤ ‖f‖`. -/
theorem norm_discAlgebraCalculus_le {V : H →L[ℂ] H} (hV : ‖V‖ ≤ 1) (f : discAlgebra 0 1) :
    ‖discAlgebraCalculus V hV f‖ ≤ ‖f‖ := by
  simp only [discAlgebraCalculus, discAlgebraCalculusCLM, AlgHom.coe_mk, RingHom.coe_mk,
    MonoidHom.coe_mk, OneHom.coe_mk]
  refine (LinearMap.norm_extendOfNorm_apply_le (denseRange_aeval_coord 0 1) 1 (fun p => ?_)
    f).trans_eq (one_mul _)
  rw [one_mul, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, norm_aeval_coord_eq_sSup p]
  exact norm_aeval_le_of_norm_le_one V hV p

/-- **Von Neumann's inequality for the disc algebra, pointwise bound form.** If `‖extend f z‖ ≤ c`
for all `z ∈ closedBall 0 1`, then `‖discAlgebraCalculus V hV f‖ ≤ c`. -/
theorem norm_discAlgebraCalculus_le_of_forall_norm_le {V : H →L[ℂ] H} (hV : ‖V‖ ≤ 1)
    (f : discAlgebra 0 1) {c : ℝ} (hc : ∀ z ∈ closedBall (0 : ℂ) 1, ‖DiscAlgebra.extend f z‖ ≤ c) :
    ‖discAlgebraCalculus V hV f‖ ≤ c := by
  refine (norm_discAlgebraCalculus_le hV f).trans ?_
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (hc 0 (mem_closedBall_self zero_le_one))
  rw [AddSubgroupClass.coe_norm, ContinuousMap.norm_le _ hc0]
  exact fun z => by rw [← DiscAlgebra.extend_apply]; exact hc z z.property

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
