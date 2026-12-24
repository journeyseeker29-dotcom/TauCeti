module

public import TauCeti.LinearAlgebra.Projectivization.Brianchon
public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.SingularPoints
import TauCeti.LinearAlgebra.Projectivization.Collinear
import TauCeti.LinearAlgebra.QuadraticForm.Transvection.Iwasawa
import TauCeti.LinearAlgebra.QuadraticForm.Transvection.Primitive
import TauCeti.LinearAlgebra.QuadraticForm.Transvection.Simple

/-! # Use test for Brianchon's theorem -/

public section

open Matrix QuadraticMap Projectivization
open scoped LinearAlgebra.Projectivization

#check @QuadraticMap.polar_eq_zero_of_forall_mem_span_singleton
#check @QuadraticMap.eq_mk_dotProductEquiv_symm_polarBilin
#check @QuadraticMap.orthogonal_iff_polar_rep_eq_zero
#check @Projectivization.brianchon
#print axioms Projectivization.brianchon

theorem pt_ne {K : Type*} [Field K] (s : K) : ![1, s, s ^ 2] ≠ 0 := fun h => by
  simpa using congr_fun h 0
theorem tg_ne {K : Type*} [Field K] (s : K) : ![s ^ 2, -(2 * s), 1] ≠ 0 := fun h => by
  simpa using congr_fun h 2

/-- Brianchon for the tangents of `y² = xz` at the points `[1 : s : s²]`, over every field. -/
theorem brianchon_parabola {K : Type*} [Field K] [DecidableEq K] (s : Fin 6 → K)
    (hs : s.Injective) :
    ∃ O, ∀ i ∈ ({0, 1, 2} : Finset (Fin 6)),
      IsCollinear {cross (mk K _ (tg_ne (s i))) (mk K _ (tg_ne (s (i + 1)))),
        cross (mk K _ (tg_ne (s (i + 3)))) (mk K _ (tg_ne (s (i + 4)))), O} := by
  refine brianchon (ternary ![0, -1, 0, 0, 1, 0]) (fun i => mk K _ (pt_ne (s i)))
    (fun i => mk K _ (tg_ne (s i))) (fun i j k hij hik hjk => ?_) (fun i x => ?_)
  · rw [isCollinear_mk_iff_det_eq_zero, det_fin_three]
    simp only [of_apply, cons_val', cons_val_fin_one, cons_val_zero, cons_val_one, cons_val]
    have h := mul_ne_zero (mul_ne_zero (sub_ne_zero.2 (hs.ne hij.symm))
      (sub_ne_zero.2 (hs.ne hik.symm))) (sub_ne_zero.2 (hs.ne hjk.symm))
    intro h0
    exact h (by linear_combination h0)
  · induction x with | h v hv =>
    rw [orthogonal_mk, map_rep_mk_eq_zero_iff, mk_eq_mk_iff']
    simp only [ternary_apply, vec3_dotProduct, cons_val_zero, cons_val_one, cons_val]
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : v 1 - s i * v 0 = 0 := by
        refine pow_eq_zero_iff two_ne_zero |>.1 ?_
        linear_combination v 0 * h1 - h2
      refine ⟨v 0, funext fun k => ?_⟩
      fin_cases k
      · simp
      · simp; linear_combination -h3
      · simp; linear_combination -h1 - 2 * s i * h3
    · rintro ⟨a, rfl⟩
      simp
      constructor <;> ring

/-- Six explicit points over `ℚ`. -/
example : ∃ O : ℙ ℚ (Fin 3 → ℚ), ∀ i ∈ ({0, 1, 2} : Finset (Fin 6)),
    IsCollinear {cross (mk ℚ _ (tg_ne ((i : ℕ) : ℚ))) (mk ℚ _ (tg_ne (((i + 1 : Fin 6) : ℕ) : ℚ))),
      cross (mk ℚ _ (tg_ne (((i + 3 : Fin 6) : ℕ) : ℚ)))
        (mk ℚ _ (tg_ne (((i + 4 : Fin 6) : ℕ) : ℚ))), O} :=
  brianchon_parabola (fun i => ((i : ℕ) : ℚ)) fun i j h => by simpa [Fin.ext_iff] using h
