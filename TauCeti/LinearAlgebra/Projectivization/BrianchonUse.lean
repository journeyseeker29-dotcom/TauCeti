module

public import TauCeti.LinearAlgebra.Projectivization.Brianchon
public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.SingularPoints
public import TauCeti.LinearAlgebra.QuadraticForm.TangentHyperplane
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

section Roadmap
variable {K : Type*} [Field K] [DecidableEq K]
/-- The text of the roadmap, word for word. -/
example (Q : QuadraticForm K (Fin 3 → K)) (p t : Fin 6 → ℙ K (Fin 3 → K))
    (hQ : ∀ i, Q (p i).rep = 0)
    (hp : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ¬ IsCollinear {p i, p j, p k})
    (ht : ∀ i, (p i).orthogonal (t i))
    (htan : ∀ i (x : ℙ K (Fin 3 → K)), x.orthogonal (t i) → Q x.rep = 0 → x = p i) :
    ∃ O : ℙ K (Fin 3 → K),
      IsCollinear {cross (t 0) (t 1), cross (t 3) (t 4), O} ∧
      IsCollinear {cross (t 1) (t 2), cross (t 4) (t 5), O} ∧
      IsCollinear {cross (t 2) (t 3), cross (t 5) (t 0), O} :=
  Projectivization.brianchon Q p t hQ hp ht htan
end Roadmap

theorem pt_ne {K : Type*} [Field K] (s : K) : ![1, s, s ^ 2] ≠ 0 := fun h => by
  simpa using congr_fun h 0
theorem tg_ne {K : Type*} [Field K] (s : K) : ![s ^ 2, -(2 * s), 1] ≠ 0 := fun h => by
  simpa using congr_fun h 2

/-- Brianchon for the tangents of `y² = xz` at the points `[1 : s : s²]`, over every field. -/
theorem brianchon_parabola {K : Type*} [Field K] [DecidableEq K] (s : Fin 6 → K)
    (hs : s.Injective) (l : Fin 6 → ℙ K (Fin 3 → K)) (hl : ∀ i, l i = mk K _ (tg_ne (s i))) :
    ∃ O : ℙ K (Fin 3 → K),
      IsCollinear {cross (l 0) (l 1), cross (l 3) (l 4), O} ∧
      IsCollinear {cross (l 1) (l 2), cross (l 4) (l 5), O} ∧
      IsCollinear {cross (l 2) (l 3), cross (l 5) (l 0), O} := by
  refine brianchon (ternary ![0, -1, 0, 0, 1, 0]) (fun i => mk K _ (pt_ne (s i))) l
    (fun i => ?_) (fun i j k hij hjk hik => ?_) (fun i => ?_) (fun i x hx hx' => ?_)
  · rw [map_rep_mk_eq_zero_iff]
    simp [ternary_apply]
  · rw [isCollinear_mk_iff_det_eq_zero, det_fin_three]
    simp only [of_apply, cons_val', cons_val_fin_one, cons_val_zero, cons_val_one, cons_val]
    have h := mul_ne_zero (mul_ne_zero (sub_ne_zero.2 (hs.ne hij.symm))
      (sub_ne_zero.2 (hs.ne hik.symm))) (sub_ne_zero.2 (hs.ne hjk.symm))
    intro h0
    exact h (by linear_combination h0)
  · rw [hl, orthogonal_mk, vec3_dotProduct]
    simp
    ring
  · rw [hl, orthogonal_comm] at hx
    induction x with | h v hv =>
    rw [orthogonal_mk] at hx
    rw [map_rep_mk_eq_zero_iff] at hx'
    rw [mk_eq_mk_iff']
    simp only [ternary_apply, vec3_dotProduct, cons_val_zero, cons_val_one, cons_val] at hx hx'
    have h3 : v 1 - s i * v 0 = 0 := by
      refine pow_eq_zero_iff two_ne_zero |>.1 ?_
      linear_combination v 0 * hx - hx'
    refine ⟨v 0, funext fun k => ?_⟩
    fin_cases k
    · simp
    · simp; linear_combination -h3
    · simp; linear_combination -hx - 2 * s i * h3

/-- Six explicit points over `ℚ`. -/
example (l : Fin 6 → ℙ ℚ (Fin 3 → ℚ)) (hl : ∀ i, l i = mk ℚ _ (tg_ne ((i : ℕ) : ℚ))) :
    ∃ O : ℙ ℚ (Fin 3 → ℚ),
      IsCollinear {cross (l 0) (l 1), cross (l 3) (l 4), O} ∧
      IsCollinear {cross (l 1) (l 2), cross (l 4) (l 5), O} ∧
      IsCollinear {cross (l 2) (l 3), cross (l 5) (l 0), O} :=
  brianchon_parabola (fun i => ((i : ℕ) : ℚ)) (fun i j h => by simpa [Fin.ext_iff] using h) l hl
