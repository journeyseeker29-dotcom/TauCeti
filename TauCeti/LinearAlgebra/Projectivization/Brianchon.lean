/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Projectivization.Pascal
import TauCeti.LinearAlgebra.Projectivization.Collinear
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.SingularPoints

/-!
# Brianchon's theorem

This file proves Brianchon's theorem over every field `K`: if the sides of a hexagon in the
projective plane are tangent to a conic, then its three diagonals pass through one point. The conic
is the zero set of a quadratic form `Q` on `K³`, no three of the points of contact `p 0, ..., p 5`
are collinear, and tangency of the side `t i` at `p i` means that `p i` is the only point of the
line `t i` on the conic. Lines are given by their normals, so the vertices of the
hexagon are the points `cross (t i) (t (i + 1))`.

If the polar form of `Q` is nondegenerate, it maps the points `p i` to the normals `t i`, and these
lie on the dual conic. Pascal's theorem for the normals is Brianchon's theorem. If the polar form
has a nonzero kernel vector `v`, which is always so in characteristic two, then all six lines pass
through `[v]`. In this case the six vertices are one point and the theorem has no further content.

## Main statements

* `Projectivization.brianchon`: Brianchon's theorem over every field.

## References

* R. Schultz, *Essential Concepts of Projective Geometry*, Theorem VII.25, p. 171, for a
  nonsingular conic over a field with `2 ≠ 0`.
-/

public section

open Matrix QuadraticMap
open scoped LinearAlgebra.Projectivization

namespace Projectivization

variable {K : Type*} [Field K] {Q : QuadraticForm K (Fin 3 → K)} {p t : Fin 6 → ℙ K (Fin 3 → K)}

/-- If `p 0, p 1, p 2` are not collinear and each `p i` is the only point of the line `t i` at which
`Q` vanishes, then no `p i` lies in the kernel of the polar form of `Q`. -/
private theorem polarBilin_rep_ne_zero (hcol : ¬ IsCollinear {p 0, p 1, p 2})
    (ht : ∀ i x, (t i).orthogonal x ∧ Q x.rep = 0 ↔ x = p i) (i : Fin 6) :
    Q.polarBilin (p i).rep ≠ 0 := by
  classical
  intro hi
  have hQp (j : Fin 6) : Q (p j).rep = 0 := ((ht j _).2 rfl).2
  -- If `polar Q (p j) ≠ 0`, then `p i` lies on `t j`, so `p i = p j`.
  have hB (j : Fin 6) : Q.polarBilin (p j).rep = 0 := by
    by_contra hj
    refine hj ((ht j (p i)).1 ⟨?_, hQp i⟩ ▸ hi)
    rw [orthogonal_iff_polar_rep_eq_zero (ht j) hj, polar_comm]
    exact LinearMap.congr_fun hi _
  have hli : LinearIndependent K ![(p 0).rep, (p 1).rep, (p 2).rep] :=
    (linearIndependent_iff_not_isCollinear_mk (rep_ne_zero _) (rep_ne_zero _) (rep_ne_zero _)).2
      (by simpa only [mk_rep] using hcol)
  -- So `Q` vanishes on the span of the `p j`, that is, everywhere.
  have hQ (v : Fin 3 → K) : Q v = 0 := by
    refine ((isTotallyIsotropic_span_iff (s := Set.range ![(p 0).rep, (p 1).rep, (p 2).rep])).2
      ⟨?_, ?_⟩).apply_eq_zero (hli.span_eq_top_of_card_eq_finrank (by simp) ▸ Submodule.mem_top)
    · rintro _ ⟨j, rfl⟩
      fin_cases j <;> exact hQp _
    · rintro _ ⟨j, rfl⟩ w -
      fin_cases j <;> exact LinearMap.congr_fun (hB _) w
  have hp₀₁ : p 0 ≠ p 1 := ne₁₂_of_not_isCollinear hcol
  have h01 : t 0 ≠ t 1 := fun h => hp₀₁ ((ht 1 _).1 ⟨h ▸ ((ht 0 _).2 rfl).1, hQ _⟩)
  exact hp₀₁ (((ht 0 _).1 ⟨orthogonal_cross_left h01, hQ _⟩).symm.trans
    ((ht 1 _).1 ⟨orthogonal_cross_right h01, hQ _⟩))

/-- Let no three of the points `p i` be collinear, let the lines `t i` be distinct, and let `p i` be
the only point of `t i` at which `Q` vanishes. If the polar form of `Q` has trivial kernel, then
Pascal's theorem applies to the normals `t i`. -/
private theorem isCollinear_cross_cross_of_tangent [DecidableEq K]
    (hcol : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ¬ IsCollinear {p i, p j, p k}) (ht₀ : t.Injective)
    (ht : ∀ i x, (t i).orthogonal x ∧ Q x.rep = 0 ↔ x = p i)
    (hker : ∀ v, Q.polarBilin v = 0 → v = 0) :
    IsCollinear {cross (cross (t 0) (t 1)) (cross (t 3) (t 4)),
      cross (cross (t 1) (t 2)) (cross (t 4) (t 5)),
      cross (cross (t 2) (t 3)) (cross (t 5) (t 0))} := by
  have hne (i : Fin 6) : Q.polarBilin (p i).rep ≠ 0 := fun h => rep_ne_zero _ (hker _ h)
  -- The polar form gives an automorphism `e` of `K³` with `t i = [e (p i)]`.
  let e : (Fin 3 → K) ≃ₗ[K] Fin 3 → K := .ofInjectiveEndo
    ((dotProductEquiv K (Fin 3)).symm.toLinearMap ∘ₗ Q.polarBilin)
    ((injective_iff_map_eq_zero _).2 fun v hv => hker v (by simpa using hv))
  have he (v w : Fin 3 → K) : e v ⬝ᵥ w = polar Q v w := by
    rw [← dotProductEquiv_apply_apply]
    simp [e]
  have htan (i : Fin 6) : t i = mk K (e (p i).rep) (e.map_ne_zero_iff.2 (rep_ne_zero _)) :=
    eq_mk_dotProductEquiv_symm_polarBilin (ht i) (hne i)
  have hnc (i j k : Fin 6) {S : Set (ℙ K (Fin 3 → K))} (h : i ≠ j ∧ i ≠ k ∧ j ≠ k)
      (hS : t i ∈ S ∧ t j ∈ S ∧ t k ∈ S) : ¬ IsCollinear S := by
    rw [isCollinear_iff_exists_orthogonal]
    rintro ⟨w, hw⟩
    have hl (l : Fin 6) (hl : t l ∈ S) :
        (p l).orthogonal (mk K (e w.rep) (e.map_ne_zero_iff.2 w.rep_ne_zero)) := by
      rw [← mk_rep (p l), orthogonal_mk, dotProduct_comm, he, polar_comm]
      exact (orthogonal_iff_polar_rep_eq_zero (ht l) (hne l) w).1 (hw _ hl)
    exact hcol i j k h.1 h.2.1 h.2.2 (isCollinear_iff_exists_orthogonal.2
      ⟨_, by simpa using ⟨hl i hS.1, hl j hS.2.1, hl k hS.2.2⟩⟩)
  -- The normals `t i` lie on the conic `Q ∘ e⁻¹`.
  refine (exists_quadraticForm_iff_isCollinear t (fun i => ht₀.ne (by decide +revert))
    (hnc 0 1 3 (by decide) (by simp)) (hnc 1 2 4 (by decide) (by simp))
    (hnc 2 3 5 (by decide) (by simp))).1 ⟨Q.comp e.symm.toLinearMap, fun h => hne 0 ?_, fun i => ?_⟩
  · have hQ (v : Fin 3 → K) : Q v = 0 := by simpa using congr($h (e v))
    ext
    simp [polar, hQ]
  · rw [htan i, map_rep_mk_eq_zero_iff]
    simpa using ((ht i _).2 rfl).2

/-- **Brianchon's theorem**: let no three of the points `p 0, ..., p 5` of `ℙ K (Fin 3 → K)` be
collinear, and let `p i` be the only point of the line with normal `t i` at which the quadratic form
`Q` vanishes. Then the three diagonals of the hexagon with sides `t 0, ..., t 5`, which join the
opposite vertices `cross (t i) (t (i + 1))` and `cross (t (i + 3)) (t (i + 4))`, pass through one
point `O`. If the polar form of `Q` is degenerate, in particular in characteristic two, then all
six vertices coincide and the conclusion is trivial. -/
theorem brianchon [DecidableEq K] (Q : QuadraticForm K (Fin 3 → K))
    (p t : Fin 6 → ℙ K (Fin 3 → K))
    (hcol : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ¬ IsCollinear {p i, p j, p k})
    (ht : ∀ i x, (t i).orthogonal x ∧ Q x.rep = 0 ↔ x = p i) :
    ∃ O, ∀ i ∈ ({0, 1, 2} : Finset (Fin 6)),
      IsCollinear {cross (t i) (t (i + 1)), cross (t (i + 3)) (t (i + 4)), O} := by
  have hp₀ : p.Injective := fun i j h => by
    by_contra hij
    obtain ⟨k, hik, hjk⟩ := (by decide : ∀ i j : Fin 6, ∃ k, i ≠ k ∧ j ≠ k) i j
    exact ne₁₂_of_not_isCollinear (hcol i j k hij hik hjk) h
  have ht₀ : t.Injective := fun i j h =>
    hp₀ ((ht j (p i)).1 ⟨h ▸ ((ht i _).2 rfl).1, ((ht i _).2 rfl).2⟩)
  by_cases hker : ∀ v, Q.polarBilin v = 0 → v = 0
  · obtain ⟨O, hO⟩ := isCollinear_iff_exists_orthogonal.1
      (isCollinear_cross_cross_of_tangent hcol ht₀ ht hker)
    have hdiag {a b : ℙ K (Fin 3 → K)} (h : (cross a b).orthogonal O) : IsCollinear {a, b, O} := by
      rcases eq_or_ne a b with rfl | hab
      · simp [isCollinear_pair]
      · exact isCollinear_iff_exists_orthogonal.2 ⟨cross a b, by
          simp [orthogonal_cross_left hab, orthogonal_cross_right hab, orthogonal_comm.1 h]⟩
    refine ⟨O, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    exact ⟨hdiag (hO _ (by simp)), hdiag (hO _ (by simp)), hdiag (hO _ (by simp))⟩
  -- Otherwise a point `[v]` lies on every tangent, so all the meets are `[v]`.
  push Not at hker
  obtain ⟨v, hBv, hv⟩ := hker
  have hmem (i : Fin 6) : (mk K v hv).orthogonal (t i) := by
    rw [orthogonal_comm, orthogonal_iff_polar_rep_eq_zero (ht i) (polarBilin_rep_ne_zero
      (hcol 0 1 2 (by decide) (by decide) (by decide)) ht i), polar_rep_mk_eq_zero_iff, polar_comm]
    exact LinearMap.congr_fun hBv _
  refine ⟨mk K v hv, fun i _ => ?_⟩
  rw [← eq_cross_of_orthogonal (ht₀.ne (by decide +revert)) (hmem i) (hmem (i + 1)),
    ← eq_cross_of_orthogonal (ht₀.ne (by decide +revert)) (hmem (i + 3)) (hmem (i + 4))]
  simp

end Projectivization
